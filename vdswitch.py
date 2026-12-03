# /// script
# requires-python = ">=3.10"
# dependencies = []
# ///
"""
vdswitch.py - 仮想デスクトップ番号ジャンプ（Windows 11 専用 / 無変換2連打方式）

  無変換 2回連打 → 2秒以内に:
    1..9           : n番目の仮想デスクトップへ切り替え
    0              : コンフィグ画面を開く
    q              : 常駐を終了
    Esc / 2秒経過  : 何もせず待ち受けに戻る

仕組み:
- 待ち受け中に常時登録するホットキーは無変換キー 1つだけ。
    1..9 / 0 / Q / Esc は「受付中の2秒間だけ」登録し、終わったら即解除。
    キーボードフック（全キー監視）は使わない。数字以外のキーは横取りせずアプリへ素通し。
    無変換 1回押しのみの場合は、タイムアウト後に一時解除して単発キーを再送（透過モード時）。
- 現在位置: HKCU\\...\\Explorer\\VirtualDesktops を「読み取りのみ」
- 移動    : Win+Ctrl+←/→ を SendInput で送出。1回ごとに切り替わりを確認してから次を送る
- 設定保存: 実行ファイルと同じフォルダ直下の config.json（書込不可時は %APPDATA%\\vdswitch\\config.json）
- 使用API : user32 (RegisterHotKey / UnregisterHotKey / PeekMessageW /
              MsgWaitForMultipleObjects / SendInput / GetAsyncKeyState / MapVirtualKeyW)
              kernel32 (CreateMutexW / CloseHandle)、標準ライブラリ winreg / winsound / tkinter / json / pathlib / threading
- 外部ライブラリ・DLL・非公開COM・レジストリ書き込みは一切なし

起動:
  uv run vdswitch.py --debug    # 動作確認（デバッグログ表示）
  pythonw vdswitch.py           # 常駐（コンソールなし）
"""

from collections import deque
import ctypes
import json
import os
from pathlib import Path
import sys
import threading
import time
import winreg
import winsound
from ctypes import wintypes

# ---------------------------------------------------------------- 設定
# トリガーキー: (修飾キーのタプル, 仮想キーコード)
#   無変換キー : ((), 0x1D)
#   Appキー    : ((), 0x5D)
#   Pause      : ((), 0x13)
#   ScrollLock : ((), 0x91)
TRIGGER = ((), 0x1D)
DOUBLE_TAP_TIMEOUT = 0.3       # トリガー2回連打を判定する最大間隔(秒)
ARM_TIMEOUT = 2.0              # トリガー後、コマンドを受け付ける秒数
BEEP = True                    # 受付開始/取消を音で知らせる
KEY_DELAY = 0.005              # キーイベント間の待ち(秒)
POLL = 0.005                   # レジストリ確認の間隔(秒)
STEP_TIMEOUT = 1.0             # 矢印1回あたり、切り替わりを待つ最大秒数
RELEASE_WAIT = 1.0             # 数字押下時に Shift 等が押されていたら離されるのを待つ最大秒数
MAX_RETRY = 1                  # 到達しなかった場合の補正回数

# ---------------------------------------------------------------- Win32 定義
user32 = ctypes.WinDLL("user32", use_last_error=True)
kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
shell32 = ctypes.WinDLL("shell32", use_last_error=True)

MOD = {"alt": 0x1, "ctrl": 0x2, "shift": 0x4}
MOD_NOREPEAT = 0x4000
WM_HOTKEY = 0x0312
PM_REMOVE = 0x0001
QS_ALLINPUT = 0x04FF
VK_LWIN, VK_RWIN = 0x5B, 0x5C
VK_SHIFT, VK_CONTROL, VK_MENU = 0x10, 0x11, 0x12
VK_LCONTROL = 0xA2
VK_LEFT, VK_RIGHT = 0x25, 0x27
VK_ESCAPE = 0x1B
VK_NUMPAD0 = 0x60
VK_NUMPAD1 = 0x61
INPUT_KEYBOARD = 1
KEYEVENTF_EXTENDEDKEY, KEYEVENTF_KEYUP = 0x0001, 0x0002
ERROR_ALREADY_EXISTS = 183
MB_OK = 0x00000000
MB_ICONINFORMATION = 0x00000040
MB_TOPMOST = 0x00040000
SW_SHOWNORMAL = 1
ULONG_PTR = ctypes.c_size_t
EXTENDED = {VK_LWIN, VK_RWIN, VK_LEFT, VK_RIGHT}

# ホットキーID
ID_TRIGGER = 200
ID_ESC = 300
ID_CONFIG_KEYS = (30, 31, 32)   # 0 / Shift+0 / テンキー0
ID_QUIT_KEYS = (100, 101)       # Q / Shift+Q

# 受付中のみ一時登録するキー群
ARMED_KEYS = (
    [(i, 0, ord(str(i))) for i in range(1, 10)]
    + [(10 + i, MOD["shift"], ord(str(i))) for i in range(1, 10)]
    + [(20 + i, 0, VK_NUMPAD1 + i - 1) for i in range(1, 10)]
    + [(30, 0, ord("0")), (31, MOD["shift"], ord("0")), (32, 0, VK_NUMPAD0)]
    + [(100, 0, ord("Q")), (101, MOD["shift"], ord("Q"))]
    + [(ID_ESC, 0, VK_ESCAPE)]
)


class KEYBDINPUT(ctypes.Structure):
    _fields_ = [("wVk", wintypes.WORD), ("wScan", wintypes.WORD),
                ("dwFlags", wintypes.DWORD), ("time", wintypes.DWORD),
                ("dwExtraInfo", ULONG_PTR)]


class MOUSEINPUT(ctypes.Structure):
    _fields_ = [("dx", wintypes.LONG), ("dy", wintypes.LONG),
                ("mouseData", wintypes.DWORD), ("dwFlags", wintypes.DWORD),
                ("time", wintypes.DWORD), ("dwExtraInfo", ULONG_PTR)]


class _U(ctypes.Union):
    _fields_ = [("ki", KEYBDINPUT), ("mi", MOUSEINPUT)]


class INPUT(ctypes.Structure):
    _fields_ = [("type", wintypes.DWORD), ("u", _U)]


kernel32.CreateMutexW.argtypes = [ctypes.c_void_p, wintypes.BOOL, wintypes.LPCWSTR]
kernel32.CreateMutexW.restype = wintypes.HANDLE
kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
kernel32.CloseHandle.restype = wintypes.BOOL

user32.SendInput.argtypes = [wintypes.UINT, ctypes.POINTER(INPUT), ctypes.c_int]
user32.SendInput.restype = wintypes.UINT
user32.RegisterHotKey.argtypes = [wintypes.HWND, ctypes.c_int, wintypes.UINT, wintypes.UINT]
user32.UnregisterHotKey.argtypes = [wintypes.HWND, ctypes.c_int]
user32.PeekMessageW.argtypes = [ctypes.POINTER(wintypes.MSG), wintypes.HWND,
                                wintypes.UINT, wintypes.UINT, wintypes.UINT]
user32.MsgWaitForMultipleObjects.argtypes = [wintypes.DWORD, ctypes.c_void_p, wintypes.BOOL,
                                             wintypes.DWORD, wintypes.DWORD]
user32.GetAsyncKeyState.argtypes = [ctypes.c_int]
user32.GetAsyncKeyState.restype = ctypes.c_short
user32.MapVirtualKeyW.argtypes = [wintypes.UINT, wintypes.UINT]
user32.MapVirtualKeyW.restype = wintypes.UINT
user32.MessageBoxW.argtypes = [wintypes.HWND, wintypes.LPCWSTR, wintypes.LPCWSTR, wintypes.UINT]
user32.MessageBoxW.restype = ctypes.c_int
shell32.ShellExecuteW.argtypes = [wintypes.HWND, wintypes.LPCWSTR, wintypes.LPCWSTR,
                                   wintypes.LPCWSTR, wintypes.LPCWSTR, ctypes.c_int]
shell32.ShellExecuteW.restype = wintypes.HINSTANCE

# ---------------------------------------------------------------- 設定永続化
DEFAULT_CONFIG = {
    "debug": False,
    "passthrough_single_tap": True,
}


APP_DIR = Path(sys.executable if getattr(sys, "frozen", False) else __file__).resolve().parent


def _fallback_dir():
    appdata = os.environ.get("APPDATA")
    return (Path(appdata) / "vdswitch") if appdata else APP_DIR


def get_initial_config_path():
    local_cfg = APP_DIR / "config.json"
    if local_cfg.exists():
        return local_cfg
    fb_cfg = _fallback_dir() / "config.json"
    return fb_cfg if fb_cfg.exists() else local_cfg


CONFIG_PATH = get_initial_config_path()
ACTIVE_LOG_PATH = APP_DIR / "vdswitch_debug.log"


def load_config():
    cfg = dict(DEFAULT_CONFIG)
    try:
        if CONFIG_PATH.exists():
            data = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                for k in DEFAULT_CONFIG:
                    if k in data and isinstance(data[k], bool):
                        cfg[k] = data[k]
    except Exception:
        pass
    return cfg


def save_config(cfg):
    global CONFIG_PATH
    text = json.dumps(cfg, indent=2, ensure_ascii=False)
    for candidate in (APP_DIR / "config.json", _fallback_dir() / "config.json"):
        try:
            candidate.parent.mkdir(parents=True, exist_ok=True)
            candidate.write_text(text, encoding="utf-8")
            CONFIG_PATH = candidate
            return True
        except OSError:
            continue
    log("設定保存失敗: 書き込み可能な保存先が見つかりません")
    return False


_CFG = load_config()
DEBUG = ("--debug" in sys.argv) or _CFG["debug"]
PASSTHROUGH_SINGLE_TAP = _CFG["passthrough_single_tap"]

# ---------------------------------------------------------------- ログ・デバッグ状態
_LOG_LOCK = threading.Lock()
_LOG_BUF = deque(maxlen=200)


def _write_debug_log_file(line):
    global ACTIVE_LOG_PATH
    stamp_line = f"{time.strftime('%Y-%m-%d')} {line}\n"
    for candidate in (ACTIVE_LOG_PATH, _fallback_dir() / "vdswitch_debug.log"):
        try:
            candidate.parent.mkdir(parents=True, exist_ok=True)
            with candidate.open("a", encoding="utf-8") as f:
                f.write(stamp_line)
            ACTIVE_LOG_PATH = candidate
            return
        except OSError:
            continue


def log(*a):
    line = f"{time.strftime('%H:%M:%S')} " + " ".join(str(x) for x in a)
    with _LOG_LOCK:
        _LOG_BUF.append(line)
        if DEBUG:
            _write_debug_log_file(line)
    if sys.stdout is not None:  # pythonw / --noconsole では stdout が None
        print(line, flush=True)


def dlog(*a):
    if DEBUG:
        log("[debug]", *a)


def get_logs():
    with _LOG_LOCK:
        return "\n".join(_LOG_BUF)


def _beep_worker(freq, ms):
    try:
        winsound.Beep(freq, ms)
    except RuntimeError:
        pass


def beep(freq, ms):
    if BEEP:
        threading.Thread(target=_beep_worker, args=(freq, ms), daemon=True).start()


# ---------------------------------------------------------------- 現在位置（読み取りのみ）
REG = r"Software\Microsoft\Windows\CurrentVersion\Explorer\VirtualDesktops"


def read_state():
    """(デスクトップ枚数, 現在の0始まり位置 or None)"""
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, REG) as k:
            ids = winreg.QueryValueEx(k, "VirtualDesktopIDs")[0]
            cur = winreg.QueryValueEx(k, "CurrentVirtualDesktop")[0]
    except OSError:
        return 0, None
    desks = [ids[i:i + 16] for i in range(0, len(ids), 16)]
    return len(desks), (desks.index(cur) if cur in desks else None)


# ---------------------------------------------------------------- キー送出
def _send(vk, up=False):
    flags = (KEYEVENTF_KEYUP if up else 0) | (KEYEVENTF_EXTENDEDKEY if vk in EXTENDED else 0)
    inp = INPUT(type=INPUT_KEYBOARD,
                u=_U(ki=KEYBDINPUT(wVk=vk, wScan=user32.MapVirtualKeyW(vk, 0), dwFlags=flags)))
    if user32.SendInput(1, ctypes.byref(inp), ctypes.sizeof(INPUT)) != 1:
        log(f"SendInput失敗 err={ctypes.get_last_error()}（管理者権限ウィンドウが前面だと拒否されます）")
    time.sleep(KEY_DELAY)


def _down(vk):
    return bool(user32.GetAsyncKeyState(vk) & 0x8000)


def wait_modifiers_released():
    """Shift 等が押されたまま Win+Ctrl+→ を送ると別ショートカットになるため、離されるまで待つ。
    キー解放の偽装はしない（論理状態と物理状態がずれてホットキーが効かなくなるため）。"""
    end = time.perf_counter() + RELEASE_WAIT
    while time.perf_counter() < end:
        if not any(_down(v) for v in (VK_CONTROL, VK_MENU, VK_SHIFT, VK_LWIN, VK_RWIN)):
            return True
        time.sleep(0.005)
    return False


def _wait_index_change(prev, timeout):
    """レジストリの現在位置が prev から変わるまで待ち、変わった後の位置を返す（タイムアウトで None）"""
    end = time.perf_counter() + timeout
    while time.perf_counter() < end:
        cur = read_state()[1]
        if cur is not None and cur != prev:
            return cur
        time.sleep(POLL)
    return None


def step_move(idx, target):
    """Win+Ctrl を押したまま、矢印1回ごとに切り替わりを確認してから次を送る。"""
    vk = VK_RIGHT if target > idx else VK_LEFT
    _send(VK_LWIN)
    _send(VK_LCONTROL)
    try:
        while idx != target:
            _send(vk)
            _send(vk, up=True)
            new = _wait_index_change(idx, STEP_TIMEOUT)
            if new is None:
                dlog(f"{idx + 1}番から動かず（タイムアウト）")
                return idx
            idx = new
    finally:  # 何があっても Win/Ctrl を押しっぱなしにしない
        _send(VK_LCONTROL, up=True)
        _send(VK_LWIN, up=True)
    return idx


# ---------------------------------------------------------------- 切り替え本体
def switch_to(n):
    count, idx = read_state()
    target = n - 1
    if count == 0 or idx is None:
        log("現在位置を取得できませんでした")
        return
    if target >= count:
        dlog(f"{n}番は存在しません（現在 {count} 枚）")
        beep(400, 60)
        return
    if not wait_modifiers_released():
        log("修飾キーが離されなかったため中止")
        return
    t0 = time.perf_counter()
    for attempt in range(MAX_RETRY + 1):
        if idx == target:
            break
        dlog(f"{idx + 1}番 → {n}番 (diff={target - idx}, try={attempt})")
        idx = step_move(idx, target)
    if idx == target:
        dlog(f"到達OK {(time.perf_counter() - t0) * 1000:.0f}ms")
    else:
        log(f"{n}番への切り替えを確認できませんでした（現在 {idx + 1}番）")


# ---------------------------------------------------------------- 受付状態の管理
class Prefix:
    def __init__(self, trigger_mods, trigger_vk):
        self.trigger_mods = trigger_mods
        self.trigger_vk = trigger_vk
        self.until = None       # 受付中なら締切時刻
        self.last_tap = None    # 1回目の無変換押下時刻

    @property
    def armed(self):
        return self.until is not None

    def on_trigger(self):
        """無変換2連打で受付開始。受付中の再連打は締切を延長する。"""
        now = time.perf_counter()
        if self.last_tap is not None and (now - self.last_tap) <= DOUBLE_TAP_TIMEOUT:
            self.last_tap = None
            self.arm()
        else:
            self.last_tap = now
            dlog("トリガー1回目（2回目待ち）")

    def check_single_tap_timeout(self):
        """2回目が来なかった場合、透過モードが有効ならトリガーキーを1回だけアプリへ再送する。"""
        if self.last_tap is None:
            return
        if (time.perf_counter() - self.last_tap) < DOUBLE_TAP_TIMEOUT:
            return
        self.last_tap = None
        if PASSTHROUGH_SINGLE_TAP and not self.armed:
            dlog("単発押下を透過送出")
            user32.UnregisterHotKey(None, ID_TRIGGER)
            try:
                _send(self.trigger_vk)
                _send(self.trigger_vk, up=True)
            finally:
                user32.RegisterHotKey(None, ID_TRIGGER, self.trigger_mods, self.trigger_vk)

    def arm(self):
        if not self.armed:
            for hid, mods, vk in ARMED_KEYS:
                if not user32.RegisterHotKey(None, hid, mods | MOD_NOREPEAT, vk):
                    dlog(f"受付キー登録失敗 id={hid} vk={hex(vk)}")
        self.until = time.perf_counter() + ARM_TIMEOUT
        dlog("受付開始")
        beep(1200, 40)

    def disarm(self, reason=None):
        if not self.armed:
            return
        for hid, _, _ in ARMED_KEYS:
            user32.UnregisterHotKey(None, hid)
        self.until = None
        if reason:
            dlog(f"受付終了: {reason}")
            beep(400, 60)


def digit_of(hid):
    for base in (0, 10, 20):
        if base + 1 <= hid <= base + 9:
            return hid - base
    return None


# ---------------------------------------------------------------- コンフィグ画面（tkinter）
_CONFIG_LOCK = threading.Lock()
_CONFIG_OPEN = False


def open_config_window(quit_event):
    """コンフィグ画面を専用スレッドで開く（多重表示防止）。"""
    global _CONFIG_OPEN
    with _CONFIG_LOCK:
        if _CONFIG_OPEN:
            dlog("コンフィグ画面は既に開いています")
            return
        _CONFIG_OPEN = True

    def _run():
        global DEBUG, PASSTHROUGH_SINGLE_TAP, _CONFIG_OPEN
        try:
            import tkinter as tk
            from tkinter import ttk

            root = tk.Tk()
            root.title("vdswitch コンフィグ")
            root.resizable(False, False)
            ico_path = Path(getattr(sys, "_MEIPASS", APP_DIR)) / "vdswitch.ico"
            if ico_path.exists():
                try:
                    root.iconbitmap(str(ico_path))
                except Exception:
                    pass
            root.attributes("-topmost", True)
            root.after(100, lambda: root.attributes("-topmost", False))

            main_frame = ttk.Frame(root, padding=14)
            main_frame.pack(fill="both", expand=True)

            # 今後の開発予定
            notice_frame = ttk.LabelFrame(main_frame, text="今後の開発予定", padding=10)
            notice_frame.pack(fill="x", pady=(0, 8))
            ttk.Label(
                notice_frame,
                text=(
                    "・起動トリガーキーの変更機能（キー種別・連打回数の設定）\n"
                    "・スタートアップ自動起動の登録／解除ボタン\n"
                    "・タスクトレイ（通知領域）へのアイコン常駐表示\n"
                    "・ビープ音やキー受付時間（待ち時間）の設定機能\n"
                    "・設定ファイル・ログファイルの出力先変更機能"
                ),
                justify="left",
            ).pack(anchor="w")

            # 設定切り替え（自動保存）
            opt_frame = ttk.LabelFrame(main_frame, text="動作設定（変更時に自動保存）", padding=10)
            opt_frame.pack(fill="x", pady=(0, 8))

            debug_var = tk.BooleanVar(value=DEBUG)
            passthrough_var = tk.BooleanVar(value=PASSTHROUGH_SINGLE_TAP)

            def _apply_and_save():
                global DEBUG, PASSTHROUGH_SINGLE_TAP
                DEBUG = debug_var.get()
                PASSTHROUGH_SINGLE_TAP = passthrough_var.get()
                save_config({
                    "debug": DEBUG,
                    "passthrough_single_tap": PASSTHROUGH_SINGLE_TAP,
                })
                log(f"設定更新: debug={'ON' if DEBUG else 'OFF'}, 1回押し送信={'ON' if PASSTHROUGH_SINGLE_TAP else 'OFF'}")
                _refresh_logs()

            ttk.Checkbutton(
                opt_frame,
                text="デバッグモードを有効にする",
                variable=debug_var,
                command=_apply_and_save,
            ).pack(anchor="w")

            ttk.Checkbutton(
                opt_frame,
                text="無変換キーの1回押しを IME 等へそのまま渡す（0.3秒待機後に送出）",
                variable=passthrough_var,
                command=_apply_and_save,
            ).pack(anchor="w", pady=(4, 0))

            count, idx = read_state()
            pos_text = f"現在の状態: デスクトップ {count} 枚 / 現在 {idx + 1 if idx is not None else '不明'} 番"
            ttk.Label(opt_frame, text=pos_text).pack(anchor="w", pady=(6, 0))

            def _open_dir(path_obj):
                try:
                    target_dir = path_obj.parent
                    target_dir.mkdir(parents=True, exist_ok=True)
                    param = f'/select,"{path_obj}"' if path_obj.exists() else f'"{target_dir}"'
                    rc = shell32.ShellExecuteW(None, "open", "explorer.exe", param, None, SW_SHOWNORMAL)
                    if rc <= 32:
                        from tkinter import messagebox
                        messagebox.showerror("エラー", f"フォルダを開けませんでした (code={rc})", parent=root)
                except Exception as e:
                    from tkinter import messagebox
                    messagebox.showerror("エラー", f"フォルダを開けませんでした:\n{e}", parent=root)

            cfg_row = ttk.Frame(opt_frame)
            cfg_row.pack(fill="x", pady=(4, 0))
            ttk.Label(cfg_row, text=f"設定保存先: {CONFIG_PATH}", foreground="#555555").pack(side="left")
            ttk.Button(cfg_row, text="開く", width=6, command=lambda: _open_dir(CONFIG_PATH)).pack(side="right")

            log_row = ttk.Frame(opt_frame)
            log_row.pack(fill="x", pady=(2, 0))
            ttk.Label(log_row, text=f"ログ出力先(デバッグON時): {ACTIVE_LOG_PATH}", foreground="#555555").pack(side="left")
            ttk.Button(log_row, text="開く", width=6, command=lambda: _open_dir(ACTIVE_LOG_PATH)).pack(side="right")

            # デバッグログ表示
            log_frame = ttk.LabelFrame(main_frame, text="直近の動作ログ（メモリ上・最大200件／終了時に消去）", padding=8)
            log_frame.pack(fill="both", expand=True, pady=(0, 8))

            log_box = tk.Text(log_frame, height=5, width=62, wrap="word", state="disabled")
            log_box.pack(fill="both", expand=True)

            def _refresh_logs():
                if not root.winfo_exists():
                    return
                log_box.configure(state="normal")
                log_box.delete("1.0", "end")
                log_box.insert("1.0", get_logs())
                log_box.see("end")
                log_box.configure(state="disabled")

            _refresh_logs()

            # OSS / ライセンス表記（1行）
            ttk.Label(
                main_frame,
                text="MIT License / 同梱ライブラリのライセンスは THIRD_PARTY_NOTICES.txt を参照",
                foreground="#555555",
            ).pack(anchor="w", pady=(0, 6))

            # 下部ボタン群
            btn_frame = ttk.Frame(main_frame)
            btn_frame.pack(fill="x", pady=(4, 0))

            def _quit_app():
                quit_event.set()
                root.destroy()

            ttk.Button(btn_frame, text="ログ更新", command=_refresh_logs).pack(side="left")
            ttk.Button(btn_frame, text="閉じる（常駐継続）", command=root.destroy).pack(side="right")
            ttk.Button(btn_frame, text="vdswitch を終了", command=_quit_app).pack(side="right", padx=(0, 8))

            root.update_idletasks()
            root.minsize(root.winfo_reqwidth(), root.winfo_reqheight())

            root.mainloop()
        except Exception as e:
            log("コンフィグ画面エラー:", repr(e))
        finally:
            with _CONFIG_LOCK:
                _CONFIG_OPEN = False

    threading.Thread(target=_run, daemon=True).start()


# ---------------------------------------------------------------- メイン
def main():
    mutex = kernel32.CreateMutexW(None, False, "Local\\vdswitch_single_instance")
    if not mutex or ctypes.get_last_error() == ERROR_ALREADY_EXISTS:
        if mutex:
            kernel32.CloseHandle(mutex)
        log("既に起動しています")
        return

    try:
        t_mods, t_vk = TRIGGER
        mods = MOD_NOREPEAT
        for m in t_mods:
            mods |= MOD[m]
        if not user32.RegisterHotKey(None, ID_TRIGGER, mods, t_vk):
            log(f"トリガーキー登録失敗（他アプリが使用中の可能性）: {t_mods}+{hex(t_vk)}")
            return

        count, idx = read_state()
        log(f"起動: デスクトップ {count} 枚 / 現在 {idx + 1 if idx is not None else '不明'}番")
        log(f"無変換2回連打 → {ARM_TIMEOUT:g}秒以内に 1..9 で切替 / 0 で設定 / q で終了 / Esc で取消")

        msg = wintypes.MSG()
        prefix = Prefix(mods, t_vk)
        quit_event = threading.Event()

        def drain():
            """キューのメッセージを全部取り出し、ホットキーIDを順に返す"""
            out = []
            while user32.PeekMessageW(ctypes.byref(msg), None, 0, 0, PM_REMOVE):
                if msg.message == WM_HOTKEY:
                    out.append(msg.wParam)
            return out

        try:
            while not quit_event.is_set():
                # 待ち時間計算（2回連打待ち・受付締切・終了イベントの判定のため）
                wait_ms = 100
                if prefix.armed:
                    wait_ms = max(0, min(wait_ms, int((prefix.until - time.perf_counter()) * 1000)))
                if prefix.last_tap is not None:
                    rem = DOUBLE_TAP_TIMEOUT - (time.perf_counter() - prefix.last_tap)
                    wait_ms = max(0, min(wait_ms, int(rem * 1000) + 5))
                user32.MsgWaitForMultipleObjects(0, None, False, wait_ms, QS_ALLINPUT)

                for hid in drain():
                    if hid == ID_TRIGGER:
                        prefix.on_trigger()
                    elif hid == ID_ESC:
                        prefix.disarm("Esc")
                    elif hid in ID_QUIT_KEYS and prefix.armed:
                        prefix.disarm()
                        user32.UnregisterHotKey(None, ID_TRIGGER)
                        user32.MessageBoxW(
                            None,
                            "vdswitch を終了します。",
                            "vdswitch",
                            MB_OK | MB_ICONINFORMATION | MB_TOPMOST,
                        )
                        return
                    elif hid in ID_CONFIG_KEYS and prefix.armed:
                        prefix.disarm()
                        open_config_window(quit_event)
                    elif (n := digit_of(hid)) is not None and prefix.armed:
                        prefix.disarm()  # 数字は先に解除して、アプリへの入力を即座に戻す
                        try:
                            switch_to(n)
                        except Exception as e:  # 1回の失敗で常駐を落とさない
                            log("エラー:", repr(e))
                        break  # 同じタイミングで溜まった残りの数字は捨てる（最初の1桁で確定）

                prefix.check_single_tap_timeout()
                if prefix.armed and time.perf_counter() >= prefix.until:
                    prefix.disarm("タイムアウト")
        except KeyboardInterrupt:
            pass
        finally:
            prefix.disarm()
            user32.UnregisterHotKey(None, ID_TRIGGER)
            log("終了")
    finally:
        kernel32.CloseHandle(mutex)


if __name__ == "__main__":
    main()
