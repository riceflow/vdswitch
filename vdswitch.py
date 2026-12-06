# /// script
# requires-python = ">=3.10"
# dependencies = []
# ///
"""
vdswitch.py - 仮想デスクトップ番号ジャンプ（Windows 11 専用 / 無変換2連打方式）

  無変換 2回連打 → 2秒以内に:
    1..9           : n番目の仮想デスクトップへ切り替え
    n              : 現在の仮想デスクトップの番号・枚数・名前を表示
    0              : コンフィグ画面を開く
    q              : 常駐を終了
    Esc / 2秒経過  : 何もせず待ち受けに戻る

仕組み:
- 待ち受け中に常時登録するホットキーは無変換キー 1つだけ。
    1..9 / N / 0 / Q / Esc は「受付中の2秒間だけ」登録し、終わったら即解除。
    キーボードフック（全キー監視）は使わない。数字以外のキーは横取りせずアプリへ素通し。
    無変換 1回押しのみの場合は、タイムアウト後に一時解除して単発キーを再送。
- 現在位置・名前: HKCU\\...\\Explorer\\VirtualDesktops を「読み取りのみ」で参照
- 画面通知(OSD): フォーカスを奪わないオーバーレイでデスクトップ番号・枚数・名前や受付状態を短時間表示
- 移動    : Win+Ctrl+←/→ を SendInput で送出。1回ごとに切り替わりを確認してから次を送る
- 設定保存: 実行ファイルと同じフォルダ直下の config.json（書込不可時は %APPDATA%\\vdswitch\\config.json）
- 使用API : user32 (RegisterHotKey / UnregisterHotKey / PeekMessageW /
              MsgWaitForMultipleObjects / SendInput / GetAsyncKeyState / MapVirtualKeyW /
              MessageBoxW / GetParent / GetWindowLongPtrW / SetWindowLongPtrW /
              ShowWindow / SystemParametersInfoW)
              kernel32 (CreateMutexW / CloseHandle)、shell32 (ShellExecuteW)、
              標準ライブラリ winreg / winsound / tkinter / json / pathlib / queue / uuid / threading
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
import queue
import sys
import threading
import time
import uuid
import winreg
import winsound
from ctypes import wintypes

# ---------------------------------------------------------------- 設定（既定値）
VERSION = "1.0.1"
# トリガーキー: (修飾キーのタプル, 仮想キーコード)
#   無変換キー : ((), 0x1D)
#   Appキー    : ((), 0x5D)
#   Pause      : ((), 0x13)
#   ScrollLock : ((), 0x91)
TRIGGER = ((), 0x1D)
DOUBLE_TAP_TIMEOUT = 0.3       # トリガー2回連打を判定する最大間隔(秒)
ARM_TIMEOUT = 2.0              # トリガー後、コマンドを受け付ける秒数
BEEP = False                   # 受付開始/取消のビープ音（既定: OFF / コンフィグで変更可）
SHOW_STATUS_OSD = False        # 受付開始・キャンセル時の画面通知（既定: OFF）
OSD_INFO_MS = 1400             # 現在デスクトップ情報の画面表示時間(ミリ秒)
OSD_CANCEL_MS = 900            # キャンセル・範囲外時の画面表示時間(ミリ秒)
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
SW_SHOWNOACTIVATE = 4
GWL_EXSTYLE = -20
WS_EX_TOPMOST = 0x00000008
WS_EX_TRANSPARENT = 0x00000020
WS_EX_TOOLWINDOW = 0x00000080
WS_EX_LAYERED = 0x00080000
WS_EX_NOACTIVATE = 0x08000000
SPI_GETWORKAREA = 0x0030
ULONG_PTR = ctypes.c_size_t
LONG_PTR = ctypes.c_ssize_t
EXTENDED = {VK_LWIN, VK_RWIN, VK_LEFT, VK_RIGHT}

# ホットキーID
ID_TRIGGER = 200
ID_ESC = 300
ID_CONFIG_KEYS = (30, 31, 32)   # 0 / Shift+0 / テンキー0
ID_INFO_KEYS = (40, 41)         # N / Shift+N
ID_QUIT_KEYS = (100, 101)       # Q / Shift+Q

# 受付中のみ一時登録するキー群
ARMED_KEYS = (
    [(i, 0, ord(str(i))) for i in range(1, 10)]
    + [(10 + i, MOD["shift"], ord(str(i))) for i in range(1, 10)]
    + [(20 + i, 0, VK_NUMPAD1 + i - 1) for i in range(1, 10)]
    + [(30, 0, ord("0")), (31, MOD["shift"], ord("0")), (32, 0, VK_NUMPAD0)]
    + [(40, 0, ord("N")), (41, MOD["shift"], ord("N"))]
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
user32.GetParent.argtypes = [wintypes.HWND]
user32.GetParent.restype = wintypes.HWND
user32.ShowWindow.argtypes = [wintypes.HWND, ctypes.c_int]
user32.ShowWindow.restype = wintypes.BOOL
user32.SystemParametersInfoW.argtypes = [wintypes.UINT, wintypes.UINT, ctypes.c_void_p, wintypes.UINT]
user32.SystemParametersInfoW.restype = wintypes.BOOL

_GetWindowLongPtrW = getattr(user32, "GetWindowLongPtrW", user32.GetWindowLongW)
_SetWindowLongPtrW = getattr(user32, "SetWindowLongPtrW", user32.SetWindowLongW)
_GetWindowLongPtrW.argtypes = [wintypes.HWND, ctypes.c_int]
_GetWindowLongPtrW.restype = LONG_PTR
_SetWindowLongPtrW.argtypes = [wintypes.HWND, ctypes.c_int, LONG_PTR]
_SetWindowLongPtrW.restype = LONG_PTR

shell32.ShellExecuteW.argtypes = [wintypes.HWND, wintypes.LPCWSTR, wintypes.LPCWSTR,
                                   wintypes.LPCWSTR, wintypes.LPCWSTR, ctypes.c_int]
shell32.ShellExecuteW.restype = wintypes.HINSTANCE

# ---------------------------------------------------------------- 設定永続化
DEFAULT_CONFIG = {
    "beep": BEEP,
    "show_status_osd": SHOW_STATUS_OSD,
    "passthrough_single_tap": True,
    "debug": False,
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
BEEP = _CFG["beep"]
SHOW_STATUS_OSD = _CFG["show_status_osd"]
PASSTHROUGH_SINGLE_TAP = _CFG["passthrough_single_tap"]
DEBUG = ("--debug" in sys.argv) or _CFG["debug"]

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


# ---------------------------------------------------------------- 現在位置・名前（読み取りのみ）
REG = r"Software\Microsoft\Windows\CurrentVersion\Explorer\VirtualDesktops"


def _read_raw_desktops():
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, REG) as k:
            ids = winreg.QueryValueEx(k, "VirtualDesktopIDs")[0]
            cur = winreg.QueryValueEx(k, "CurrentVirtualDesktop")[0]
    except OSError:
        return [], None
    desks = [ids[i:i + 16] for i in range(0, len(ids), 16) if len(ids[i:i + 16]) == 16]
    idx = desks.index(cur) if cur in desks else None
    return desks, idx


def read_state():
    """(デスクトップ枚数, 現在の0始まり位置 or None)"""
    desks, idx = _read_raw_desktops()
    return len(desks), idx


def get_desktop_name(raw_id, number):
    """レジストリから仮想デスクトップ名を取得（未設定時は 'デスクトップ N'）"""
    default_name = f"デスクトップ {number}"
    if not raw_id or len(raw_id) != 16:
        return default_name
    guid = "{" + str(uuid.UUID(bytes_le=raw_id)).upper() + "}"
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, f"{REG}\\Desktops\\{guid}") as dk:
            val, _ = winreg.QueryValueEx(dk, "Name")
            if isinstance(val, str) and val.strip():
                return val.strip()
    except OSError:
        pass
    return default_name


def read_desktop_info():
    """(デスクトップ枚数, 現在の0始まり位置 or None, 現在のデスクトップ名)"""
    desks, idx = _read_raw_desktops()
    if idx is None:
        return len(desks), None, "不明"
    return len(desks), idx, get_desktop_name(desks[idx], idx + 1)


# ---------------------------------------------------------------- UI ワーカー（OSD & コンフィグ画面）
_UI_QUEUE = queue.Queue()
_UI_STARTED = False
_UI_LOCK = threading.Lock()


def _get_workarea():
    rect = wintypes.RECT()
    if user32.SystemParametersInfoW(SPI_GETWORKAREA, 0, ctypes.byref(rect), 0):
        return rect.left, rect.top, rect.right, rect.bottom
    return None


def _apply_noactivate_overlay_style(tk_win):
    hwnd = user32.GetParent(tk_win.winfo_id()) or tk_win.winfo_id()
    ex = _GetWindowLongPtrW(hwnd, GWL_EXSTYLE)
    ex |= WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW | WS_EX_TRANSPARENT | WS_EX_LAYERED | WS_EX_TOPMOST
    _SetWindowLongPtrW(hwnd, GWL_EXSTYLE, ex)
    return hwnd


def ensure_ui_worker(quit_event):
    """OSD 通知およびコンフィグ画面を単一 Tcl/Tk スレッドで処理する。"""
    global _UI_STARTED
    with _UI_LOCK:
        if _UI_STARTED:
            return
        _UI_STARTED = True

    def _ui_loop():
        try:
            import tkinter as tk
            from tkinter import ttk
        except Exception as e:
            log("UI初期化エラー:", repr(e))
            return

        root = tk.Tk()
        root.withdraw()
        root.report_callback_exception = lambda exc, val, tb: log("UIコールバック例外:", repr(val))
        ico_path = Path(getattr(sys, "_MEIPASS", APP_DIR)) / "vdswitch.ico"
        if ico_path.exists():
            try:
                root.iconbitmap(str(ico_path))
            except Exception:
                pass

        state = {
            "osd_win": None,
            "osd_after_ids": [],
            "cfg_win": None,
        }

        def _close_osd():
            for aid in state["osd_after_ids"]:
                try:
                    root.after_cancel(aid)
                except Exception:
                    pass
            state["osd_after_ids"].clear()
            win = state["osd_win"]
            state["osd_win"] = None
            if win is not None:
                try:
                    win.destroy()
                except Exception:
                    pass

        def _show_osd(header_text, main_text, accent_color, duration_ms):
            _close_osd()
            win = tk.Toplevel(root)
            win.withdraw()
            win.overrideredirect(True)
            win.configure(bg="#334155")
            try:
                win.attributes("-topmost", True)
                win.attributes("-alpha", 0.94)
            except Exception:
                pass

            inner = tk.Frame(win, bg="#182236")
            inner.pack(fill="both", expand=True, padx=1, pady=1)

            bar = tk.Frame(inner, bg=accent_color, width=6)
            bar.pack(side="left", fill="y")

            body = tk.Frame(inner, bg="#182236", padx=18, pady=10)
            body.pack(side="left", fill="both", expand=True)

            tk.Label(
                body,
                text=header_text,
                font=("Yu Gothic UI", 10),
                fg="#94a3b8",
                bg="#182236",
                anchor="w",
            ).pack(anchor="w")

            tk.Label(
                body,
                text=main_text,
                font=("Yu Gothic UI", 15, "bold"),
                fg="#f8fafc",
                bg="#182236",
                anchor="w",
            ).pack(anchor="w", pady=(2, 0))

            win.update_idletasks()
            w = max(240, win.winfo_reqwidth())
            h = win.winfo_reqheight()

            wa = _get_workarea()
            if wa:
                left, top, right, bottom = wa
                x = left + ((right - left) - w) // 2
                y = bottom - h - 36
            else:
                sw = win.winfo_screenwidth()
                sh = win.winfo_screenheight()
                x = (sw - w) // 2
                y = sh - h - 84

            win.geometry(f"{w}x{h}+{x}+{y}")
            win.update_idletasks()
            hwnd = _apply_noactivate_overlay_style(win)
            user32.ShowWindow(hwnd, SW_SHOWNOACTIVATE)
            state["osd_win"] = win

            # フェードアウトして閉じる
            fade_steps = 3
            fade_interval = 40
            hold_ms = max(100, duration_ms - fade_steps * fade_interval)

            def _fade(step):
                cur_win = state["osd_win"]
                if cur_win is None or cur_win is not win:
                    return
                if step <= 0:
                    _close_osd()
                    return
                try:
                    cur_win.attributes("-alpha", 0.94 * (step / (fade_steps + 1)))
                except Exception:
                    pass
                aid = root.after(fade_interval, lambda: _fade(step - 1))
                state["osd_after_ids"].append(aid)

            aid0 = root.after(hold_ms, lambda: _fade(fade_steps))
            state["osd_after_ids"].append(aid0)

        def _open_config():
            existing = state["cfg_win"]
            if existing is not None:
                try:
                    if existing.winfo_exists():
                        existing.deiconify()
                        existing.lift()
                        return
                except Exception:
                    pass
                state["cfg_win"] = None

            win = tk.Toplevel(root)
            state["cfg_win"] = win
            win.title(f"vdswitch コンフィグ (v{VERSION})")
            win.resizable(False, False)
            if ico_path.exists():
                try:
                    win.iconbitmap(str(ico_path))
                except Exception:
                    pass
            win.attributes("-topmost", True)
            win.after(100, lambda: win.winfo_exists() and win.attributes("-topmost", False))

            def _on_close():
                state["cfg_win"] = None
                win.destroy()

            win.protocol("WM_DELETE_WINDOW", _on_close)

            main_frame = ttk.Frame(win, padding=14)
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
                    "・キー受付時間（待ち時間）や画面表示時間の調整機能\n"
                    "・設定ファイル・ログファイルの出力先変更機能"
                ),
                justify="left",
            ).pack(anchor="w")

            # 設定切り替え（自動保存）
            opt_frame = ttk.LabelFrame(main_frame, text="動作設定（変更時に自動保存）", padding=10)
            opt_frame.pack(fill="x", pady=(0, 8))

            status_osd_var = tk.BooleanVar(value=SHOW_STATUS_OSD)
            beep_var = tk.BooleanVar(value=BEEP)
            passthrough_var = tk.BooleanVar(value=PASSTHROUGH_SINGLE_TAP)
            debug_var = tk.BooleanVar(value=DEBUG)

            def _apply_and_save():
                global BEEP, SHOW_STATUS_OSD, PASSTHROUGH_SINGLE_TAP, DEBUG
                SHOW_STATUS_OSD = status_osd_var.get()
                BEEP = beep_var.get()
                PASSTHROUGH_SINGLE_TAP = passthrough_var.get()
                DEBUG = debug_var.get()
                save_config({
                    "beep": BEEP,
                    "show_status_osd": SHOW_STATUS_OSD,
                    "passthrough_single_tap": PASSTHROUGH_SINGLE_TAP,
                    "debug": DEBUG,
                })
                log(
                    f"設定更新: 受付通知={'ON' if SHOW_STATUS_OSD else 'OFF'}, "
                    f"ビープ音={'ON' if BEEP else 'OFF'}, "
                    f"1回押し送信={'ON' if PASSTHROUGH_SINGLE_TAP else 'OFF'}, "
                    f"debug={'ON' if DEBUG else 'OFF'}"
                )
                _refresh_logs()

            ttk.Checkbutton(
                opt_frame,
                text="入力受付・キャンセル時に画面通知を表示する",
                variable=status_osd_var,
                command=_apply_and_save,
            ).pack(anchor="w")

            ttk.Checkbutton(
                opt_frame,
                text="入力受付・キャンセル時にビープ音を鳴らす",
                variable=beep_var,
                command=_apply_and_save,
            ).pack(anchor="w", pady=(4, 0))

            ttk.Checkbutton(
                opt_frame,
                text="無変換キーの1回押しを IME 等へそのまま渡す（0.3秒待機後に送出）",
                variable=passthrough_var,
                command=_apply_and_save,
            ).pack(anchor="w", pady=(4, 0))

            ttk.Checkbutton(
                opt_frame,
                text="デバッグモードを有効にする",
                variable=debug_var,
                command=_apply_and_save,
            ).pack(anchor="w", pady=(4, 0))

            count, idx, desk_name = read_desktop_info()
            pos_num = f"{idx + 1} 番（{desk_name}）" if idx is not None else "不明"
            pos_text = f"現在の状態: デスクトップ {count} 枚 / 現在 {pos_num}"
            ttk.Label(opt_frame, text=pos_text).pack(anchor="w", pady=(8, 0))

            def _open_dir(path_obj):
                try:
                    target_dir = path_obj.parent
                    target_dir.mkdir(parents=True, exist_ok=True)
                    param = f'/select,"{path_obj}"' if path_obj.exists() else f'"{target_dir}"'
                    rc = shell32.ShellExecuteW(None, "open", "explorer.exe", param, None, SW_SHOWNORMAL)
                    if rc <= 32:
                        from tkinter import messagebox
                        messagebox.showerror("エラー", f"フォルダを開けませんでした (code={rc})", parent=win)
                except Exception as e:
                    from tkinter import messagebox
                    messagebox.showerror("エラー", f"フォルダを開けませんでした:\n{e}", parent=win)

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

            log_box = tk.Text(log_frame, height=5, width=64, wrap="word", state="disabled")
            log_box.pack(fill="both", expand=True)

            def _refresh_logs():
                if not win.winfo_exists():
                    return
                log_box.configure(state="normal")
                log_box.delete("1.0", "end")
                log_box.insert("1.0", get_logs())
                log_box.see("end")
                log_box.configure(state="disabled")

            _refresh_logs()

            # バージョン・ライセンス表記（1行）
            ttk.Label(
                main_frame,
                text=f"Version {VERSION}  |  MIT License（同梱ライセンスは THIRD_PARTY_NOTICES.txt を参照）",
                foreground="#555555",
            ).pack(anchor="w", pady=(0, 6))

            # 下部ボタン群
            btn_frame = ttk.Frame(main_frame)
            btn_frame.pack(fill="x", pady=(4, 0))

            def _quit_app():
                quit_event.set()
                _close_osd()
                _on_close()

            ttk.Button(btn_frame, text="ログ更新", command=_refresh_logs).pack(side="left")
            ttk.Button(btn_frame, text="閉じる（常駐継続）", command=_on_close).pack(side="right")
            ttk.Button(btn_frame, text="vdswitch を終了", command=_quit_app).pack(side="right", padx=(0, 8))

            win.update_idletasks()
            win.minsize(win.winfo_reqwidth(), win.winfo_reqheight())

        def _poll_queue():
            if quit_event.is_set():
                _close_osd()
                root.quit()
                return
            try:
                while True:
                    cmd = _UI_QUEUE.get_nowait()
                    kind = cmd[0]
                    if kind == "osd":
                        _, header_text, main_text, accent_color, duration_ms = cmd
                        _show_osd(header_text, main_text, accent_color, duration_ms)
                    elif kind == "osd_hide":
                        _close_osd()
                    elif kind == "config":
                        _open_config()
            except queue.Empty:
                pass
            except Exception as e:
                log("UI処理エラー:", repr(e))
            root.after(25, _poll_queue)

        root.after(25, _poll_queue)
        root.mainloop()

    threading.Thread(target=_ui_loop, daemon=True).start()


def show_osd(header_text, main_text, accent="#0ea5e9", duration_ms=OSD_INFO_MS):
    _UI_QUEUE.put(("osd", header_text, main_text, accent, duration_ms))


def show_current_desktop_osd():
    """現在の仮想デスクトップの番号・枚数・名前を画面下部へ短時間表示する。"""
    count, idx, desk_name = read_desktop_info()
    if count == 0 or idx is None:
        show_osd("仮想デスクトップ", "現在位置を取得できませんでした", accent="#f59e0b", duration_ms=OSD_CANCEL_MS)
        return
    show_osd(
        f"仮想デスクトップ  {idx + 1} / {count}",
        desk_name,
        accent="#0ea5e9",
        duration_ms=OSD_INFO_MS,
    )


def hide_osd():
    _UI_QUEUE.put(("osd_hide",))


def open_config_window():
    _UI_QUEUE.put(("config",))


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
        time.sleep(0.005 if POLL <= 0 else POLL)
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
        if SHOW_STATUS_OSD:
            show_osd(
                f"仮想デスクトップ（全 {count} 枚）",
                f"{n} 番のデスクトップはありません",
                accent="#f59e0b",
                duration_ms=OSD_CANCEL_MS,
            )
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
        self.trigger_registered = True
        self.last_recover_try = 0.0
        self.until = None       # 受付中なら締切時刻
        self.last_tap = None    # 1回目の無変換押下時刻

    @property
    def armed(self):
        return self.until is not None

    def _register_trigger(self, retries=10, delay=0.02):
        for i in range(retries):
            if user32.RegisterHotKey(None, ID_TRIGGER, self.trigger_mods, self.trigger_vk):
                if not self.trigger_registered:
                    log("トリガーキーの再登録に成功しました")
                self.trigger_registered = True
                return True
            if i + 1 < retries:
                time.sleep(delay)
        if self.trigger_registered:
            log(f"警告: トリガーキーの再登録に一時失敗しました err={ctypes.get_last_error()}（自動で再試行します）")
        self.trigger_registered = False
        self.last_recover_try = time.perf_counter()
        return False

    def ensure_trigger_registered(self):
        """一時的な競合等でトリガー登録が外れていた場合に自動復旧する。"""
        if self.trigger_registered:
            return
        now = time.perf_counter()
        if (now - self.last_recover_try) >= 0.5:
            self._register_trigger(retries=2, delay=0.01)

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
        """2回目が来なかった場合、設定がONなら物理キー解放後に単発キーをアプリへ再送する。"""
        if self.last_tap is None:
            return
        elapsed = time.perf_counter() - self.last_tap
        if elapsed < DOUBLE_TAP_TIMEOUT:
            return
        # まだ物理キーが押されたままの間は偽装解放を避けて待つ（長押し0.8秒超は単発扱いしない）
        if _down(self.trigger_vk):
            if elapsed >= 0.8:
                dlog("長押しのため単発送出をスキップ")
                self.last_tap = None
            return
        self.last_tap = None
        if PASSTHROUGH_SINGLE_TAP and not self.armed:
            dlog("単発押下を透過送出")
            user32.UnregisterHotKey(None, ID_TRIGGER)
            self.trigger_registered = False
            try:
                _send(self.trigger_vk)
                _send(self.trigger_vk, up=True)
            finally:
                self._register_trigger()

    def arm(self):
        if not self.armed:
            for hid, mods, vk in ARMED_KEYS:
                if not user32.RegisterHotKey(None, hid, mods | MOD_NOREPEAT, vk):
                    dlog(f"受付キー登録失敗 id={hid} vk={hex(vk)}")
        self.until = time.perf_counter() + ARM_TIMEOUT
        dlog("受付開始")
        beep(1200, 40)
        if SHOW_STATUS_OSD:
            show_osd(
                "vdswitch  入力受付中",
                "1〜9: 切替  /  n: 現在位置  /  0: 設定  /  q: 終了  /  Esc: 取消",
                accent="#22c55e",
                duration_ms=int(ARM_TIMEOUT * 1000),
            )

    def disarm(self, reason=None):
        if not self.armed:
            return
        for hid, _, _ in ARMED_KEYS:
            user32.UnregisterHotKey(None, hid)
        self.until = None
        if reason:
            dlog(f"受付終了: {reason}")
            beep(400, 60)
            if SHOW_STATUS_OSD:
                msg = "キャンセルしました" if reason == "Esc" else "受付終了（タイムアウト）"
                show_osd("vdswitch", msg, accent="#f59e0b", duration_ms=OSD_CANCEL_MS)
        else:
            hide_osd()


def digit_of(hid):
    for base in (0, 10, 20):
        if base + 1 <= hid <= base + 9:
            return hid - base
    return None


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

        quit_event = threading.Event()
        ensure_ui_worker(quit_event)

        count, idx, desk_name = read_desktop_info()
        pos_str = f"{idx + 1}番（{desk_name}）" if idx is not None else "不明"
        log(f"起動: デスクトップ {count} 枚 / 現在 {pos_str}")
        log(f"無変換2回連打 → {ARM_TIMEOUT:g}秒以内に 1..9 で切替 / n で現在位置 / 0 で設定 / q で終了 / Esc で取消")

        msg = wintypes.MSG()
        prefix = Prefix(mods, t_vk)

        def drain():
            """キューのメッセージを全部取り出し、ホットキーIDを順に返す"""
            out = []
            while user32.PeekMessageW(ctypes.byref(msg), None, 0, 0, PM_REMOVE):
                if msg.message == WM_HOTKEY:
                    out.append(msg.wParam)
            return out

        try:
            while not quit_event.is_set():
                try:
                    # 待ち時間計算（2回連打待ち・受付締切・終了イベントの判定のため）
                    wait_ms = 100
                    if prefix.armed:
                        wait_ms = max(0, min(wait_ms, int((prefix.until - time.perf_counter()) * 1000)))
                    if prefix.last_tap is not None:
                        rem = max(0.0, DOUBLE_TAP_TIMEOUT - (time.perf_counter() - prefix.last_tap))
                        wait_ms = max(10, min(wait_ms, int(rem * 1000) + 5))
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
                            quit_event.set()
                            return
                        elif hid in ID_CONFIG_KEYS and prefix.armed:
                            prefix.disarm()
                            open_config_window()
                        elif hid in ID_INFO_KEYS and prefix.armed:
                            prefix.disarm()
                            show_current_desktop_osd()
                        elif (n := digit_of(hid)) is not None and prefix.armed:
                            prefix.disarm()  # 数字は先に解除して、アプリへの入力を即座に戻す
                            try:
                                switch_to(n)
                            except Exception as e:  # 1回の失敗で常駐を落とさない
                                log("エラー:", repr(e))
                            break  # 同じタイミングで溜まった残りの数字は捨てる（最初の1桁で確定）

                    prefix.check_single_tap_timeout()
                    prefix.ensure_trigger_registered()
                    if prefix.armed and time.perf_counter() >= prefix.until:
                        prefix.disarm("タイムアウト")
                except KeyboardInterrupt:
                    raise
                except Exception as loop_err:
                    log("ループ内エラー（自動復旧）:", repr(loop_err))
                    try:
                        prefix.disarm()
                        prefix.ensure_trigger_registered()
                    except Exception:
                        pass
                    time.sleep(0.1)
        except KeyboardInterrupt:
            pass
        finally:
            quit_event.set()
            prefix.disarm()
            user32.UnregisterHotKey(None, ID_TRIGGER)
            log("終了")
    finally:
        kernel32.CloseHandle(mutex)


if __name__ == "__main__":
    main()
