# /// script
# requires-python = ">=3.10"
# dependencies = []
# ///
"""
vdswitch.py - 仮想デスクトップ番号ジャンプ（Windows 11 専用 / 無変換2連打方式）

  無変換 2回連打 → 2秒以内に:
    1..9           : n番目の仮想デスクトップへ切り替え
    h / l          : 左 / 右の仮想デスクトップへ1つ移動
    s              : 現在の仮想デスクトップの番号・枚数・名前を表示
    d              : 新規仮想デスクトップを作成して番号・名前を表示
    x              : 現在の仮想デスクトップを削除（確認ポップアップあり）
    0              : コンフィグ画面を開く
    q              : 常駐を終了
    Esc / 2秒経過  : 何もせず待ち受けに戻る

仕組み:
- 待ち受け中に常時登録するホットキーは無変換キー 1つだけ。
    1..9 / H / L / S / D / X / 0 / Q / Esc は「受付中の2秒間だけ」登録し、終わったら即解除。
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
VERSION = "1.2.0"
# トリガーキー: (修飾キーのタプル, 仮想キーコード)
#   無変換キー : ((), 0x1D)
#   Appキー    : ((), 0x5D)
#   Pause      : ((), 0x13)
#   ScrollLock : ((), 0x91)
TRIGGER = ((), 0x1D)
DOUBLE_TAP_TIMEOUT = 0.3       # トリガー2回連打を判定する最大間隔(秒)
ARM_TIMEOUT = 2.0              # トリガー後、コマンドを受け付ける秒数
BEEP = False                   # 受付開始/取消のビープ音（既定: OFF / コンフィグで変更可）
SHOW_STATUS_OSD = True         # 受付開始・キャンセル時の画面通知（既定: ON）
OSD_INFO_MS = 2000             # 移動・現在位置・作成時の画面表示時間(ミリ秒)
OSD_CANCEL_MS = 1200           # キャンセル・範囲外時の画面表示時間(ミリ秒)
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
VK_F4 = 0x73
VK_ESCAPE = 0x1B
VK_NUMPAD0 = 0x60
VK_NUMPAD1 = 0x61
INPUT_KEYBOARD = 1
KEYEVENTF_EXTENDEDKEY, KEYEVENTF_KEYUP = 0x0001, 0x0002
ERROR_ALREADY_EXISTS = 183
MB_OK = 0x00000000
MB_YESNO = 0x00000004
MB_ICONQUESTION = 0x00000020
MB_ICONINFORMATION = 0x00000040
MB_DEFBUTTON2 = 0x00000100
MB_TOPMOST = 0x00040000
IDYES = 6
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
ID_INFO_KEYS = (40, 41)         # S / Shift+S
ID_CREATE_KEYS = (50, 51)       # D / Shift+D
ID_DELETE_KEYS = (60, 61)       # X / Shift+X
ID_LEFT_KEYS = (70, 71)         # H / Shift+H
ID_RIGHT_KEYS = (80, 81)        # L / Shift+L
ID_QUIT_KEYS = (100, 101)       # Q / Shift+Q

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

# ---------------------------------------------------------------- キー設定プリセット
# RegisterHotKey は修飾キー(Shift/Alt/Ctrl/Win)単独を登録できないため、
# 安全な単独キー（2回連打）および組み合わせキー（1回押し）をプリセットとして提供。
TRIGGER_PRESETS = {
    "muhenkan_dt": ("無変換（2回連打）", (), 0x1D, True),
    "henkan_dt": ("変換（2回連打）", (), 0x1C, True),
    "pause_dt": ("Pause（2回連打）", (), 0x13, True),
    "scrolllock_dt": ("ScrollLock（2回連打）", (), 0x91, True),
    "apps_dt": ("App／メニュー（2回連打）", (), 0x5D, True),
    "shift_muhenkan": ("Shift + 無変換（1回）", ("shift",), 0x1D, False),
    "ctrl_muhenkan": ("Ctrl + 無変換（1回）", ("ctrl",), 0x1D, False),
}
DEFAULT_TRIGGER_PRESET = "muhenkan_dt"

KEY_BIND_CHOICES = ("0",) + tuple(chr(c) for c in range(ord("a"), ord("z") + 1))
DEFAULT_KEY_BINDS = {
    "left": "h",
    "right": "l",
    "info": "s",
    "create": "d",
    "delete": "x",
    "config": "0",
    "quit": "q",
}


def _trigger_params_of(preset_key):
    label, t_mods, t_vk, is_dt = TRIGGER_PRESETS.get(preset_key, TRIGGER_PRESETS[DEFAULT_TRIGGER_PRESET])
    mods = MOD_NOREPEAT
    for m in t_mods:
        mods |= MOD[m]
    return label, mods, t_vk, is_dt


def _build_armed_keys(key_binds):
    keys = (
        [(i, 0, ord(str(i))) for i in range(1, 10)]
        + [(10 + i, MOD["shift"], ord(str(i))) for i in range(1, 10)]
        + [(20 + i, 0, VK_NUMPAD1 + i - 1) for i in range(1, 10)]
        + [(ID_ESC, 0, VK_ESCAPE)]
    )
    mapping = [
        ("config", ID_CONFIG_KEYS),
        ("info", ID_INFO_KEYS),
        ("create", ID_CREATE_KEYS),
        ("delete", ID_DELETE_KEYS),
        ("left", ID_LEFT_KEYS),
        ("right", ID_RIGHT_KEYS),
        ("quit", ID_QUIT_KEYS),
    ]
    for action, ids in mapping:
        ch = key_binds[action]
        vk = ord(ch.upper())
        keys.append((ids[0], 0, vk))
        keys.append((ids[1], MOD["shift"], vk))
        if ch == "0" and len(ids) > 2:
            keys.append((ids[2], 0, VK_NUMPAD0))
    return tuple(keys)


# ---------------------------------------------------------------- 設定永続化
DOUBLE_TAP_CHOICES = (0.2, 0.25, 0.3, 0.4, 0.5)
ARM_TIMEOUT_CHOICES = (1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0)
OSD_INFO_MS_CHOICES = (800, 1000, 1400, 2000, 2500, 3000)
OSD_CANCEL_MS_CHOICES = (500, 700, 900, 1200, 1500, 2000)

_NUMERIC_CHOICES = {
    "double_tap_timeout": DOUBLE_TAP_CHOICES,
    "arm_timeout": ARM_TIMEOUT_CHOICES,
    "osd_info_ms": OSD_INFO_MS_CHOICES,
    "osd_cancel_ms": OSD_CANCEL_MS_CHOICES,
}

DEFAULT_CONFIG = {
    "beep": BEEP,
    "show_status_osd": SHOW_STATUS_OSD,
    "passthrough_single_tap": True,
    "debug": False,
    "double_tap_timeout": DOUBLE_TAP_TIMEOUT,
    "arm_timeout": ARM_TIMEOUT,
    "osd_info_ms": OSD_INFO_MS,
    "osd_cancel_ms": OSD_CANCEL_MS,
    "trigger_preset": DEFAULT_TRIGGER_PRESET,
    "key_binds": dict(DEFAULT_KEY_BINDS),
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
    cfg["key_binds"] = dict(DEFAULT_KEY_BINDS)
    try:
        if CONFIG_PATH.exists():
            data = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                for k in DEFAULT_CONFIG:
                    if k not in data:
                        continue
                    if isinstance(DEFAULT_CONFIG[k], bool):
                        if isinstance(data[k], bool):
                            cfg[k] = data[k]
                    elif k in _NUMERIC_CHOICES and not isinstance(data[k], bool):
                        try:
                            val = float(data[k]) if isinstance(DEFAULT_CONFIG[k], float) else int(data[k])
                            if val in _NUMERIC_CHOICES[k]:
                                cfg[k] = val
                        except (TypeError, ValueError):
                            pass
                    elif k == "trigger_preset" and data[k] in TRIGGER_PRESETS:
                        cfg[k] = data[k]
                    elif k == "key_binds" and isinstance(data[k], dict):
                        cand = dict(DEFAULT_KEY_BINDS)
                        valid = True
                        for ak in DEFAULT_KEY_BINDS:
                            av = data[k].get(ak)
                            if isinstance(av, str) and av.lower() in KEY_BIND_CHOICES:
                                cand[ak] = av.lower()
                            else:
                                valid = False
                                break
                        if valid and len(set(cand.values())) == len(cand):
                            cfg["key_binds"] = cand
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
DOUBLE_TAP_TIMEOUT = _CFG["double_tap_timeout"]
ARM_TIMEOUT = _CFG["arm_timeout"]
OSD_INFO_MS = _CFG["osd_info_ms"]
OSD_CANCEL_MS = _CFG["osd_cancel_ms"]
TRIGGER_PRESET = _CFG["trigger_preset"]
KEY_BINDS = dict(_CFG["key_binds"])
_TRIGGER_REQ_QUEUE = queue.Queue()


def _current_config_dict():
    return {
        "beep": BEEP,
        "show_status_osd": SHOW_STATUS_OSD,
        "passthrough_single_tap": PASSTHROUGH_SINGLE_TAP,
        "debug": DEBUG,
        "double_tap_timeout": DOUBLE_TAP_TIMEOUT,
        "arm_timeout": ARM_TIMEOUT,
        "osd_info_ms": OSD_INFO_MS,
        "osd_cancel_ms": OSD_CANCEL_MS,
        "trigger_preset": TRIGGER_PRESET,
        "key_binds": dict(KEY_BINDS),
    }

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
            "key_win": None,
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
                y = bottom - h - 110
            else:
                sw = win.winfo_screenwidth()
                sh = win.winfo_screenheight()
                x = (sw - w) // 2
                y = sh - h - 158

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

        def _open_key_settings(parent_win):
            existing = state["key_win"]
            if existing is not None:
                try:
                    if existing.winfo_exists():
                        existing.deiconify()
                        existing.lift()
                        return
                except Exception:
                    pass
                state["key_win"] = None

            kwin = tk.Toplevel(parent_win)
            state["key_win"] = kwin
            kwin.title("vdswitch キー設定")
            kwin.resizable(False, False)
            if ico_path.exists():
                try:
                    kwin.iconbitmap(str(ico_path))
                except Exception:
                    pass
            kwin.transient(parent_win)

            def _close_kwin():
                state["key_win"] = None
                kwin.destroy()

            kwin.protocol("WM_DELETE_WINDOW", _close_kwin)

            frame = ttk.Frame(kwin, padding=14)
            frame.pack(fill="both", expand=True)

            # 起動トリガーキー
            trig_frame = ttk.LabelFrame(frame, text="起動トリガーキー（プリセット選択）", padding=10)
            trig_frame.pack(fill="x", pady=(0, 8))

            preset_keys = list(TRIGGER_PRESETS.keys())
            preset_labels = [TRIGGER_PRESETS[k][0] for k in preset_keys]
            trig_var = tk.StringVar(value=TRIGGER_PRESETS[TRIGGER_PRESET][0])
            ttk.Combobox(trig_frame, textvariable=trig_var, values=preset_labels, state="readonly", width=28).pack(anchor="w")
            ttk.Label(
                trig_frame,
                text="※ Shift/Alt/Ctrl 単独の2回押しは OS 標準方式の制約により非対応です。",
                foreground="#555555",
            ).pack(anchor="w", pady=(4, 0))

            # コマンドキー
            bind_frame = ttk.LabelFrame(frame, text="受付中コマンドキー（1〜9・Esc は固定）", padding=10)
            bind_frame.pack(fill="x", pady=(0, 8))

            bind_labels = [
                ("left", "左のデスクトップへ移動"),
                ("right", "右のデスクトップへ移動"),
                ("info", "現在の番号・名前を表示"),
                ("create", "新規デスクトップを作成"),
                ("delete", "現在のデスクトップを削除"),
                ("config", "コンフィグ画面を開く"),
                ("quit", "vdswitch を終了"),
            ]
            bind_vars = {}
            for row_idx, (action, label) in enumerate(bind_labels):
                ttk.Label(bind_frame, text=label).grid(row=row_idx, column=0, sticky="w", padx=(0, 12), pady=2)
                var = tk.StringVar(value=KEY_BINDS[action])
                bind_vars[action] = var
                ttk.Combobox(bind_frame, textvariable=var, values=KEY_BIND_CHOICES, state="readonly", width=6).grid(
                    row=row_idx, column=1, sticky="w", pady=2
                )

            def _reset_keys():
                trig_var.set(TRIGGER_PRESETS[DEFAULT_TRIGGER_PRESET][0])
                for action, default_ch in DEFAULT_KEY_BINDS.items():
                    bind_vars[action].set(default_ch)

            def _apply_keys():
                global TRIGGER_PRESET, KEY_BINDS
                from tkinter import messagebox
                new_binds = {action: bind_vars[action].get() for action in DEFAULT_KEY_BINDS}
                if len(set(new_binds.values())) != len(new_binds):
                    messagebox.showerror("重複エラー", "同じキーが複数の操作に割り当てられています。", parent=kwin)
                    return
                selected_label = trig_var.get()
                new_preset = DEFAULT_TRIGGER_PRESET
                for pk, pv in TRIGGER_PRESETS.items():
                    if pv[0] == selected_label:
                        new_preset = pk
                        break

                if new_preset != TRIGGER_PRESET:
                    done = threading.Event()
                    res = {}
                    _TRIGGER_REQ_QUEUE.put((new_preset, done, res))
                    if not done.wait(timeout=2.0) or not res.get("ok"):
                        err = res.get("err", "登録できませんでした")
                        messagebox.showerror(
                            "登録失敗",
                            f"「{selected_label}」は他のアプリで使用中などの理由で登録できませんでした。\n元の設定を維持します。\n({err})",
                            parent=kwin,
                        )
                        trig_var.set(TRIGGER_PRESETS[TRIGGER_PRESET][0])
                        return
                    TRIGGER_PRESET = new_preset

                KEY_BINDS = new_binds
                save_config(_current_config_dict())
                log(f"キー設定更新: trigger={TRIGGER_PRESETS[TRIGGER_PRESET][0]}, binds={KEY_BINDS}")
                messagebox.showinfo("保存完了", "キー設定を適用・保存しました。", parent=kwin)

            kbtn = ttk.Frame(frame)
            kbtn.pack(fill="x", pady=(4, 0))
            ttk.Button(kbtn, text="既定値に戻す", command=_reset_keys).pack(side="left")
            ttk.Button(kbtn, text="閉じる", command=_close_kwin).pack(side="right")
            ttk.Button(kbtn, text="適用して保存", command=_apply_keys).pack(side="right", padx=(0, 8))

            kwin.update_idletasks()
            kwin.minsize(kwin.winfo_reqwidth(), kwin.winfo_reqheight())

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
                    "・スタートアップ自動起動の登録／解除ボタン\n"
                    "・タスクトレイ（通知領域）へのアイコン常駐表示\n"
                    "・設定ファイル・ログファイルの出力先変更機能\n"
                    "・コード署名対応（Windows SmartScreen 警告の解消）"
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
            arm_var = tk.StringVar(value=f"{ARM_TIMEOUT:g}")
            dtap_var = tk.StringVar(value=f"{DOUBLE_TAP_TIMEOUT:g}")
            info_sec_var = tk.StringVar(value=f"{OSD_INFO_MS / 1000:g}")
            cancel_sec_var = tk.StringVar(value=f"{OSD_CANCEL_MS / 1000:g}")

            passthrough_cb = ttk.Checkbutton(
                opt_frame,
                text=f"無変換キーの1回押しを IME 等へそのまま渡す（{DOUBLE_TAP_TIMEOUT:g}秒待機後に送出）",
                variable=passthrough_var,
            )

            def _apply_and_save(_event=None):
                global BEEP, SHOW_STATUS_OSD, PASSTHROUGH_SINGLE_TAP, DEBUG
                global ARM_TIMEOUT, DOUBLE_TAP_TIMEOUT, OSD_INFO_MS, OSD_CANCEL_MS
                SHOW_STATUS_OSD = status_osd_var.get()
                BEEP = beep_var.get()
                PASSTHROUGH_SINGLE_TAP = passthrough_var.get()
                DEBUG = debug_var.get()
                ARM_TIMEOUT = float(arm_var.get())
                DOUBLE_TAP_TIMEOUT = float(dtap_var.get())
                OSD_INFO_MS = int(round(float(info_sec_var.get()) * 1000))
                OSD_CANCEL_MS = int(round(float(cancel_sec_var.get()) * 1000))
                passthrough_cb.configure(
                    text=f"無変換キーの1回押しを IME 等へそのまま渡す（{DOUBLE_TAP_TIMEOUT:g}秒待機後に送出）"
                )
                save_config(_current_config_dict())
                log(
                    f"設定更新: 受付通知={'ON' if SHOW_STATUS_OSD else 'OFF'}, "
                    f"ビープ音={'ON' if BEEP else 'OFF'}, "
                    f"1回押し送信={'ON' if PASSTHROUGH_SINGLE_TAP else 'OFF'}, "
                    f"debug={'ON' if DEBUG else 'OFF'}, "
                    f"受付={ARM_TIMEOUT:g}s, 連打={DOUBLE_TAP_TIMEOUT:g}s, "
                    f"表示={OSD_INFO_MS / 1000:g}s, 取消表示={OSD_CANCEL_MS / 1000:g}s"
                )
                _refresh_logs()

            passthrough_cb.configure(command=_apply_and_save)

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

            passthrough_cb.pack(anchor="w", pady=(4, 0))

            ttk.Checkbutton(
                opt_frame,
                text="デバッグモードを有効にする",
                variable=debug_var,
                command=_apply_and_save,
            ).pack(anchor="w", pady=(4, 0))

            # 待ち時間・表示時間（選択式のみ・手入力不可）
            time_frame = ttk.Frame(opt_frame)
            time_frame.pack(fill="x", pady=(8, 0))

            ttk.Label(time_frame, text="キー受付時間(秒):").grid(row=0, column=0, sticky="w", padx=(0, 4), pady=2)
            arm_cb = ttk.Combobox(
                time_frame,
                textvariable=arm_var,
                values=[f"{v:g}" for v in ARM_TIMEOUT_CHOICES],
                state="readonly",
                width=6,
            )
            arm_cb.grid(row=0, column=1, sticky="w", padx=(0, 14), pady=2)
            arm_cb.bind("<<ComboboxSelected>>", _apply_and_save)

            ttk.Label(time_frame, text="連打判定(秒):").grid(row=0, column=2, sticky="w", padx=(0, 4), pady=2)
            dtap_cb = ttk.Combobox(
                time_frame,
                textvariable=dtap_var,
                values=[f"{v:g}" for v in DOUBLE_TAP_CHOICES],
                state="readonly",
                width=6,
            )
            dtap_cb.grid(row=0, column=3, sticky="w", pady=2)
            dtap_cb.bind("<<ComboboxSelected>>", _apply_and_save)

            ttk.Label(time_frame, text="情報表示時間(秒):").grid(row=1, column=0, sticky="w", padx=(0, 4), pady=2)
            info_cb = ttk.Combobox(
                time_frame,
                textvariable=info_sec_var,
                values=[f"{v / 1000:g}" for v in OSD_INFO_MS_CHOICES],
                state="readonly",
                width=6,
            )
            info_cb.grid(row=1, column=1, sticky="w", padx=(0, 14), pady=2)
            info_cb.bind("<<ComboboxSelected>>", _apply_and_save)

            ttk.Label(time_frame, text="取消通知時間(秒):").grid(row=1, column=2, sticky="w", padx=(0, 4), pady=2)
            cancel_cb = ttk.Combobox(
                time_frame,
                textvariable=cancel_sec_var,
                values=[f"{v / 1000:g}" for v in OSD_CANCEL_MS_CHOICES],
                state="readonly",
                width=6,
            )
            cancel_cb.grid(row=1, column=3, sticky="w", pady=2)
            cancel_cb.bind("<<ComboboxSelected>>", _apply_and_save)

            def _reset_times():
                arm_var.set("2")
                dtap_var.set("0.3")
                info_sec_var.set("2")
                cancel_sec_var.set("1.2")
                _apply_and_save()

            ttk.Button(time_frame, text="時間を既定に戻す", command=_reset_times).grid(
                row=0, column=4, rowspan=2, sticky="e", padx=(14, 0)
            )
            time_frame.columnconfigure(4, weight=1)

            key_row = ttk.Frame(opt_frame)
            key_row.pack(fill="x", pady=(8, 0))
            ttk.Label(key_row, text=f"起動トリガー: {TRIGGER_PRESETS[TRIGGER_PRESET][0]}").pack(side="left")
            ttk.Button(key_row, text="キー設定を開く...", command=lambda: _open_key_settings(win)).pack(side="right")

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

            # ライセンス表記（1行）
            ttk.Label(
                main_frame,
                text="MIT License（同梱ライセンスは THIRD_PARTY_NOTICES.txt を参照）",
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
        show_current_desktop_osd()
    else:
        log(f"{n}番への切り替えを確認できませんでした（現在 {idx + 1}番）")


def step_adjacent(delta):
    """現在の仮想デスクトップから左(delta=-1)または右(delta=+1)へ1つ移動する。"""
    count, idx = read_state()
    if count == 0 or idx is None:
        log("現在位置を取得できませんでした")
        return
    target = idx + delta
    if target < 0 or target >= count:
        edge = "先頭" if delta < 0 else "末尾"
        dlog(f"これ以上移動できません（{edge}・現在 {idx + 1} / {count} 番）")
        beep(400, 60)
        if SHOW_STATUS_OSD:
            msg = "これ以上左のデスクトップはありません" if delta < 0 else "これ以上右のデスクトップはありません"
            show_osd(f"仮想デスクトップ  {idx + 1} / {count}", msg, accent="#f59e0b", duration_ms=OSD_CANCEL_MS)
        return
    switch_to(target + 1)


_DIALOG_LOCK = threading.Lock()


def _send_win_ctrl_combo(vk):
    """Win + Ctrl + 指定キー を安全に送出する。"""
    if not wait_modifiers_released():
        log("修飾キーが離されなかったため中止")
        return False
    _send(VK_LWIN)
    _send(VK_LCONTROL)
    try:
        _send(vk)
        _send(vk, up=True)
    finally:
        _send(VK_LCONTROL, up=True)
        _send(VK_LWIN, up=True)
    return True


def create_desktop_now():
    """新しい仮想デスクトップを即座に作成し、移動後の番号・名前を画面表示する（Win+Ctrl+D 代行）。"""
    prev_desks, prev_idx = _read_raw_desktops()
    prev_count = len(prev_desks)
    prev_cur = prev_desks[prev_idx] if prev_idx is not None else None
    if not _send_win_ctrl_combo(ord("D")):
        return
    end = time.perf_counter() + STEP_TIMEOUT
    while time.perf_counter() < end:
        desks, idx = _read_raw_desktops()
        if len(desks) > prev_count and idx is not None and desks[idx] != prev_cur:
            break
        time.sleep(POLL)
    count, idx, desk_name = read_desktop_info()
    if idx is not None:
        log(f"仮想デスクトップを新規作成: {idx + 1} / {count}（{desk_name}）")
        show_osd(f"新規デスクトップ作成  {idx + 1} / {count}", desk_name, accent="#22c55e", duration_ms=OSD_INFO_MS)
    else:
        log("新規作成したデスクトップの現在位置を取得できませんでした")


def delete_desktop_prompt():
    """現在の番号・名前を確認ダイアログで表示し、Yes なら削除する（Win+Ctrl+F4 代行）。"""
    if not _DIALOG_LOCK.acquire(blocking=False):
        dlog("確認ダイアログを既に表示中です")
        return

    def _worker():
        try:
            count, idx, desk_name = read_desktop_info()
            if count == 0 or idx is None:
                log("現在位置を取得できませんでした")
                return
            if count <= 1:
                dlog("デスクトップが1枚のみのため削除できません")
                user32.MessageBoxW(
                    None,
                    "仮想デスクトップが 1 枚のみのため削除できません。",
                    "vdswitch - 削除不可",
                    MB_OK | MB_ICONINFORMATION | MB_TOPMOST,
                )
                return
            ans = user32.MessageBoxW(
                None,
                f"現在の仮想デスクトップを削除してもよろしいですか？\n\n位置：{idx + 1}枚目（全{count}枚）\n名前：{desk_name}",
                "vdswitch - 削除確認",
                MB_YESNO | MB_ICONQUESTION | MB_DEFBUTTON2 | MB_TOPMOST,
            )
            if ans != IDYES:
                dlog("仮想デスクトップの削除をキャンセルしました")
                return
            time.sleep(0.05)
            if not _send_win_ctrl_combo(VK_F4):
                return
            end = time.perf_counter() + STEP_TIMEOUT
            while time.perf_counter() < end:
                if read_state()[0] < count:
                    break
                time.sleep(POLL)
            new_count, new_idx, new_name = read_desktop_info()
            log(f"仮想デスクトップを削除: 残り {new_count} 枚 / 現在 {new_idx + 1 if new_idx is not None else '?'}番（{new_name}）")
            if SHOW_STATUS_OSD and new_idx is not None:
                show_osd(f"削除完了  {new_idx + 1} / {new_count}", new_name, accent="#0ea5e9", duration_ms=OSD_INFO_MS)
        except Exception as e:
            log("削除エラー:", repr(e))
        finally:
            _DIALOG_LOCK.release()

    threading.Thread(target=_worker, daemon=True).start()


# ---------------------------------------------------------------- 受付状態の管理
class Prefix:
    def __init__(self, preset_key):
        self.label, self.trigger_mods, self.trigger_vk, self.is_double_tap = _trigger_params_of(preset_key)
        self.trigger_registered = True
        self.last_recover_try = 0.0
        self.until = None       # 受付中なら締切時刻
        self.last_tap = None    # 1回目のトリガー押下時刻
        self._armed_keys = ()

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

    def switch_trigger(self, new_preset_key):
        """メインスレッド上でトリガーキーを安全に切り替える（失敗時は元へ戻す）。"""
        new_label, new_mods, new_vk, new_dt = _trigger_params_of(new_preset_key)
        old_state = (self.label, self.trigger_mods, self.trigger_vk, self.is_double_tap)
        self.disarm()
        self.last_tap = None
        user32.UnregisterHotKey(None, ID_TRIGGER)
        if user32.RegisterHotKey(None, ID_TRIGGER, new_mods, new_vk):
            self.label, self.trigger_mods, self.trigger_vk, self.is_double_tap = new_label, new_mods, new_vk, new_dt
            self.trigger_registered = True
            return True, ""
        err = ctypes.get_last_error()
        self.label, self.trigger_mods, self.trigger_vk, self.is_double_tap = old_state
        self.trigger_registered = bool(user32.RegisterHotKey(None, ID_TRIGGER, self.trigger_mods, self.trigger_vk))
        return False, f"err={err}"

    def ensure_trigger_registered(self):
        """一時的な競合等でトリガー登録が外れていた場合に自動復旧する。"""
        if self.trigger_registered:
            return
        now = time.perf_counter()
        if (now - self.last_recover_try) >= 0.5:
            self._register_trigger(retries=2, delay=0.01)

    def on_trigger(self):
        """2回連打モードなら2連打で受付開始、1回押しモードなら即受付開始。"""
        if not self.is_double_tap:
            self.last_tap = None
            self.arm()
            return
        now = time.perf_counter()
        if self.last_tap is not None and (now - self.last_tap) <= DOUBLE_TAP_TIMEOUT:
            self.last_tap = None
            self.arm()
        else:
            self.last_tap = now
            dlog("トリガー1回目（2回目待ち）")

    def check_single_tap_timeout(self):
        """2回目が来なかった場合、設定がONなら物理キー解放後に単発キーをアプリへ再送する。"""
        if not self.is_double_tap or self.last_tap is None:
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
            self._armed_keys = _build_armed_keys(KEY_BINDS)
            for hid, mods, vk in self._armed_keys:
                if not user32.RegisterHotKey(None, hid, mods | MOD_NOREPEAT, vk):
                    dlog(f"受付キー登録失敗 id={hid} vk={hex(vk)}")
        self.until = time.perf_counter() + ARM_TIMEOUT
        dlog("受付開始")
        beep(1200, 40)
        if SHOW_STATUS_OSD:
            b = KEY_BINDS
            show_osd(
                "vdswitch  入力受付中",
                f"1〜9 / {b['left']},{b['right']}: 移動  /  {b['info']}: 確認  /  {b['create']}: 作成  /  {b['delete']}: 削除  /  {b['config']}: 設定  /  {b['quit']}: 終了",
                accent="#22c55e",
                duration_ms=int(ARM_TIMEOUT * 1000),
            )

    def disarm(self, reason=None):
        if not self.armed:
            return
        for hid, _, _ in self._armed_keys:
            user32.UnregisterHotKey(None, hid)
        self._armed_keys = ()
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
        label, mods, t_vk, _ = _trigger_params_of(TRIGGER_PRESET)
        if not user32.RegisterHotKey(None, ID_TRIGGER, mods, t_vk):
            log(f"トリガーキー登録失敗（他アプリが使用中の可能性）: {label} ({hex(t_vk)})")
            return

        quit_event = threading.Event()
        ensure_ui_worker(quit_event)

        if not CONFIG_PATH.exists():
            save_config(_current_config_dict())

        count, idx, desk_name = read_desktop_info()
        pos_str = f"{idx + 1}番（{desk_name}）" if idx is not None else "不明"
        log(f"起動: デスクトップ {count} 枚 / 現在 {pos_str}")
        b = KEY_BINDS
        log(f"{label} → {ARM_TIMEOUT:g}秒以内に 1..9,{b['left']},{b['right']} で移動 / {b['info']} で確認 / {b['create']} で作成 / {b['delete']} で削除 / {b['config']} で設定 / {b['quit']} で終了")

        msg = wintypes.MSG()
        prefix = Prefix(TRIGGER_PRESET)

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

                    try:
                        while True:
                            new_preset, done_ev, res_dict = _TRIGGER_REQ_QUEUE.get_nowait()
                            ok, err = prefix.switch_trigger(new_preset)
                            res_dict["ok"] = ok
                            res_dict["err"] = err
                            done_ev.set()
                    except queue.Empty:
                        pass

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
                        elif hid in ID_CREATE_KEYS and prefix.armed:
                            prefix.disarm()
                            try:
                                create_desktop_now()
                            except Exception as e:
                                log("新規作成エラー:", repr(e))
                        elif hid in ID_DELETE_KEYS and prefix.armed:
                            prefix.disarm()
                            delete_desktop_prompt()
                        elif hid in ID_LEFT_KEYS and prefix.armed:
                            prefix.disarm()
                            try:
                                step_adjacent(-1)
                            except Exception as e:
                                log("エラー:", repr(e))
                        elif hid in ID_RIGHT_KEYS and prefix.armed:
                            prefix.disarm()
                            try:
                                step_adjacent(1)
                            except Exception as e:
                                log("エラー:", repr(e))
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
