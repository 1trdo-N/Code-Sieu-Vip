#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Tool RENDER video từ YouTube (tkinter + yt-dlp + ffmpeg)

  • Dán link YouTube HOẶC quét cả kênh / playlist rồi tick chọn video cần render.
  • Có thể CẮT phút đầu: chỉ render từ phút bạn yêu cầu (vd 2, 2.5 hoặc 2:30).
  • Giữ nguyên N phút đầu (hình + tiếng gốc) tính từ mốc bắt đầu.
  • Phần còn lại: cứ mỗi N GIÂY (tùy ý, vd 5 / 10 / 30 / 90) lấy 1 ảnh NGẪU NHIÊN trong đúng khoảng đó,
    giữ đứng yên đến hết khoảng ấy.
  • Âm thanh là âm thanh gốc, chạy liền mạch. Tùy chọn: CHÈN NHẠC giữa video — khi video chạy đến X% thì
    DỪNG ở 1 hình, phát ĐỦ các bài (thứ tự ngẫu nhiên, không cắt), xong video chạy tiếp.
  • Hiệu ứng ảnh: fade, zoom chậm, đen trắng, vignette.
  • Chữ chạy ngang ở dưới cùng video (chạy liên tục xuyên suốt cả video).
  • HIỆU ỨNG ĐỘNG tùy chọn chồng lên cả video: sóng nhạc, thanh EQ, tuyết, mưa, lá, tim, nốt nhạc, viền neon...
  • LOGO tùy chọn: chọn ảnh PNG/JPG, chỉnh cỡ, độ mờ và TỌA ĐỘ (kéo chuột trên khung xem hoặc nhập số).
  • Render ĐA LUỒNG: nhiều video song song + nhiều đoạn ảnh song song trong mỗi video.
  • Nút XEM TRƯỚC: render thử ~40 giây với đúng cài đặt hiện tại rồi mở bằng trình phát.

Cần: ffmpeg + ffprobe (trong PATH hoặc để cạnh file này).
Chạy:  python render_youtube.py
"""
import datetime
import json
import os
import queue
import random
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
import tkinter.font as tkfont
import urllib.parse
import urllib.request
import webbrowser
import zipfile
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_EXCEPTION
from fractions import Fraction
from tkinter import filedialog, messagebox, ttk


def ensure_ytdlp():
    """Cài yt-dlp[default] (kèm yt-dlp-ejs, cần để giải thử thách JavaScript của YouTube)."""
    need = False
    try:
        import yt_dlp  # noqa: F401
    except ImportError:
        need = True
    else:
        try:
            import yt_dlp_ejs  # noqa: F401
        except ImportError:
            need = True
    if need:
        try:
            subprocess.check_call([sys.executable, "-m", "pip", "install", "-U", "yt-dlp[default]"])
        except Exception:  # noqa
            subprocess.check_call([sys.executable, "-m", "pip", "install", "-U", "yt-dlp"])


ensure_ytdlp()
for _d in (os.path.join(os.path.expanduser("~"), ".deno", "bin"),
           os.path.join(os.environ.get("LOCALAPPDATA", ""), "Microsoft", "WinGet", "Links")):
    if _d and os.path.isdir(_d) and _d not in os.environ.get("PATH", ""):
        os.environ["PATH"] = os.environ.get("PATH", "") + os.pathsep + _d
import yt_dlp  # noqa: E402

try:
    from yt_dlp.utils import DownloadCancelled as Cancelled
except ImportError:  # yt-dlp bản cũ
    class Cancelled(Exception):
        pass

NO_WIN = 0x08000000 if os.name == "nt" else 0  # không bật cửa sổ đen khi chạy ffmpeg
IS_WIN = sys.platform.startswith("win")
NORMAL_PRIO = 0x00000020 if os.name == "nt" else 0   # ffmpeg luôn chạy mức ưu tiên thường, kể cả khi ẩn cửa sổ


def _unthrottle(pid=None):
    """Windows 10/11 hay đẩy tiến trình của cửa sổ đang ẩn/thu nhỏ vào 'Efficiency mode' (EcoQoS) làm render chậm
    hẳn đi. Tắt chế độ đó cho tiến trình (mặc định: chính tool này) để chạy ngầm vẫn full tốc độ."""
    if os.name != "nt":
        return
    try:
        import ctypes
        from ctypes import wintypes

        class PTS(ctypes.Structure):
            _fields_ = [("Version", wintypes.ULONG), ("ControlMask", wintypes.ULONG), ("StateMask", wintypes.ULONG)]

        k32 = ctypes.windll.kernel32
        k32.OpenProcess.restype = wintypes.HANDLE
        h = k32.GetCurrentProcess() if pid is None else k32.OpenProcess(0x0200 | 0x1000, False, pid)
        if not h:
            return
        st = PTS(1, 0x1, 0x0)      # PROCESS_POWER_THROTTLING_EXECUTION_SPEED: điều khiển=bật, trạng thái=TẮT bóp
        k32.SetProcessInformation(h, 4, ctypes.byref(st), ctypes.sizeof(st))
        if pid is not None:
            k32.CloseHandle(h)
    except Exception:  # noqa
        pass


def keep_awake(on):
    """Đang render thì không cho máy tự ngủ / tắt màn hình làm gián đoạn."""
    if os.name != "nt":
        return
    try:
        import ctypes
        ctypes.windll.kernel32.SetThreadExecutionState(0x80000000 | (0x00000001 | 0x00000040 if on else 0))
    except Exception:  # noqa
        pass


def flash_window(win):
    """Nháy biểu tượng trên thanh tác vụ khi render xong lúc đang thu nhỏ."""
    if os.name != "nt":
        return
    try:
        import ctypes
        from ctypes import wintypes

        class FLASHW(ctypes.Structure):
            _fields_ = [("cbSize", wintypes.UINT), ("hwnd", wintypes.HWND), ("dwFlags", wintypes.DWORD),
                        ("uCount", wintypes.UINT), ("dwTimeout", wintypes.DWORD)]

        hwnd = ctypes.windll.user32.GetParent(win.winfo_id()) or win.winfo_id()
        fl = FLASHW(ctypes.sizeof(FLASHW), hwnd, 0x0000000F, 6, 0)     # nháy cả biểu tượng + thanh tác vụ
        ctypes.windll.user32.FlashWindowEx(ctypes.byref(fl))
    except Exception:  # noqa
        pass
SETTINGS_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "render_settings.json")
FFMPEG_URL = "https://github.com/yt-dlp/FFmpeg-Builds/releases/download/latest/ffmpeg-master-latest-win64-gpl.zip"
PREVIEW_UNIT = 8.0      # xem trước: khoảng thời gian mỗi ảnh tối đa 8 giây
PREVIEW_MUSIC = 10.0    # xem trước: đoạn nhạc chèn tối đa 10 giây
PREVIEW_HEAD = 8.0      # xem trước: đoạn giữ nguyên = 8 giây
PREVIEW_LEN = 40        # xem trước: tải đúng 40 giây từ mốc bắt đầu

FONT_CANDIDATES = [
    r"C:\Windows\Fonts\segoeuib.ttf", r"C:\Windows\Fonts\arialbd.ttf",
    r"C:\Windows\Fonts\segoeui.ttf", r"C:\Windows\Fonts\arial.ttf", r"C:\Windows\Fonts\tahoma.ttf",
    "/System/Library/Fonts/Supplemental/Arial Bold.ttf", "/System/Library/Fonts/Supplemental/Arial.ttf",
    "/Library/Fonts/Arial.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
    "/usr/share/fonts/TTF/DejaVuSans.ttf", "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
    "/usr/share/fonts/truetype/noto/NotoSans-Regular.ttf",
]
# bảng màu giao diện
C_BG, C_CARD, C_BORDER = "#f4f6fa", "#ffffff", "#d5d9e0"
C_TEXT, C_MUTED = "#1f2937", "#6b7280"
C_PRIMARY, C_PRIMARY_D = "#2563eb", "#1d4ed8"
C_DANGER, C_DANGER_D = "#dc2626", "#b91c1c"
C_OK, C_WARN = "#15803d", "#b45309"
MARQUEE_COLORS = {"Trắng": "white", "Vàng": "yellow", "Đỏ": "red", "Xanh lá": "lime", "Xanh dương": "cyan"}


# ---------------------------------------------------------------- tìm ffmpeg / font
def find_bin(name):
    w = shutil.which(name)
    if w:
        return w
    exe = name + (".exe" if os.name == "nt" else "")
    here = os.path.dirname(os.path.abspath(__file__))
    cands = [os.path.join(here, exe), os.path.join(here, "ffmpeg", exe),
             os.path.join(here, "ffmpeg", "bin", exe), os.path.join(here, "bin", exe)]
    if os.name == "nt":
        cands.append(os.path.join("C:\\ffmpeg\\bin", exe))
    for p in cands:
        if os.path.isfile(p):
            return p
    return None


def find_font():
    for p in FONT_CANDIDATES:
        if os.path.isfile(p):
            return p
    return ""


FFMPEG = find_bin("ffmpeg")
FFPROBE = find_bin("ffprobe")


def find_js_runtime():
    """-> ('deno'|'node', đường dẫn) hoặc None. Tìm cả những chỗ Deno hay được cài mà chưa vào PATH."""
    for name in ("deno", "node"):
        w = shutil.which(name)
        if w:
            return name, w
        exe = name + (".exe" if os.name == "nt" else "")
        home = os.path.expanduser("~")
        cands = [os.path.join(home, ".deno", "bin", exe)]
        if os.name == "nt":
            cands += [os.path.join(os.environ.get("LOCALAPPDATA", ""), "Microsoft", "WinGet", "Links", exe),
                      os.path.join(os.environ.get("ProgramFiles", ""), "nodejs", exe)]
        for c in cands:
            if c and os.path.isfile(c):
                return name, c
    return None


def local_cookie_file():
    """cookies.txt đặt cạnh file này (tự dùng nếu có)."""
    here = os.path.dirname(os.path.abspath(__file__))
    for n in ("cookies.txt", "youtube_cookies.txt"):
        f = os.path.join(here, n)
        if os.path.isfile(f) and os.path.getsize(f) > 100:
            return f
    return None


# giới hạn số lượt tải YouTube cùng lúc (tải dồn dập 1 IP/1 tài khoản rất dễ bị đánh dấu là bot)
DL_SEM = threading.Semaphore(2)


# ---------------------------------------------------------------- tiện ích chung
class Cancel(Exception):
    pass


def parse_minutes(s, default=0.0):
    """'5' -> 5 ; '5.5' -> 5.5 ; '5:30' -> 5.5 (mm:ss) ; '1:05:30' -> 65.5 (hh:mm:ss)."""
    s = str(s).strip().replace(",", ".")
    if not s:
        return default
    try:
        if ":" in s:
            p = [float(x) for x in s.split(":")]
            if len(p) == 2:
                return p[0] + p[1] / 60.0
            if len(p) == 3:
                return p[0] * 60 + p[1] + p[2] / 60.0
            return default
        return float(s)
    except ValueError:
        return default


def fmt_dur(sec):
    if not sec:
        return "--:--"
    sec = int(sec)
    h, r = divmod(sec, 3600)
    m, s = divmod(r, 60)
    return f"{h}:{m:02d}:{s:02d}" if h else f"{m}:{s:02d}"


def fmt_views(n):
    """1234567 -> '1.2M', 85300 -> '85.3K'."""
    try:
        n = int(n)
    except (TypeError, ValueError):
        return "--"
    if n >= 1_000_000_000:
        return f"{n / 1e9:.1f}B".replace(".0B", "B")
    if n >= 1_000_000:
        return f"{n / 1e6:.1f}M".replace(".0M", "M")
    if n >= 1_000:
        return f"{n / 1e3:.1f}K".replace(".0K", "K")
    return str(n)


def fmt_date(d):
    """'20240131' -> '31/01/2024'."""
    d = str(d or "")
    return f"{d[6:8]}/{d[4:6]}/{d[:4]}" if re.fullmatch(r"\d{8}", d) else "--"


def entry_date(e):
    """Ngày đăng dạng YYYYMMDD từ dữ liệu yt-dlp ('' nếu không có)."""
    d = e.get("upload_date")
    if d:
        return str(d)
    ts = e.get("timestamp") or e.get("release_timestamp")
    if ts:
        try:
            return datetime.datetime.fromtimestamp(int(ts), datetime.timezone.utc).strftime("%Y%m%d")
        except (OverflowError, OSError, ValueError):
            pass
    return ""


# lần bấm đầu vào tiêu đề cột: True = giảm dần (mới nhất / nhiều view / dài nhất lên đầu)
SORT_DEFAULT_DESC = {"date": True, "views": True, "dur": True, "title": False, "order": False}


def sort_key(it, col):
    if col == "title":
        return (it.get("title") or "").lower()
    if col == "date":      # cùng ngày (hoặc chưa biết ngày) thì theo thứ tự quét: số nhỏ = mới hơn
        return (it.get("date") or "", -int(it.get("order", 0)))
    if col == "views":
        v = it.get("views")
        return v if v is not None else -1
    if col == "dur":
        return it.get("dur") or -1
    return int(it.get("order", 0))


def order_by(pairs, col, rev):
    """pairs: [(khóa, dict video)] -> danh sách khóa đã sắp xếp."""
    return [k for k, _ in sorted(pairs, key=lambda p: sort_key(p[1], col), reverse=rev)]


def mark_heads(tree, heads, col, rev):
    for c, t in heads.items():
        tree.heading(c, text=t + ((" ▼" if rev else " ▲") if c == col else ""))


def plan_parts(t0, t1, interval):
    """Chia đoạn [t0, t1) thành từng khoảng `interval` giây (khoảng cuối có thể ngắn hơn).
    Mỗi khoảng sẽ lấy 1 ảnh random."""
    parts, t = [], t0
    while t < t1 - 1e-6:
        e = min(t + interval, t1)
        parts.append((t, e))
        t = e
    return parts


def probe_duration(path):
    """Độ dài (giây) của 1 file âm thanh; 0 nếu không đọc được."""
    if not FFPROBE:
        return 0.0
    try:
        r = subprocess.run([FFPROBE, "-v", "error", "-show_entries", "format=duration",
                            "-of", "default=nw=1:nk=1", path], capture_output=True, text=True,
                           encoding="utf-8", errors="replace", creationflags=NO_WIN, timeout=30)
        return float((r.stdout or "").strip() or 0)
    except Exception:  # noqa
        return 0.0


_PATH_LOCK = threading.Lock()


def unique_path(folder, base, ext=".mp4"):
    p = os.path.join(folder, base + ext)
    n = 2
    while os.path.exists(p):
        p = os.path.join(folder, f"{base} ({n}){ext}")
        n += 1
    return p


def reserve_path(folder, base, ext=".mp4"):
    """Giữ chỗ tên file (an toàn khi nhiều video render song song cùng tên)."""
    with _PATH_LOCK:
        p = unique_path(folder, base, ext)
        open(p, "wb").close()
        return p


# ---------------------------------------------------------------- lõi render
# ---------------------------------------------------------------- hiệu ứng động + logo (chồng lên video cuối)
# (khoá, nhãn hiển thị, nhóm). Mọi hiệu ứng được vẽ bằng filter ffmpeg, không cần ảnh/clip ngoài.
OVERLAY_FX = [
    ("wave", "🌊 Sóng nhạc"), ("eq", "🎚 Thanh EQ"), ("snow", "❄ Tuyết rơi"),
    ("leaves", "🍃 Lá bay"), ("sparkle", "✨ Sao lấp lánh"), ("bokeh", "💫 Đốm sáng"),
    ("rain", "🌧 Mưa rơi"), ("notes", "♪ Nốt nhạc bay"), ("hearts", "💗 Tim bay lên"),
    ("petals", "🌸 Cánh hoa rơi"), ("subscribe", "🔔 Nút đăng ký"), ("neon", "🟪 Viền neon"),
    ("chase", "💡 Viền đèn chạy"), ("rainbow", "🌈 Viền cầu vồng"),
]
FX_DENSITY = {"Ít": 0.5, "Vừa": 1.0, "Nhiều": 1.8}
FX_SPEED = {"Chậm": 0.6, "Vừa": 1.0, "Nhanh": 1.7}
LOGO_PRESETS = {  # tên: (X%, Y%)  — vị trí trong khoảng trống còn lại: 0 = sát trái/trên, 100 = sát phải/dưới
    "Trên trái": (2, 3), "Trên giữa": (50, 3), "Trên phải": (98, 3),
    "Giữa": (50, 50),
    "Dưới trái": (2, 90), "Dưới giữa": (50, 90), "Dưới phải": (98, 90),
    "Tùy chỉnh": None,
}


def _still(fps):
    """Tính 1 khung rồi lặp lại mãi (nhanh hơn nhiều so với tính lại từng khung)."""
    return f",trim=end_frame=1,loop=loop=-1:size=1,setpts=N/({fps})/TB"


def _sprite(name, w, h, fps, rgb, a_expr, blur=0.0):
    r, g, b = rgb
    s = (f"color=c=black@0:s={max(2, int(w))}x{max(2, int(h))}:r={fps},format=gbrap,"
         f"geq=r={r}:g={g}:b={b}:a='{a_expr}'")
    if blur:
        s += f",gblur=sigma={blur:.2f}"
    return f"{s},format=yuva420p{_still(fps)}[{name}]"


def build_overlay_graph(ov, logo, w, h, fps, has_logo_input, font_ok):
    """Tạo filtergraph (chuỗi text) chồng hiệu ứng động + logo lên video cuối.
    Đầu vào: [0:v] video ghép, [1:a] âm thanh, [2:v] ảnh logo (nếu có). Đầu ra: [vout].
    Mọi chuyển động là hàm của thời gian t nên liền mạch suốt cả video."""
    rnd = random.Random(20240601)
    k = h / 720.0                                   # hệ số theo độ phân giải
    dens = float(ov.get("density", 1.0)) if ov else 1.0
    spd = float(ov.get("speed", 1.0)) if ov else 1.0
    effects = list(ov.get("effects", [])) if ov else []
    parts, cur, n = [], "v0", [0]
    parts.append("[0:v]format=yuv420p[v0]")

    def nxt():
        n[0] += 1
        return n[0]

    def add_overlay(src, x, y, enable=None):
        nonlocal cur
        out = f"c{nxt()}"
        en = f":enable='{enable}'" if enable else ""
        parts.append(f"[{cur}][{src}]overlay=x='{x}':y='{y}'{en}:shortest=1[{out}]")
        cur = out

    def count(base):
        return max(1, int(round(base * dens * max(0.8, min(2.0, w / 1280.0)))))

    def particles(base, size_rng, rgbs, alpha, vrng, sway, rising=False, shape="circle", blur=0.0,
                  alpha_rng=(0.6, 1.0)):
        for _ in range(count(base)):
            s = int(rnd.uniform(*size_rng) * k) // 2 * 2 + 2
            rgb = rnd.choice(rgbs)
            sc = 2.0 / s
            a_mul = rnd.uniform(*alpha_rng)
            dx, dy = f"((X+0.5)*{sc:.5f}-1)", f"((Y+0.5)*{sc:.5f}-1)"
            if shape == "circle":
                e = f"clip((1-hypot({dx},{dy}))*5,0,1)"
            elif shape == "ellipse":        # lá / cánh hoa xoay 35°
                e = (f"clip((1-hypot(({dx}*0.82+{dy}*0.57)*1,({dy}*0.82-{dx}*0.57)*2.6))*4,0,1)")
            elif shape == "bokeh":
                e = f"clip((1-hypot({dx},{dy}))*3,0,1)*(0.55+0.45*gt(hypot({dx},{dy}),0.78))"
            elif shape == "heart":
                hx, hy = f"({dx}*1.25)", f"(-({dy}-0.1)*1.25)"
                e = f"if(lt(pow({hx}*{hx}+{hy}*{hy}-1,3)-{hx}*{hx}*pow({hy},3),0),1,0)"
            elif shape == "note":
                ux, uy = f"(({dx}+1)/2)", f"(({dy}+1)/2)"
                head = f"lt(hypot(({ux}-0.32)/0.22,({uy}-0.80)/0.15),1)"
                stem = f"between({ux},0.46,0.58)*between({uy},0.10,0.80)"
                flag = f"between({ux},0.58,0.88)*lt(abs(({uy}-0.10)-({ux}-0.58)*1.25),0.07)"
                e = f"clip({head}+{stem}+{flag},0,1)"
            else:
                e = "1"
            name = f"p{nxt()}"
            parts.append(_sprite(name, s, s, fps, rgb, f"255*{a_mul:.2f}*{alpha}*{e}" if alpha != 1 else
                                 f"255*{a_mul:.2f}*{e}", blur))
            v = rnd.uniform(*vrng) * k * spd
            x0 = rnd.uniform(0, w)
            y0 = rnd.uniform(0, h + 2 * s)
            amp = rnd.uniform(0.4, 1.0) * sway * k
            wf = rnd.uniform(0.5, 1.6) * spd
            ph = rnd.uniform(0, 6.28)
            xe = f"mod({x0:.1f}+{amp:.1f}*sin(t*{wf:.3f}+{ph:.2f})+{w + 2 * s},{w + 2 * s})-{s}" if amp > 0 else f"{x0:.1f}"
            if rising:
                ye = f"{h + s}-mod({y0:.1f}+{v:.2f}*t,{h + 2 * s})"
            else:
                ye = f"mod({y0:.1f}+{v:.2f}*t,{h + 2 * s})-{s}"
            add_overlay(name, xe, ye)

    WHITE = [(255, 255, 255)]
    audio_users = [e for e in ("wave", "eq") if e in effects]
    if audio_users:
        if len(audio_users) == 2:
            parts.append("[1:a]asplit=2[aw][ae]")
            alab = {"wave": "[aw]", "eq": "[ae]"}
        else:
            alab = {audio_users[0]: "[1:a]"}

    for e in effects:
        if e == "snow":
            particles(26, (4, 9), WHITE, 1, (22, 55), 25, shape="circle", blur=0.5, alpha_rng=(0.35, 0.65))   # xa
            particles(14, (9, 17), WHITE, 1, (55, 95), 45, shape="circle", blur=0.9, alpha_rng=(0.6, 0.9))     # giữa
            particles(5, (20, 34), WHITE, 1, (95, 150), 60, shape="circle", blur=2.2, alpha_rng=(0.3, 0.55))   # gần, mờ
        elif e == "leaves":
            particles(14, (22, 38), [(96, 160, 60), (190, 140, 40), (150, 190, 70), (205, 95, 40)], 1,
                      (45, 90), 80, shape="ellipse")
        elif e == "petals":
            particles(14, (10, 18), [(255, 183, 208), (255, 150, 185), (255, 215, 228)], 1,
                      (22, 50), 45, shape="ellipse", alpha_rng=(0.55, 0.85))
            particles(8, (20, 32), [(255, 183, 208), (255, 150, 185), (255, 215, 228)], 1,
                      (50, 90), 70, shape="ellipse", blur=0.8)
        elif e == "rain":
            for _ in range(count(48)):
                sw_, sh_ = max(2, int(rnd.choice((1.5, 2, 2, 3)) * k)), int(rnd.uniform(22, 56) * k)
                name = f"p{nxt()}"
                parts.append(_sprite(name, sw_, sh_, fps, (190, 215, 255),
                                     f"255*{rnd.uniform(0.35, 0.7):.2f}*(0.4+0.6*(Y/{sh_}))"))
                v = rnd.uniform(520, 900) * k * spd
                x0, y0 = rnd.uniform(0, w), rnd.uniform(0, h + 2 * sh_)
                add_overlay(name, f"{x0:.1f}", f"mod({y0:.1f}+{v:.1f}*t,{h + 2 * sh_})-{sh_}")
        elif e == "bokeh":
            particles(14, (45, 120), [(255, 236, 170), (255, 200, 230), (190, 225, 255), (255, 255, 255)], 1,
                      (8, 26), 30, rising=True, shape="bokeh", blur=1.5, alpha_rng=(0.16, 0.34))
        elif e == "notes":
            particles(10, (30, 48), [(255, 255, 255), (170, 230, 255), (255, 210, 240), (255, 235, 150)], 1,
                      (35, 80), 55, rising=True, shape="note", blur=0.5)
        elif e == "hearts":
            particles(16, (22, 42), [(255, 80, 120), (255, 120, 160), (255, 60, 90), (255, 170, 195)], 1,
                      (40, 95), 45, rising=True, shape="heart", blur=0.6)
        elif e == "sparkle":
            for _ in range(count(26)):
                s = int(rnd.uniform(16, 34) * k) // 2 * 2 + 2
                sc = 2.0 / s
                dx, dy = f"((X+0.5)*{sc:.5f}-1)", f"((Y+0.5)*{sc:.5f}-1)"
                star = f"clip((1-(sqrt(abs({dx}))+sqrt(abs({dy}))))*3,0,1)"
                name = f"p{nxt()}"
                parts.append(_sprite(name, s, s, fps, rnd.choice([(255, 255, 255), (255, 240, 180)]),
                                     f"255*{star}", 0.4))
                per = rnd.uniform(1.6, 3.4) / spd
                add_overlay(name, f"{rnd.uniform(0, w - s):.0f}", f"{rnd.uniform(0, h - s):.0f}",
                            f"lt(mod(t+{rnd.uniform(0, 6):.2f},{per:.2f}),{per * 0.45:.2f})")
        elif e == "wave":
            wh = max(40, int(h * 0.16)) // 2 * 2
            nm = f"w{nxt()}"
            parts.append(f"{alab[e]}showwaves=s={w}x{wh}:mode=cline:rate={fps}:colors=0x7de3ff@0.95,format=yuva420p[{nm}]")
            add_overlay(nm, "0", f"{h - wh - int(h * 0.07)}")
        elif e == "eq":
            eh = max(60, int(h * 0.22)) // 2 * 2
            nm = f"q{nxt()}"
            parts.append(f"{alab[e]}showfreqs=s={w}x{eh}:mode=bar:fscale=log:ascale=sqrt:win_size=2048:"
                         f"rate={fps}:colors=0x00e5ff|0xff4fd8:averaging=4,format=yuva420p[{nm}]")
            add_overlay(nm, "0", f"{h - eh - int(h * 0.07)}")
        elif e == "subscribe":
            if font_ok:
                bw, bh = int(h * 0.42), int(h * 0.085)
                nm = f"b{nxt()}"
                parts.append(f"color=c=0xE62117:s={bw}x{bh}:r={fps},format=rgba,"
                             f"drawtext=textfile=sub.txt:fontfile=marquee_font.ttf:expansion=none:fontsize={int(bh * 0.5)}:"
                             f"fontcolor=white:x=(w-text_w)/2:y=(h-text_h)/2,"
                             f"drawbox=x=0:y=0:w=iw:h=ih:color=white@0.9:t=2,format=yuva420p[{nm}]")
                m = int(h * 0.04)
                add_overlay(nm, f"if(lt(mod(t,35),8),-{bw}+({bw}+{m})*min(1,mod(t,35)/0.4),-{bw})",
                            f"{int(h * 0.78)}")
        elif e in ("neon", "rainbow"):
            th = max(4, int(h * 0.008))
            nm = f"f{nxt()}"
            st = _still(fps)
            if e == "neon":
                parts.append(f"color=c=black@0:s={w}x{h}:r={fps},format=rgba,"
                             f"drawbox=x={th}:y={th}:w=iw-{2 * th}:h=ih-{2 * th}:color=0x00e5ff@1:t={th * 2}:replace=1,"
                             f"gblur=sigma={th * 1.3:.1f},format=yuva420p{st},hue=h='70*sin(t*1.4)'[{nm}a]")
                parts.append(f"color=c=black@0:s={w}x{h}:r={fps},format=rgba,"
                             f"drawbox=x={th}:y={th}:w=iw-{2 * th}:h=ih-{2 * th}:color=white@0.95:t={max(2, th // 2)}:replace=1,format=yuva420p{st}[{nm}b]")
                add_overlay(f"{nm}a", "0", "0")
                add_overlay(f"{nm}b", "0", "0")
            else:
                parts.append(f"gradients=s={w}x{h}:r={fps}:c0=red:c1=yellow:c2=lime:c3=cyan:c4=blue:c5=magenta:"
                             f"nb_colors=6:x0=0:y0=0:x1={w}:y1=0:speed=0.00001,format=yuv420p[{nm}g]")
                parts.append(f"color=c=black:s={w}x{h}:r={fps},drawbox=x=0:y=0:w=iw:h=ih:color=white:t={th * 2}:replace=1,"
                             f"format=gray[{nm}m]")
                parts.append(f"[{nm}g][{nm}m]alphamerge,format=yuva420p{st},hue=h='360*t/{max(2.0, 6.0 / spd):.2f}'[{nm}]")
                add_overlay(nm, "0", "0")
        elif e == "chase":
            mg = int(h * 0.025)
            per = 2 * ((w - 2 * mg) + (h - 2 * mg))
            nb = max(20, int(per / (h * 0.09)))
            bs = max(8, int(h * 0.022)) // 2 * 2
            for i in range(nb):
                s_ = per * i / nb
                aw, ah = w - 2 * mg, h - 2 * mg
                if s_ < aw:
                    x, y = mg + s_, mg
                elif s_ < aw + ah:
                    x, y = mg + aw, mg + (s_ - aw)
                elif s_ < 2 * aw + ah:
                    x, y = mg + aw - (s_ - aw - ah), mg + ah
                else:
                    x, y = mg, mg + ah - (s_ - 2 * aw - ah)
                sc = 2.0 / bs
                d = f"hypot((X+0.5)*{sc:.5f}-1,(Y+0.5)*{sc:.5f}-1)"
                name = f"p{nxt()}"
                parts.append(_sprite(name, bs, bs, fps, (255, 224, 120) if i % 2 else (255, 255, 255),
                                     f"255*clip((1-{d})*3,0,1)", 0.8))
                cyc = 6.0
                add_overlay(name, f"{x - bs / 2:.0f}", f"{y - bs / 2:.0f}",
                            f"lt(mod(t*{3.0 * spd:.2f}-{i * 0.5:.2f}+{cyc * 10},{cyc}),{cyc / 2})")

    if logo and has_logo_input:
        lw = max(8, int(w * float(logo.get("width_pct", 15)) / 100.0)) // 2 * 2
        op = max(0.0, min(1.0, float(logo.get("opacity", 100)) / 100.0))
        parts.append(f"[2:v]format=rgba,scale={lw}:-2,colorchannelmixer=aa={op:.3f},format=yuva420p[lg]")
        px = max(0.0, min(100.0, float(logo.get("x_pct", 98))))
        py = max(0.0, min(100.0, float(logo.get("y_pct", 3))))
        out = f"c{nxt()}"
        parts.append(f"[{cur}][lg]overlay=x='(W-w)*{px:.2f}/100':y='(H-h)*{py:.2f}/100':shortest=1[{out}]")
        cur = out
    parts.append(f"[{cur}]format=yuv420p[vout]")
    return ";\n".join(parts)


HW_SEM = threading.Semaphore(3)      # card đồ họa thường chỉ cho ~3 phiên mã hóa cùng lúc
_HW = {"done": False, "enc": None}


def detect_hw_encoder(ffmpeg):
    """Tìm encoder H.264 của card đồ họa chạy được thật (NVENC / QSV / AMF). Không có -> None (dùng CPU)."""
    if _HW["done"]:
        return _HW["enc"]
    _HW["done"] = True
    if not ffmpeg:
        return None
    try:
        out = subprocess.run([ffmpeg, "-hide_banner", "-encoders"], capture_output=True, text=True,
                             encoding="utf-8", errors="replace", creationflags=NO_WIN, timeout=20).stdout
    except Exception:  # noqa
        return None
    for enc in ("h264_nvenc", "h264_qsv", "h264_amf"):
        if enc not in out:
            continue
        try:
            r = subprocess.run([ffmpeg, "-y", "-hide_banner", "-loglevel", "error", "-f", "lavfi", "-i",
                                "color=c=black:s=640x360:r=30:d=0.5", "-pix_fmt", "yuv420p", "-c:v", enc,
                                "-f", "null", "-"], capture_output=True, text=True, creationflags=NO_WIN,
                               timeout=30)
            if r.returncode == 0:
                _HW["enc"] = enc
                break
        except Exception:  # noqa
            pass
    return _HW["enc"]


class Renderer:
    PROG_KEYS = re.compile(r"^(frame|fps|stream_\d+_\d+_q|bitrate|total_size|out_time_us|out_time_ms|"
                           r"out_time|dup_frames|drop_frames|speed|progress)=")

    def __init__(self, log, progress, cancelled, ffmpeg=None, ffprobe=None):
        self.log, self.progress, self.cancelled = log, progress, cancelled
        self.ffmpeg, self.ffprobe = ffmpeg or FFMPEG, ffprobe or FFPROBE
        self.procs = set()           # nhiều tiến trình ffmpeg chạy cùng lúc (đa luồng)
        self.lock = threading.Lock()
        self.aborted = False         # 1 đoạn lỗi -> dừng các đoạn còn lại
        self.cwd = None              # thư mục làm việc của ffmpeg (để dùng đường dẫn tương đối trong drawtext)

    def _stop(self):
        return self.aborted or self.cancelled()

    # --- chạy lệnh
    def kill(self):
        with self.lock:
            procs = list(self.procs)
        for p in procs:
            if p.poll() is None:
                try:
                    p.kill()
                except OSError:
                    pass

    def run(self, args, on_frame=None):
        if self.venc and self.venc in args:
            with HW_SEM:
                return self._run(args, on_frame)
        return self._run(args, on_frame)

    def _run(self, args, on_frame=None):
        if self._stop():
            raise Cancel()
        cmd = [self.ffmpeg, "-y", "-hide_banner", "-loglevel", "error", "-nostats",
               "-progress", "pipe:1"] + args
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                             encoding="utf-8", errors="replace", creationflags=NO_WIN | NORMAL_PRIO, cwd=self.cwd)
        _unthrottle(p.pid)
        with self.lock:
            self.procs.add(p)
        tail = []
        try:
            if self._stop():
                p.kill()
            for line in p.stdout:
                if self._stop():
                    p.kill()
                    break
                m = re.match(r"frame=\s*(\d+)", line)
                if m and on_frame:
                    on_frame(int(m.group(1)))
                elif not self.PROG_KEYS.match(line) and line.strip():
                    tail.append(line.strip())
            rc = p.wait()
        finally:
            with self.lock:
                self.procs.discard(p)
        if self._stop():
            raise Cancel()
        if rc != 0:
            raise RuntimeError("ffmpeg lỗi: " + " | ".join(tail[-6:]))

    def probe_json(self, path):
        r = subprocess.run([self.ffprobe, "-v", "error", "-print_format", "json", "-show_format",
                            "-show_streams", path], capture_output=True, text=True,
                           encoding="utf-8", errors="replace", creationflags=NO_WIN)
        return json.loads(r.stdout or "{}")

    # --- thông tin video gốc
    def info(self, src):
        j = self.probe_json(src)
        v = next((s for s in j.get("streams", []) if s.get("codec_type") == "video"), None)
        a = next((s for s in j.get("streams", []) if s.get("codec_type") == "audio"), None)
        if not v:
            raise RuntimeError("File không có hình ảnh.")
        dur = float(j.get("format", {}).get("duration") or v.get("duration") or 0)
        if dur <= 0:
            raise RuntimeError("Không đọc được độ dài video.")
        try:
            fps = Fraction(v.get("avg_frame_rate") or "0")
            if fps <= 0:
                fps = Fraction(v.get("r_frame_rate") or "30")
        except (ValueError, ZeroDivisionError):
            fps = Fraction(30)
        if fps <= 0 or fps > 240:
            fps = Fraction(30)
        while fps > 30:
            fps /= 2
        fps = fps.limit_denominator(1001)
        w, h = int(v["width"]) // 2 * 2, int(v["height"]) // 2 * 2
        return dict(dur=dur, fps=fps, w=w, h=h, has_audio=a is not None)

    # --- hiệu ứng
    @staticmethod
    def color_filters(fx):
        f = []
        if fx.get("grade") and not fx.get("bw"):   # màu điện ảnh nhẹ: tương phản + bão hòa + hơi nét
            f.append("eq=contrast=1.06:saturation=1.18:gamma=0.97")
        if fx.get("bw"):
            f.append("hue=s=0")
        if fx.get("vignette"):
            f.append("vignette=PI/4")
        return f

    @staticmethod
    def marquee_filter(m, w, h, offset):
        """Chữ chạy ngang dưới cùng. offset = thời điểm (giây) của đoạn này trong video cuối,
        để chữ chạy LIỀN MẠCH qua các đoạn được render riêng."""
        size = max(12, int(h * m["size_pct"] / 100.0))
        speed = w / max(1.0, float(m["secs"]))          # px / giây
        pad = max(4, size // 4)
        margin = int(h * 0.03) + (pad if m.get("box") else 0)
        opts = ["textfile=marquee.txt", "fontfile=marquee_font.ttf", "expansion=none",
                f"fontsize={size}", f"fontcolor={m['color']}",
                f"x='w-mod((t+{offset:.3f})*{speed:.3f},w+text_w)'", f"y=h-text_h-{margin}"]
        if m.get("box"):
            opts += ["box=1", "boxcolor=black@0.55", f"boxborderw={pad}"]
        return "drawtext=" + ":".join(opts)

    venc = None   # encoder GPU đang dùng (None = CPU libx264)

    def vcodec(self, preset, crf, threads, still=False):
        e = self.venc
        if e == "h264_nvenc":
            return ["-c:v", e, "-preset", "p4", "-rc", "vbr", "-cq", str(crf), "-b:v", "0", "-pix_fmt", "yuv420p"]
        if e == "h264_qsv":
            return ["-c:v", e, "-preset", "faster", "-global_quality", str(crf), "-pix_fmt", "nv12"]
        if e == "h264_amf":
            return ["-c:v", e, "-quality", "speed", "-rc", "cqp", "-qp_i", str(crf), "-qp_p", str(crf),
                    "-pix_fmt", "yuv420p"]
        return ["-c:v", "libx264", "-preset", preset, "-crf", str(crf), "-pix_fmt", "yuv420p",
                "-threads", str(threads)] + (["-tune", "stillimage"] if still else [])

    def enc_args(self, fps, preset, crf, threads, still=False):
        return ["-an"] + self.vcodec(preset, crf, threads, still) + ["-r", str(fps), "-video_track_timescale", "90000"]

    def make_head(self, src, out, start, frames, v, marq, preset, crf, threads, on_frame, offset=0.0, fx=None):
        vf = [f"fps={v['fps']}", f"scale={v['w']}:{v['h']}", "setsar=1"]
        if fx:  # chế độ "video chạy bình thường": áp dụng đen trắng / vignette cho cả video
            vf += self.color_filters(fx)
        if marq:
            vf.append(self.marquee_filter(marq, v["w"], v["h"], offset))
        vf.append("format=yuv420p")
        self.run(["-ss", f"{start:.3f}", "-i", src, "-vf", ",".join(vf), "-frames:v", str(frames)]
                 + self.enc_args(v["fps"], preset, crf, threads) + [out], on_frame=on_frame)

    KB_FOCUS = [(0.5, 0.5), (0.2, 0.25), (0.8, 0.25), (0.2, 0.8), (0.8, 0.8), (0.5, 0.2)]

    def make_still(self, img, out, frames, v, fx, marq, offset, preset, crf, threads):
        fps = v["fps"]
        w, h = v["w"], v["h"]
        secs = frames / float(fps)
        zoom = bool(fx.get("zoom"))
        if zoom:
            # phóng ảnh lên 2x TRƯỚC khi zoompan -> chuyển động mượt, không bị rung từng pixel
            vf = [f"scale={w * 2}:{h * 2}:force_original_aspect_ratio=increase:flags=lanczos",
                  f"crop={w * 2}:{h * 2}", "setsar=1"]
            z = fx.get("zoom_pct", 10) / 100.0
            p = f"(on/{max(1, frames - 1)})"
            e = f"({p}*{p}*(3-2*{p}))"                      # smoothstep: vào/ra êm, không giật
            zin = random.random() < 0.65                    # 65% zoom vào, 35% zoom ra
            fxp, fyp = random.choice(self.KB_FOCUS) if fx.get("kb_random", True) else (0.5, 0.5)
            ze = f"1+{z:.4f}*{e}" if zin else f"1+{z:.4f}*(1-{e})"
            vf.append(f"zoompan=z='{ze}':x='(iw-iw/zoom)*{fxp}':y='(ih-ih/zoom)*{fyp}'"
                      f":d={frames}:s={w}x{h}:fps={fps}")
            inp = ["-i", img]
        else:
            vf = [f"scale={w}:{h}:force_original_aspect_ratio=increase", f"crop={w}:{h}", "setsar=1"]
            inp = ["-loop", "1", "-framerate", str(fps), "-i", img]
        vf += self.color_filters(fx)
        if fx.get("fade"):
            d = min(float(fx.get("fade_sec", 1.0)), secs / 2 - 0.02)
            if d >= 0.05:
                vf.append(f"fade=t=in:st=0:d={d:.3f}")
                vf.append(f"fade=t=out:st={secs - d:.3f}:d={d:.3f}")
        if marq:  # vẽ chữ SAU fade/zoom để chữ không bị mờ hay phóng to theo ảnh
            vf.append(self.marquee_filter(marq, w, h, offset))
        vf.append("format=yuv420p")
        self.run(inp + ["-vf", ",".join(vf), "-frames:v", str(frames)]
                 + self.enc_args(fps, preset, crf, threads, still=not zoom) + [out])

    def grab(self, src, t, out, dur):
        """Lấy 1 ảnh tại thời điểm t. Thử lần lượt nhiều cách để chịu được file tải theo đoạn / file hơi lỗi
        (nguyên nhân lỗi 'Invalid data found' ở bản xem trước). Trả về đường dẫn ảnh thật sự tạo ra."""
        t = max(0.0, min(t, max(0.0, dur - 0.1)))
        base, _ = os.path.splitext(out)
        tolerant = ["-fflags", "+genpts+discardcorrupt", "-err_detect", "ignore_err"]
        tries = [
            # (tham số trước -i, tham số sau -i, đuôi ảnh)
            ([ "-ss", f"{t:.3f}"], [], ".jpg"),                                     # nhanh nhất
            (tolerant + ["-ss", f"{t:.3f}"], [], ".jpg"),                            # bỏ qua gói tin hỏng
            (tolerant, ["-ss", f"{t:.3f}"], ".jpg"),                                 # tua chính xác (chậm hơn)
            (tolerant + ["-ss", f"{max(0.0, t - 1.5):.3f}"], [], ".png"),            # lùi 1.5s, xuất PNG
            (tolerant, [], ".png"),                                                  # lấy khung đầu tiên
        ]
        last = None
        for pre, post, ext in tries:
            path = base + ext
            if os.path.exists(path):
                os.remove(path)
            q = ["-q:v", "2", "-pix_fmt", "yuvj420p"] if ext == ".jpg" else []
            try:
                self.run(pre + ["-i", src] + post + ["-an", "-sn", "-frames:v", "1"] + q + [path])
            except Cancel:
                raise
            except RuntimeError as e:
                last = e
                continue
            if os.path.exists(path) and os.path.getsize(path) > 0:
                return path
        raise RuntimeError("Không lấy được ảnh từ video" + (f" ({last})" if last else "."))

    def normalize_clip(self, src, out, seconds, height=360):
        """Chuẩn hóa đoạn mẫu tải theo keyframe (hay có timestamp/khung lỗi) thành mp4 H.264 sạch, rồi mới render."""
        h = f"min({height}\\,ih)"
        self.run(["-fflags", "+genpts+discardcorrupt", "-err_detect", "ignore_err", "-i", src,
                  "-t", f"{seconds:.2f}", "-map", "0:v:0", "-map", "0:a:0?",
                  "-vf", f"scale=-2:{h},fps=30,format=yuv420p",
                  "-c:v", "libx264", "-preset", "ultrafast", "-crf", "24", "-c:a", "aac", "-b:a", "128k",
                  "-movflags", "+faststart", out])
        if not os.path.exists(out) or os.path.getsize(out) < 1000:
            raise RuntimeError("Đoạn mẫu rỗng.")
        return out

    AFMT = "aresample=48000,aformat=sample_fmts=fltp:channel_layouts=stereo"

    def audio_len(self, path):
        try:
            return float(self.probe_json(path).get("format", {}).get("duration") or 0)
        except (ValueError, OSError):
            return 0.0

    def make_music(self, tracks, vol, fade, length, out):
        """Nối các bài (đúng thứ tự đã cho) thành 1 file dài `length` giây, có chỉnh âm lượng + fade."""
        n = len(tracks)
        args = []
        for t in tracks:
            args += ["-i", t]
        fl = "".join(f"[{i}:a:0]{self.AFMT}[m{i}];" for i in range(n))
        fl += "".join(f"[m{i}]" for i in range(n)) + f"concat=n={n}:v=0:a=1[pl];"
        post = [f"volume={vol:.3f}"]
        if vol > 1.0:
            post.append("alimiter=limit=0.97")
        fd = min(float(fade), length / 2.0)
        if fd >= 0.05:
            post += [f"afade=t=in:st=0:d={fd:.3f}", f"afade=t=out:st={length - fd:.3f}:d={fd:.3f}"]
        post.append(f"apad=whole_dur={length:.3f}")
        fl += "[pl]" + ",".join(post) + "[out]"
        self.run(args + ["-filter_complex", fl, "-map", "[out]", "-t", f"{length:.3f}",
                         "-c:a", "aac", "-b:a", "192k", "-ar", "48000", "-ac", "2", out])

    def build_audio(self, src, has_audio, start, length, out, mfile=None, t_ins=0.0):
        """Âm thanh gốc từ mốc bắt đầu đến hết (dài `length` giây). Nếu có `mfile` (nhạc): tại giây `t_ins`
        tiếng gốc dừng, phát hết nhạc, rồi tiếng gốc chạy tiếp (khớp với hình đứng yên + video chạy tiếp)."""
        if has_audio:
            args = ["-ss", f"{start:.3f}", "-i", src]
            mp = ["-map", "0:a:0"]
        else:
            args = ["-f", "lavfi", "-t", f"{length:.3f}", "-i", "anullsrc=r=48000:cl=stereo"]
            mp = []
        enc = ["-c:a", "aac", "-b:a", "192k", "-ar", "48000", "-ac", "2"]
        if not mfile:
            self.run(args + mp + ["-vn"] + enc + [out])
            return

        has_a = t_ins >= 0.05                 # còn đoạn gốc TRƯỚC nhạc
        has_b = t_ins <= length - 0.05        # còn đoạn gốc SAU nhạc
        fl = [f"[1:a]{self.AFMT},asetpts=PTS-STARTPTS[m]"]
        parts = []
        if has_a or has_b:
            fl.append(f"[0:a]{self.AFMT},asetpts=PTS-STARTPTS[o]")
            if has_a and has_b:
                fl.append("[o]asplit=2[o1][o2]")
                o1, o2 = "[o1]", "[o2]"
            else:
                o1 = o2 = "[o]"
            if has_a:
                fo = f",afade=t=out:st={t_ins - 0.4:.3f}:d=0.4" if t_ins >= 0.4 else ""
                fl.append(f"{o1}atrim=0:{t_ins:.3f},asetpts=PTS-STARTPTS{fo}[a]")
                parts.append("[a]")
            parts.append("[m]")
            if has_b:
                fl.append(f"{o2}atrim=start={t_ins:.3f},asetpts=PTS-STARTPTS,afade=t=in:st=0:d=0.4[b]")
                parts.append("[b]")
            fl.append("".join(parts) + f"concat=n={len(parts)}:v=0:a=1[out]")
        else:
            fl.append("[m]anull[out]")
        self.run(args + ["-i", mfile, "-filter_complex", ";".join(fl), "-map", "[out]", "-vn"] + enc + [out])

    # --- toàn bộ quy trình render 1 video
    def render(self, src, out_path, o):
        self.venc = detect_hw_encoder(self.ffmpeg) if o.get("hw") else None
        if self.venc:
            self.log(f"⚡ Tăng tốc bằng card đồ họa ({self.venc}).")
        try:
            return self._render(src, out_path, o)
        except Cancel:
            raise
        except Exception as e:  # noqa
            if not self.venc or not re.search(r"nvenc|qsv|amf|encoder|Cannot load|OpenEncodeSession", str(e), re.I):
                raise
            self.log("! Card đồ họa mã hóa lỗi → tự chuyển sang CPU và render lại...")
            _HW["enc"] = None
            self.venc, self.aborted = None, False
            return self._render(src, out_path, o)

    def _render(self, src, out_path, o):
        """o: dict tùy chọn. progress(p in 0..1, text)."""
        info = self.info(src)
        dur, fps = info["dur"], info["fps"]
        ffl = float(fps)
        ef = lambda t: int(round(t * ffl))  # noqa: E731  (số khung hình tại thời điểm t)

        start = min(max(0.0, o["start_min"] * 60.0), dur)
        if dur - start < 1.0:
            raise RuntimeError(f"Phút bắt đầu ({o['start_min']:g}) vượt quá độ dài video ({dur / 60:.1f} phút).")
        no_stills = bool(o.get("no_stills"))
        if no_stills:   # không dùng ảnh tĩnh: toàn bộ video (từ mốc bắt đầu) chạy bình thường
            head_sec = dur - start
        else:
            head_sec = max(0.0, min(o["head_min"] * 60.0, dur - start))
        interval = max(0.2, float(o.get("interval_sec", 10.0)))   # cứ mỗi `interval` giây lấy 1 ảnh
        fx, marq, music = o["fx"], o.get("marquee"), o.get("music")
        ovl, logo = o.get("overlay"), o.get("logo")
        post = bool((ovl and ovl.get("effects")) or logo)   # cần 1 lượt xử lý cuối để chồng hiệu ứng/logo
        if logo and not os.path.isfile(logo.get("path", "")):
            raise RuntimeError("Không tìm thấy file logo. Hãy chọn lại ở tab 'Logo' (hoặc bỏ tick chèn logo).")
        preset, crf = o["preset"], o["crf"]
        # còn 1 lượt mã hóa cuối (hiệu ứng/logo) -> đoạn trung gian mã hóa siêu nhanh, chất lượng cao; lượt cuối mới nén kỹ
        seg_preset, seg_crf = ("ultrafast", min(crf, 17)) if (post and not self.venc) else (preset, crf)
        workers = max(1, int(o.get("seg_workers", 1)))
        th_head, th_still = int(o.get("threads_head", 0)), int(o.get("threads_still", 1))

        # kế hoạch khung hình: (thời điểm lấy ảnh, số khung, vị trí khung bắt đầu trong video chưa chèn nhạc)
        head_frames = ef(head_sec)
        pos = head_frames
        segs = []
        for a, b in plan_parts(start + head_sec, dur, interval):
            n = ef(b - start) - ef(a - start)
            if n > 0:
                segs.append((random.uniform(a, max(a, b - 0.05)), n, pos))
                pos += n
        base_total = pos
        if base_total <= 0:
            raise RuntimeError("Video quá ngắn để render.")

        # nhạc chèn giữa: video chạy đến X% thì dừng ở 1 hình, phát ĐỦ các bài, rồi chạy tiếp
        mus = None
        if music:
            tl = list(music["tracks"])
            if music.get("shuffle"):
                random.shuffle(tl)
            mdur = sum(self.audio_len(p) for p in tl)
            if music.get("max_sec"):
                mdur = min(mdur, float(music["max_sec"]))
            if mdur < 1.0:
                raise RuntimeError("Không đọc được độ dài các bài nhạc (file hỏng hoặc không phải âm thanh?).")
            ins = int(round(max(0.0, min(100.0, float(music.get("pct", 70)))) / 100.0 * base_total))
            if not 0 < ins < head_frames:    # nằm trong đoạn giữ nguyên thì cắt đôi; ngoài ra dính vào ranh giới ảnh gần nhất
                cands = sorted({0, head_frames, base_total} | {p0 for _, _, p0 in segs})
                ins = min(cands, key=lambda c: abs(c - ins))
            mus = dict(tracks=tl, ins=ins, n=ef(mdur), dur=mdur)
        total_frames = base_total + (mus["n"] if mus else 0)

        # thứ tự các đoạn trong video cuối: ("head", mốc nguồn, số khung) / ("still", thời điểm lấy ảnh, số khung)
        base = []
        if head_frames > 0:
            if mus and 0 < mus["ins"] < head_frames:
                k0 = mus["ins"]
                base.append((0, ("head", start, k0)))
                base.append((k0, ("head", start + k0 / ffl, head_frames - k0)))
            else:
                base.append((0, ("head", start, head_frames)))
        base += [(p0, ("still", t, n)) for t, n, p0 in segs]
        seq, placed = [], False
        for p0, it in base:
            if mus and not placed and p0 >= mus["ins"]:
                seq.append(("still", min(start + mus["ins"] / ffl, dur - 0.1), mus["n"]))   # hình đứng yên lúc phát nhạc
                placed = True
            seq.append(it)
        if mus and not placed:
            seq.append(("still", min(start + mus["ins"] / ffl, dur - 0.1), mus["n"]))
        jobs, p = [], 0
        chunk = max(int(ffl * 60), 1)                  # đoạn video chạy thường dài -> chia ~60s để các luồng cùng làm
        for it in seq:
            if it[0] == "head" and workers > 1 and it[2] > chunk * 1.5:
                off = 0
                while off < it[2]:
                    n_ = min(chunk, it[2] - off)
                    if it[2] - off - n_ < chunk * 0.3:     # tránh đoạn đuôi quá ngắn
                        n_ = it[2] - off
                    jobs.append(("head", it[1] + off / ffl, n_, p + off))
                    off += n_
            else:
                jobs.append((it[0], it[1], it[2], p))  # (loại, t, số khung, vị trí khung trong video cuối)
            p += it[2]

        if no_stills:
            self.log(f"Kế hoạch: bắt đầu từ phút {start / 60:.2f} • video chạy bình thường "
                     f"{head_sec / 60:.2f} phút (không dùng ảnh tĩnh ngẫu nhiên)")
        else:
            self.log(f"Kế hoạch: bắt đầu từ phút {start / 60:.2f} • giữ nguyên {head_sec / 60:.2f} phút • "
                     f"cứ {interval:g}s lấy 1 ảnh → {len(segs)} ảnh tĩnh • {workers} luồng ảnh")
        if len(segs) > 500:
            self.log(f"! Có tới {len(segs)} ảnh nên sẽ render khá lâu. Muốn nhanh hơn: tăng số giây mỗi ảnh.")
        if mus:
            self.log(f"Nhạc: {len(mus['tracks'])} bài, tổng {mus['dur'] / 60:.1f} phút • chèn tại "
                     f"{mus['ins'] / ffl / 60:.2f} phút của video (≈{mus['ins'] * 100 / base_total:.0f}%), "
                     f"hình đứng yên suốt đoạn nhạc")

        tmp = tempfile.mkdtemp(prefix="_render_", dir=o["tmp_parent"])
        self.cwd = tmp
        self.aborted = False
        try:
            if marq:
                font = marq.get("font") or ""
                if not os.path.isfile(font):
                    raise RuntimeError("Không tìm thấy font cho chữ chạy. Hãy chọn 1 file font .ttf (có tiếng Việt).")
                shutil.copyfile(font, os.path.join(tmp, "marquee_font.ttf"))
                with open(os.path.join(tmp, "marquee.txt"), "w", encoding="utf-8") as f:
                    f.write(re.sub(r"\s+", " ", marq["text"]).strip())

            font_ok = False
            if ovl and "subscribe" in ovl.get("effects", []):
                fpath = o.get("font") or (marq or {}).get("font") or ""
                if os.path.isfile(fpath):
                    shutil.copyfile(fpath, os.path.join(tmp, "marquee_font.ttf"))
                    with open(os.path.join(tmp, "sub.txt"), "w", encoding="utf-8") as f:
                        f.write(re.sub(r"\s+", " ", ovl.get("sub_text") or "ĐĂNG KÝ KÊNH").strip())
                    font_ok = True
                else:
                    self.log("! Nút đăng ký cần font .ttf (tab 'Hiệu ứng & chữ' → Font) nên bị bỏ qua.")

            seg_w = 0.6 if post else 0.97
            lock = threading.Lock()
            done = [0]
            jobs_done = [0]
            n_jobs = len(jobs)

            def add(nframes, finished=False):
                with lock:
                    done[0] += nframes
                    if finished:
                        jobs_done[0] += 1
                    frac = min(1.0, done[0] / total_frames)
                    jd = jobs_done[0]
                self.progress(seg_w * frac, f"Đang render {jd}/{n_jobs} đoạn...")

            def head_job(k, t, n, p0):
                last = [0]

                def on_frame(fr):
                    fr = min(fr, n)
                    add(fr - last[0])
                    last[0] = fr

                hp = os.path.join(tmp, f"seg_{k:04d}.mp4")
                self.make_head(src, hp, t, n, info, marq, seg_preset, seg_crf, th_head, on_frame, p0 / ffl,
                               fx if no_stills else None)
                add(n - last[0], finished=True)
                return hp

            def still_job(k, t, n, p0):
                img = self.grab(src, t, os.path.join(tmp, f"img_{k:04d}.jpg"), dur)
                sp = os.path.join(tmp, f"seg_{k:04d}.mp4")
                self.make_still(img, sp, n, info, fx, marq, p0 / ffl, seg_preset, seg_crf, th_still)
                try:
                    os.remove(img)
                except OSError:
                    pass
                add(n, finished=True)
                return sp

            def audio_job():
                ap = os.path.join(tmp, "audio.m4a")
                mf = None
                if mus:
                    mf = os.path.join(tmp, "music.m4a")
                    self.make_music(mus["tracks"], float(music.get("vol", 1.0)), float(music.get("fade", 2.0)),
                                    mus["dur"], mf)
                self.build_audio(src, info["has_audio"], start, base_total / ffl, ap, mf,
                                 (mus["ins"] / ffl) if mus else 0.0)
                return ap

            with ThreadPoolExecutor(max_workers=workers) as ex:
                audio_f = ex.submit(audio_job)
                job_fs = [ex.submit(head_job if kind == "head" else still_job, k, t, n, p0)
                          for k, (kind, t, n, p0) in enumerate(jobs)]
                all_f = [audio_f] + job_fs
                finished, pending = wait(all_f, return_when=FIRST_EXCEPTION)
                err = next((f.exception() for f in finished if f.exception() is not None), None)
                if err is not None:
                    self.aborted = True
                    for f in pending:
                        f.cancel()
                    self.kill()
                    raise err
                wait(pending)  # (rỗng nếu mọi thứ đã xong)

            files = [f.result() for f in job_fs]
            ap = audio_f.result()

            # ghép hình + tiếng
            lst = os.path.join(tmp, "list.txt")
            with open(lst, "w", encoding="utf-8") as f:
                for p in files:
                    f.write("file '" + p.replace("\\", "/").replace("'", "'\\''") + "'\n")
            os.makedirs(os.path.dirname(out_path), exist_ok=True)
            if post:
                self.progress(seg_w, "Đang chồng hiệu ứng động / logo lên video...")
                graph = build_overlay_graph(ovl, logo, info["w"], info["h"], info["fps"], bool(logo), font_ok)
                with open(os.path.join(tmp, "fx_graph.txt"), "w", encoding="utf-8") as f:
                    f.write(graph)
                inputs = ["-f", "concat", "-safe", "0", "-i", lst, "-i", ap]
                if logo:
                    inputs += ["-loop", "1", "-framerate", str(info["fps"]), "-i", logo["path"]]
                last = [0]

                def on_post(fr):
                    last[0] = fr
                    self.progress(seg_w + (0.99 - seg_w) * min(1.0, fr / max(1, total_frames)),
                                  "Đang chồng hiệu ứng động / logo lên video...")

                self.run(inputs + ["-filter_complex_script", "fx_graph.txt", "-map", "[vout]", "-map", "1:a:0",
                                   *self.vcodec(preset, crf, max(2, th_head)), "-r", str(info["fps"]),
                                   "-c:a", "copy", "-shortest", "-movflags", "+faststart", out_path],
                         on_frame=on_post)
            else:
                self.progress(0.98, "Đang ghép thành video cuối...")
                self.run(["-f", "concat", "-safe", "0", "-i", lst, "-i", ap, "-map", "0:v:0", "-map", "1:a:0",
                          "-c:v", "copy", "-c:a", "copy", "-shortest", "-movflags", "+faststart", out_path])
            self.progress(1.0, "Xong")
            return out_path
        finally:
            self.cwd = None
            shutil.rmtree(tmp, ignore_errors=True)


# ---------------------------------------------------------------- YouTube (tải + quét kênh)
BOT_RE = re.compile(r"Sign in to confirm|not a bot", re.I)
AUTO_BROWSERS = ["firefox", "edge", "chrome", "brave", "opera"]
_AUTO = {"pick": None}   # trình duyệt đã lấy cookies thành công (nhớ cho các video sau)


def clean(s):
    """Bỏ mã màu ANSI của yt-dlp (hiện thành ô vuông ▯ trong Tkinter)."""
    return re.sub(r"\x1b\[[0-9;]*m", "", str(s))


def friendly(e):
    s = clean(e).strip()
    if BOT_RE.search(s):
        return ("YouTube chặn vì nghi là bot. CÁCH CHẮC NHẤT: mở cửa sổ ẩn danh, đăng nhập YouTube (nên dùng tài khoản phụ), "
                "mở youtube.com/robots.txt, xuất cookies.txt bằng extension 'Get cookies.txt LOCALLY', đóng cửa sổ ẩn danh, "
                "rồi bấm 'hoặc cookies.txt...' (hoặc đặt file tên cookies.txt cạnh tool). Cài Deno "
                "(winget install DenoLand.Deno), cập nhật yt-dlp[default], giảm số video song song, hoặc đổi mạng/IP.")
    return s


class QLogger:
    seen_js = False

    def __init__(self, emit, show_errors=True):
        self.emit, self.show_errors = emit, show_errors

    def debug(self, msg):
        pass

    def info(self, msg):
        pass

    def warning(self, msg):
        if "JavaScript runtime" in str(msg) and not QLogger.seen_js:
            QLogger.seen_js = True
            self.emit("! yt-dlp báo chưa có JavaScript runtime (Deno hoặc Node.js): YouTube có thể "
                      "thiếu một số định dạng. Cài Deno (PowerShell): irm https://deno.land/install.ps1 | iex")

    def error(self, msg):
        if self.show_errors:
            self.emit("✗ " + clean(msg))


def fetch_title(url):
    """Lấy tên video bằng oEmbed của YouTube (nhẹ, không bị chặn bot)."""
    try:
        api = "https://www.youtube.com/oembed?format=json&url=" + urllib.parse.quote(url, safe="")
        req = urllib.request.Request(api, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req, timeout=10) as r:
            return json.loads(r.read().decode("utf-8")).get("title")
    except Exception:  # noqa
        return None


def apply_cookies(opts, cookies, workdir=None):
    """cookies = dict(browser='firefox'|None, file='đường dẫn cookies.txt'|None)."""
    if not cookies:
        return
    f = cookies.get("file")
    if f and os.path.isfile(f):
        if workdir:  # mỗi video 1 bản sao, tránh nhiều luồng cùng ghi 1 file
            dst = os.path.join(workdir, "cookies.txt")
            shutil.copyfile(f, dst)
            f = dst
        opts["cookiefile"] = f
    elif cookies.get("browser"):
        opts["cookiesfrombrowser"] = (cookies["browser"],)


def apply_common(opts, proxy="", client=None):
    if proxy:
        opts["proxy"] = proxy
    if client:
        opts["extractor_args"] = {"youtube": {"player_client": [client]}}
    js = find_js_runtime()
    if js:
        opts["js_runtimes"] = {js[0]: {"path": js[1]}}
    opts["remote_components"] = ["ejs:github"]   # tự tải bộ giải thử thách nếu thiếu gói yt-dlp-ejs


def is_video_url(u):
    return bool(re.search(r"[?&]v=[\w-]{6,}|youtu\.be/|/shorts/|/live/", u))


def video_key(u):
    m = re.search(r"(?:[?&]v=|youtu\.be/|/shorts/|/live/)([\w-]{6,})", u)
    return m.group(1) if m else u


def download_source(url, dest_dir, quality_h, hook, logger, section=None, cookies=None, proxy="", client=None):
    """Tải video YouTube về dest_dir/source* -> (đường dẫn, tiêu đề).
    section=(giây_bắt_đầu, giây_kết_thúc): chỉ tải đoạn đó (dùng cho xem trước)."""
    c = f"[height<={quality_h}]" if quality_h else ""
    opts = {"format": f"bv*{c}+ba/b{c}", "merge_output_format": "mkv", "noplaylist": True,
            "outtmpl": os.path.join(dest_dir, "source.%(ext)s"), "logger": logger,
            "progress_hooks": [hook], "retries": 10, "fragment_retries": 10, "socket_timeout": 30,
            "concurrent_fragment_downloads": 8, "http_chunk_size": 10485760}
    if section:
        # xem trước: cắt theo keyframe gần nhất (KHÔNG mã hóa lại đoạn cắt -> nhanh hơn nhiều, không bị "đứng")
        opts["download_ranges"] = yt_dlp.utils.download_range_func(None, [tuple(section)])
        opts["format"] = f"b{c}/bv*{c}+ba/b"
    apply_cookies(opts, cookies, dest_dir)
    apply_common(opts, proxy, client)
    if FFMPEG:
        opts["ffmpeg_location"] = os.path.dirname(FFMPEG)
    with yt_dlp.YoutubeDL(opts) as y:
        info = y.extract_info(url, download=True)
    if not info:
        raise RuntimeError("Không tải được video (kiểm tra lại link).")
    files = [os.path.join(dest_dir, f) for f in os.listdir(dest_dir)
             if f.startswith("source") and not f.endswith((".part", ".ytdl"))]
    if not files:
        raise RuntimeError("Tải xong nhưng không thấy file video.")
    files.sort(key=os.path.getsize, reverse=True)
    return files[0], info.get("title") or "video"


CLIENT_CHAIN = [None, "web_safari", "mweb", "tv"]   # None = client mặc định của yt-dlp


def _blocked(msg):
    return bool(BOT_RE.search(msg) or "403" in msg or "cookie" in msg.lower())


def _desc(att):
    c, cl = att
    ck = "không cookies" if not c else ("cookies.txt" if c.get("file") else f"cookies {c.get('browser')}")
    return f"{ck} + client {cl or 'mặc định'}"


def download_auto(url, dest_dir, quality_h, hook, emit, section=None, net=None):
    """Tải video; bị YouTube chặn thì tự thử lần lượt: đổi client -> cookies các trình duyệt (chế độ Tự động).
    net = dict(cookies=..., proxy=str, fallback=bool)."""
    net = net or {}
    cookies, proxy = net.get("cookies"), net.get("proxy") or ""
    clients = CLIENT_CHAIN if net.get("fallback", True) else [None]
    auto = bool(cookies and cookies.get("auto"))
    if auto:
        chain = [(None, cl) for cl in clients] + [(dict(browser=b), None) for b in AUTO_BROWSERS]
    else:
        chain = [(cookies, cl) for cl in clients]
    pick = _AUTO["pick"]
    if pick in chain:  # cách đã thành công ở video trước -> thử đầu tiên
        chain = [pick] + [a for a in chain if a != pick]
    first = None
    for k, att in enumerate(chain):
        try:
            res = download_source(url, dest_dir, quality_h, hook, QLogger(emit, show_errors=False), section,
                                  att[0], proxy, att[1])
            if k > 0 or pick == att:
                if _AUTO["pick"] != att:
                    emit(f"✔ Dùng được: {_desc(att)} (sẽ dùng lại cho các video sau).")
            _AUTO["pick"] = att
            return res
        except Cancelled:
            raise
        except Exception as e:  # noqa
            msg = clean(e)
            if first is None:
                first = msg
            if _AUTO["pick"] == att:
                _AUTO["pick"] = None
            if not _blocked(msg) or k + 1 >= len(chain):
                break
            emit(f"! Bị chặn → thử {_desc(chain[k + 1])}...")
            for f in os.listdir(dest_dir):
                if f.startswith("source"):
                    try:
                        os.remove(os.path.join(dest_dir, f))
                    except OSError:
                        pass
    if first and _blocked(first) and len(chain) > 1:
        raise RuntimeError(friendly(first) + f" (Đã thử {k + 1}/{len(chain)} cách: đổi client, cookies...)")
    raise RuntimeError(friendly(first or "Không tải được video."))


def scan_channel(url, limit, logger, net=None):
    """Liệt kê video của kênh / playlist (không tải) -> (tên kênh, [dict(id,url,title,dur)])."""
    u = url.strip()
    if not re.search(r"[?&]list=|/playlist|/watch|youtu\.be/", u):
        u = u.rstrip("/")
        if not re.search(r"/(videos|shorts|streams|live|playlists|featured)$", u):
            u += "/videos"
    net = net or {}
    cookies = net.get("cookies")
    tries = [None] + [dict(browser=b) for b in AUTO_BROWSERS] if (cookies and cookies.get("auto")) else [cookies]
    info, last = None, None
    for c in tries:
        opts = {"extract_flat": "in_playlist", "skip_download": True, "playlistend": limit,
                "logger": logger, "quiet": True, "socket_timeout": 30}
        apply_cookies(opts, c)
        apply_common(opts, net.get("proxy") or "")
        try:
            with yt_dlp.YoutubeDL(opts) as y:
                info = y.extract_info(u, download=False)
            break
        except Exception as e:  # noqa
            last = e
            if not _blocked(clean(e)):
                raise
    if info is None and last is not None:
        raise last
    if not info:
        raise RuntimeError("Không đọc được kênh/playlist (kiểm tra lại link).")
    items, seen = [], set()

    def walk(e):
        if not e or len(items) >= limit:
            return
        if e.get("entries"):
            for x in e["entries"]:
                walk(x)
            return
        vid = e.get("id")
        if not vid or vid in seen or e.get("live_status") == "is_upcoming":
            return
        link = e.get("url") or ""
        if not link.startswith("http"):
            link = f"https://www.youtube.com/watch?v={vid}"
        seen.add(vid)
        items.append(dict(id=vid, url=link, title=e.get("title") or vid,
                          dur=e.get("duration"), views=e.get("view_count"), date=entry_date(e),
                          order=len(items), checked=False))

    walk(info)
    return info.get("title") or info.get("uploader") or "Kênh", items


def fetch_meta(url, net=None):
    """Lấy view / thời lượng / ngày đăng của 1 video (không tải). Lỗi -> {} (không làm phiền người dùng)."""
    net = net or {}
    cookies = net.get("cookies")
    if cookies and cookies.get("auto"):
        cookies = None
    opts = {"skip_download": True, "noplaylist": True, "quiet": True, "no_warnings": True,
            "socket_timeout": 30, "logger": QLogger(lambda s: None, show_errors=False)}
    apply_cookies(opts, cookies)
    apply_common(opts, net.get("proxy") or "")
    try:
        with yt_dlp.YoutubeDL(opts) as y:
            info = y.extract_info(url, download=False)
    except Exception:  # noqa
        return {}
    if not info:
        return {}
    return dict(title=info.get("title"), views=info.get("view_count"), dur=info.get("duration"),
                date=entry_date(info))


# ---------------------------------------------------------------- chẩn đoán / cập nhật
def ytdlp_version():
    try:
        import importlib.metadata as md
        return md.version("yt-dlp")
    except Exception:  # noqa
        return getattr(getattr(yt_dlp, "version", None), "__version__", "?")


def pip_run(args):
    r = subprocess.run([sys.executable, "-m", "pip"] + args, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", creationflags=NO_WIN)
    return r.returncode, (r.stdout + "\n" + r.stderr).strip()


def env_report():
    """Danh sách dòng chẩn đoán: yt-dlp, JS runtime, plugin + server PO Token."""
    L = [f"yt-dlp: {ytdlp_version()}"]
    try:
        import yt_dlp_ejs  # noqa: F401
        L.append("✔ Gói giải thử thách JS: yt-dlp-ejs")
    except ImportError:
        L.append("✗ Thiếu yt-dlp-ejs → bấm 'Cập nhật yt-dlp' (cài yt-dlp[default])")
    L.append("✔ cookies.txt cạnh tool: " + os.path.basename(local_cookie_file()) if local_cookie_file()
             else "• Chưa có cookies.txt cạnh tool (nên dùng nếu bị chặn bot)")
    js = find_js_runtime()
    if js and js[0] == "deno":
        L.append("✔ JS runtime: Deno")
    elif js:
        L.append("✔ JS runtime: Node.js (Deno tốt hơn)")
    else:
        L.append("✗ Chưa có JS runtime → cài Deno: winget install DenoLand.Deno (rồi mở lại tool)")
    try:
        import importlib.metadata as md
        L.append(f"✔ Plugin PO Token: bgutil-ytdlp-pot-provider {md.version('bgutil-ytdlp-pot-provider')}")
    except Exception:  # noqa
        L.append("• Plugin PO Token: chưa cài (bấm 'Cài plugin PO Token')")
    try:
        socket.create_connection(("127.0.0.1", 4416), timeout=1.5).close()
        L.append("✔ Server PO Token (127.0.0.1:4416): đang chạy")
    except OSError:
        L.append("• Server PO Token (127.0.0.1:4416): chưa chạy (xem hướng dẫn: "
                 "github.com/Brainicism/bgutil-ytdlp-pot-provider)")
    return L


def safe_name(s):
    return yt_dlp.utils.sanitize_filename(s)[:110].strip(" .") or "video"


# ---------------------------------------------------------------- hộp thoại quét kênh
class ChannelDialog(tk.Toplevel):
    def __init__(self, parent, initial_url, on_add, get_net=None):
        super().__init__(parent)
        self.title("Quét kênh / playlist YouTube")
        self.configure(bg=C_BG)
        self.geometry("880x620")
        self.minsize(700, 480)
        self.transient(parent)
        self.on_add = on_add
        self.get_net = get_net or (lambda: None)
        self.items = []
        self.mq = queue.Queue()
        self.closed = False
        self.protocol("WM_DELETE_WINDOW", self._close)

        top = ttk.Frame(self, padding=(12, 12, 12, 4))
        top.pack(fill="x")
        top.columnconfigure(1, weight=1)
        ttk.Label(top, text="Link kênh / playlist:").grid(row=0, column=0, sticky="w")
        self.var_url = tk.StringVar(value=initial_url)
        ent = ttk.Entry(top, textvariable=self.var_url)
        ent.grid(row=0, column=1, sticky="we", padx=8, ipady=2)
        ent.bind("<Return>", lambda e: self.scan())
        ttk.Label(top, text="Lấy tối đa").grid(row=0, column=2)
        self.sp_limit = ttk.Spinbox(top, from_=1, to=500, width=5, justify="center")
        self.sp_limit.set("30")
        self.sp_limit.grid(row=0, column=3, padx=6)
        self.btn_scan = ttk.Button(top, text="🔍 Quét", command=self.scan)
        self.btn_scan.grid(row=0, column=4)
        ttk.Label(top, text="Ví dụ: https://www.youtube.com/@tenkenh   (video mới nhất hiện trước)",
                  style="Hint.TLabel").grid(row=1, column=1, sticky="w", padx=8)

        mid = ttk.Frame(self, padding=(12, 4))
        mid.pack(fill="x")
        ttk.Label(mid, text="Lọc theo tên:").pack(side="left")
        self.var_filter = tk.StringVar()
        self.var_filter.trace_add("write", lambda *a: self._refresh())
        ttk.Entry(mid, textvariable=self.var_filter, width=30).pack(side="left", padx=8, ipady=2)
        self.lbl_count = ttk.Label(mid, text="", style="Hint.TLabel")
        self.lbl_count.pack(side="right")

        box = ttk.Frame(self, padding=(12, 4))
        box.pack(fill="both", expand=True)
        self.sort_col, self.sort_rev = "order", False      # mặc định: đúng thứ tự quét (mới nhất trước)
        self.heads = {"title": "Tên video", "date": "Ngày đăng", "views": "View", "dur": "Thời gian"}
        self.tree = ttk.Treeview(box, columns=("chk", "title", "date", "views", "dur"), show="headings",
                                 selectmode="extended")
        self.tree.heading("chk", text="Chọn")
        for c, t in self.heads.items():
            self.tree.heading(c, text=t, command=lambda c=c: self._sort(c))
        self.tree.column("chk", width=60, anchor="center", stretch=False)
        self.tree.column("title", width=460)
        self.tree.column("date", width=95, anchor="center", stretch=False)
        self.tree.column("views", width=80, anchor="center", stretch=False)
        self.tree.column("dur", width=85, anchor="center", stretch=False)
        sb = ttk.Scrollbar(box, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        self.tree.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.tree.bind("<Button-1>", self._click)
        self.tree.bind("<space>", self._space)

        self.lbl_status = ttk.Label(self, text="Nhập link kênh rồi bấm Quét. Bấm vào ô ☐ để chọn video "
                                               "(hoặc bôi đen nhiều dòng rồi nhấn Space).", style="Hint.TLabel")
        self.lbl_status.pack(fill="x", padx=14)

        bot = ttk.Frame(self, padding=12)
        bot.pack(fill="x")
        ttk.Button(bot, text="Chọn tất cả", command=lambda: self._set_all(True)).pack(side="left")
        ttk.Button(bot, text="Bỏ chọn", command=lambda: self._set_all(False)).pack(side="left", padx=6)
        ttk.Button(bot, text="Mở trên YouTube", command=self._open_web).pack(side="left", padx=6)
        ttk.Button(bot, text="Đóng", command=self._close).pack(side="right")
        ttk.Button(bot, text="➕ Thêm video đã chọn vào danh sách render", style="Accent.TButton",
                   command=self._add).pack(side="right", padx=8)
        self.after(150, self._poll)

    # --- quét
    def scan(self):
        url = self.var_url.get().strip()
        if not url.startswith("http"):
            return messagebox.showinfo("Thiếu link", "Nhập link kênh/playlist (bắt đầu bằng http).", parent=self)
        try:
            limit = max(1, min(500, int(float(self.sp_limit.get()))))
        except ValueError:
            limit = 30
        self.btn_scan.config(state="disabled")
        self.lbl_status.config(text="Đang quét, đợi một chút...")
        errs = []
        net = self.get_net()

        def work():
            try:
                title, items = scan_channel(url, limit, QLogger(errs.append), net)
                self.mq.put(("ok", (title, items)))
            except Exception as e:  # noqa
                self.mq.put(("fail", friendly(e)))

        threading.Thread(target=work, daemon=True).start()

    def _poll(self):
        if self.closed:
            return
        try:
            while True:
                kind, data = self.mq.get_nowait()
                self.btn_scan.config(state="normal")
                if kind == "ok":
                    self.items = data[1]
                    self.lbl_status.config(text=f"{data[0]}: tìm thấy {len(self.items)} video.")
                    self._refresh()
                else:
                    self.lbl_status.config(text=f"Lỗi: {data}")
        except queue.Empty:
            pass
        self.after(150, self._poll)

    # --- danh sách
    def _visible(self):
        q = self.var_filter.get().strip().lower()
        pairs = [(i, it) for i, it in enumerate(self.items) if not q or q in it["title"].lower()]
        return order_by(pairs, self.sort_col, self.sort_rev)

    def _sort(self, col):
        if self.sort_col == col:
            self.sort_rev = not self.sort_rev
        else:
            self.sort_col, self.sort_rev = col, SORT_DEFAULT_DESC.get(col, False)
        mark_heads(self.tree, self.heads, self.sort_col, self.sort_rev)
        self._refresh()

    def _refresh(self):
        self.tree.delete(*self.tree.get_children())
        for i in self._visible():
            it = self.items[i]
            self.tree.insert("", "end", iid=str(i),
                             values=("☑" if it["checked"] else "☐", it["title"], fmt_date(it.get("date")),
                                     fmt_views(it.get("views")), fmt_dur(it["dur"])))
        self._count()

    def _count(self):
        n = sum(1 for it in self.items if it["checked"])
        self.lbl_count.config(text=f"Đã chọn {n} / {len(self.items)} video")

    def _toggle(self, i):
        it = self.items[i]
        it["checked"] = not it["checked"]
        if self.tree.exists(str(i)):
            self.tree.set(str(i), "chk", "☑" if it["checked"] else "☐")

    def _click(self, ev):
        if self.tree.identify_region(ev.x, ev.y) != "cell" or self.tree.identify_column(ev.x) != "#1":
            return
        iid = self.tree.identify_row(ev.y)
        if iid:
            self._toggle(int(iid))
            self._count()
            return "break"

    def _space(self, _ev):
        for iid in self.tree.selection():
            self._toggle(int(iid))
        self._count()
        return "break"

    def _set_all(self, val):
        for i in self._visible():
            self.items[i]["checked"] = val
        self._refresh()

    def _open_web(self):
        sel = self.tree.selection()
        if sel:
            webbrowser.open(self.items[int(sel[0])]["url"])
        else:
            messagebox.showinfo("Mở trên YouTube", "Bôi đen 1 video trong danh sách trước.", parent=self)

    def _add(self):
        pairs = [(it["url"], it["title"], dict(views=it.get("views"), dur=it.get("dur"),
                                               date=it.get("date"), order=it.get("order", 0)))
                 for it in self.items if it["checked"]]
        if not pairs:
            return messagebox.showinfo("Chưa chọn", "Hãy tick chọn ít nhất 1 video.", parent=self)
        added = self.on_add(pairs)
        self.lbl_status.config(text=f"Đã thêm {added} video vào danh sách render "
                                    f"({len(pairs) - added} video trùng đã bỏ qua).")

    def _close(self):
        self.closed = True
        self.destroy()


# ---------------------------------------------------------------- giao diện
class App(tk.Tk):
    QUALITY_SRC = {"360p": 360, "480p": 480, "720p": 720, "1080p": 1080}
    CRF = {"Cao (nặng file)": 18, "Vừa": 21, "Tiết kiệm": 25}
    PRESET = {"Nhanh": "veryfast", "Cân bằng": "medium", "Chậm (đẹp hơn)": "slow"}

    def __init__(self):
        super().__init__()
        self.title("Render video từ YouTube")
        sw, sh = self.winfo_screenwidth(), self.winfo_screenheight()
        w, h = min(1220, sw - 40), min(860, sh - 90)
        self.geometry(f"{w}x{h}+{max(0, (sw - w) // 2)}+{max(0, (sh - h) // 2 - 20)}")
        self.minsize(min(1040, w), min(700, h))
        self.tracks = []        # danh sách file nhạc chèn cuối video
        self.track_dur = {}
        self.q = queue.Queue()
        self.stop_flag = threading.Event()
        self.renderers = set()
        self.rlock = threading.Lock()
        self.busy = False
        self.preview_dir = None
        _unthrottle()          # không để Windows bóp tốc độ khi cửa sổ bị ẩn / thu nhỏ
        self._setup_style()
        self._build()
        self._load_settings()
        self.protocol("WM_DELETE_WINDOW", self._on_close)
        self.after(100, self._poll)
        if not (FFMPEG and FFPROBE):
            self._log("! Chưa tìm thấy ffmpeg/ffprobe. Bấm 'Cài ffmpeg tự động' (góc phải dưới) "
                      "hoặc bỏ ffmpeg.exe + ffprobe.exe cạnh file này.")

    def report_callback_exception(self, exc, val, tb):
        import traceback
        traceback.print_exception(exc, val, tb)
        try:
            self._log(f"✗ Lỗi chương trình: {val}")
            self._set_busy(False)
        except Exception:  # noqa
            pass
        messagebox.showerror("Lỗi chương trình", str(val))

    def _on_close(self):
        keep_awake(False)
        self._save_settings()
        self.stop_flag.set()
        self._kill_all()
        self._clear_preview()
        self.destroy()

    def _setup_style(self):
        st = ttk.Style(self)
        try:
            st.theme_use("clam")        # theme này cho phép đổi màu nút/tab giống nhau trên mọi hệ điều hành
        except tk.TclError:
            pass
        fam = "Segoe UI" if IS_WIN else tkfont.nametofont("TkDefaultFont").actual("family")
        for name in ("TkDefaultFont", "TkTextFont", "TkMenuFont", "TkHeadingFont"):
            try:
                tkfont.nametofont(name).configure(family=fam, size=10)
            except tk.TclError:
                pass
        self.fam = fam
        self.configure(bg=C_BG)
        st.configure(".", background=C_BG, foreground=C_TEXT, font=(fam, 10), bordercolor=C_BORDER,
                     lightcolor=C_BG, darkcolor=C_BG, focuscolor=C_BG)
        st.configure("TLabel", background=C_BG, foreground=C_TEXT)
        st.configure("Hint.TLabel", foreground=C_MUTED, font=(fam, 9))
        st.configure("Title.TLabel", font=(fam, 17, "bold"), foreground=C_PRIMARY_D)
        st.configure("Status.TLabel", font=(fam, 10, "bold"))
        st.configure("TLabelframe", background=C_BG, bordercolor=C_BORDER, relief="solid", borderwidth=1)
        st.configure("TLabelframe.Label", background=C_BG, foreground=C_PRIMARY_D, font=(fam, 10, "bold"))
        st.configure("TCheckbutton", background=C_BG, padding=(2, 3))
        st.map("TCheckbutton", background=[("active", C_BG)], foreground=[("disabled", "#9ca3af")])
        st.configure("TButton", padding=(10, 5), background="#e5e7eb", foreground=C_TEXT, borderwidth=1,
                     relief="flat")
        st.map("TButton", background=[("disabled", "#eef0f3"), ("pressed", "#c7cbd3"), ("active", "#d9dce2")],
               foreground=[("disabled", "#9ca3af")])
        st.configure("Accent.TButton", font=(fam, 11, "bold"), padding=(22, 9), background=C_PRIMARY,
                     foreground="white")
        st.map("Accent.TButton", background=[("disabled", "#93b4f5"), ("pressed", C_PRIMARY_D),
                                             ("active", C_PRIMARY_D)], foreground=[("disabled", "white")])
        st.configure("Danger.TButton", font=(fam, 10, "bold"), padding=(18, 9), background=C_DANGER,
                     foreground="white")
        st.map("Danger.TButton", background=[("disabled", "#e5e7eb"), ("pressed", C_DANGER_D),
                                             ("active", C_DANGER_D)], foreground=[("disabled", "#9ca3af")])
        st.configure("Small.TButton", padding=(6, 3))
        for w in ("TEntry", "TSpinbox", "TCombobox"):
            st.configure(w, fieldbackground="white", background="white", padding=3)
        st.map("TCombobox", fieldbackground=[("readonly", "white"), ("disabled", "#eef0f3")])
        st.map("TEntry", fieldbackground=[("disabled", "#eef0f3")])
        st.map("TSpinbox", fieldbackground=[("disabled", "#eef0f3")])
        st.configure("TNotebook", background=C_BG, borderwidth=0, tabmargins=(0, 0, 0, 0))
        st.configure("TNotebook.Tab", padding=(7, 8), background="#e3e7ee", foreground=C_MUTED,
                     font=(fam, 10, "bold"))
        st.map("TNotebook.Tab", background=[("selected", C_BG)], foreground=[("selected", C_PRIMARY_D)])
        st.configure("Treeview", rowheight=27, background="white", fieldbackground="white",
                     foreground=C_TEXT, bordercolor=C_BORDER)
        st.map("Treeview", background=[("selected", "#dbe7ff")], foreground=[("selected", C_TEXT)])
        st.configure("Treeview.Heading", font=(fam, 10, "bold"), background="#e5e7eb", padding=(6, 5))
        st.configure("Horizontal.TProgressbar", troughcolor="#e5e7eb", background=C_PRIMARY, thickness=16,
                     bordercolor=C_BORDER)

    def _row(self, parent, r, label):
        ttk.Label(parent, text=label).grid(row=r, column=0, sticky="w", pady=4, padx=(0, 12))
        f = ttk.Frame(parent)
        f.grid(row=r, column=1, sticky="we", pady=4)
        return f

    def _spin(self, parent, lo, hi, val, width=6, inc=1):
        s = ttk.Spinbox(parent, from_=lo, to=hi, increment=inc, width=width, justify="center")
        s.set(str(val))
        return s

    @staticmethod
    def _set_spin(widget, value):
        widget.set(str(value))

    def _build(self):
        cpu = os.cpu_count() or 4
        root = ttk.Frame(self, padding=(16, 12))
        root.pack(fill="both", expand=True)
        root.columnconfigure(0, weight=1)
        root.rowconfigure(1, weight=1)

        # ---- tiêu đề
        head = ttk.Frame(root)
        head.grid(row=0, column=0, sticky="we", pady=(0, 10))
        ttk.Label(head, text="🎬  Render video từ YouTube", style="Title.TLabel").pack(side="left")
        ttk.Label(head, text="Thêm video  ➜  chỉnh cài đặt ở các tab bên phải  ➜  bấm Render",
                  style="Hint.TLabel").pack(side="right")

        body = ttk.Frame(root)
        body.grid(row=1, column=0, sticky="nsew")
        body.columnconfigure(0, weight=5, uniform="col")
        body.columnconfigure(1, weight=6, uniform="col")
        body.rowconfigure(0, weight=1)
        left = ttk.Frame(body)
        left.grid(row=0, column=0, sticky="nsew", padx=(0, 8))
        right = ttk.Frame(body)
        right.grid(row=0, column=1, sticky="nsew", padx=(8, 0))

        # =============================================================== CỘT TRÁI
        # ① danh sách video
        f1 = ttk.LabelFrame(left, text=" ① Danh sách video ", padding=(12, 10))
        f1.pack(fill="both", expand=True)
        r = ttk.Frame(f1)
        r.pack(fill="x")
        self.ent_link = ttk.Entry(r)
        self.ent_link.pack(side="left", fill="x", expand=True, ipady=3)
        self.ent_link.bind("<Return>", lambda e: self.add_from_entry())
        ttk.Button(r, text="Thêm link", command=self.add_from_entry).pack(side="left", padx=(8, 0))
        r = ttk.Frame(f1)
        r.pack(fill="x", pady=(8, 8))
        ttk.Button(r, text="📋 Dán", command=self.paste_links).pack(side="left")
        ttk.Button(r, text="🔍 Quét kênh / playlist...", command=self.open_channel).pack(side="left", padx=6)
        ttk.Button(r, text="Xóa hết", command=self.clear_items).pack(side="right")
        ttk.Button(r, text="Xóa chọn", command=self.remove_selected).pack(side="right", padx=6)
        box = ttk.Frame(f1)
        box.pack(fill="both", expand=True)
        self.items = {}
        self._row_seq = 0
        self.tv_heads = {"title": "Tên video", "link": "Link", "date": "Ngày đăng", "views": "View",
                         "dur": "Thời gian", "status": "Trạng thái"}
        self.sort_col, self.sort_rev = None, False
        self.tv = ttk.Treeview(box, columns=tuple(self.tv_heads), show="headings", height=9,
                               selectmode="extended")
        for col, w, anc in (("title", 190, "w"), ("link", 80, "w"), ("date", 76, "center"),
                            ("views", 58, "center"), ("dur", 62, "center"), ("status", 66, "center")):
            if col in ("title", "date", "views", "dur"):      # bấm tiêu đề cột để sắp xếp
                self.tv.heading(col, text=self.tv_heads[col], command=lambda c=col: self._sort_main(c))
            else:
                self.tv.heading(col, text=self.tv_heads[col])
            self.tv.column(col, width=w, anchor=anc, stretch=(col == "title"))
        vs = ttk.Scrollbar(box, orient="vertical", command=self.tv.yview)
        self.tv.configure(yscrollcommand=vs.set)
        self.tv.pack(side="left", fill="both", expand=True)
        vs.pack(side="right", fill="y")
        self.tv.tag_configure("ok", foreground=C_OK)
        self.tv.tag_configure("err", foreground=C_DANGER)
        self.tv.bind("<Delete>", lambda e: self.remove_selected())
        self.tv.bind("<Control-v>", lambda e: self.paste_links())
        ttk.Label(f1, text="Mẹo: Ctrl+V để dán link nhanh • chọn dòng rồi nhấn Delete để xóa • "
                           "‘Xem trước’ dùng dòng đang chọn • bấm tiêu đề cột để sắp xếp (Ngày đăng / View / Thời gian).", style="Hint.TLabel", wraplength=440,
                  justify="left").pack(anchor="w", pady=(6, 0))

        # ② lưu
        f4 = ttk.LabelFrame(left, text=" ② Lưu video ", padding=(12, 10))
        f4.pack(fill="x", pady=(10, 0))
        f4.columnconfigure(1, weight=1)
        r = self._row(f4, 0, "Lưu vào:")
        self.var_out = tk.StringVar(value=os.path.join(os.path.expanduser("~"), "Downloads", "render"))
        ttk.Entry(r, textvariable=self.var_out).pack(side="left", fill="x", expand=True, ipady=2)
        ttk.Button(r, text="Chọn...", command=self.pick_out).pack(side="left", padx=(8, 0))
        ttk.Button(r, text="Mở", command=self.open_out).pack(side="left", padx=(6, 0))
        self.var_keep = tk.BooleanVar(value=False)
        ttk.Checkbutton(f4, text="Giữ lại file video gốc đã tải (để dùng lần sau)",
                        variable=self.var_keep).grid(row=1, column=0, columnspan=2, sticky="w")

        # =============================================================== CỘT PHẢI: các tab cài đặt
        nb = ttk.Notebook(right)
        nb.pack(fill="both", expand=True)

        # ---------------- tab 1: cắt & ảnh
        t1 = ttk.Frame(nb, padding=(2, 10))
        nb.add(t1, text=" ✂ Cắt & ảnh ")
        a = ttk.LabelFrame(t1, text=" Đoạn video sử dụng ", padding=(12, 8))
        a.pack(fill="x")
        a.columnconfigure(1, weight=1)
        r = self._row(a, 0, "Bắt đầu render từ phút:")
        self.ent_start = ttk.Entry(r, width=8, justify="center")
        self.ent_start.insert(0, "0")
        self.ent_start.pack(side="left", ipady=2)
        ttk.Label(r, text="cắt bỏ phần trước mốc này (nhập 2, 2.5 hoặc 2:30)", style="Hint.TLabel").pack(
            side="left", padx=8)
        r = self._row(a, 1, "Giữ nguyên … phút đầu:")
        self.sp_head = self._spin(r, 0, 600, 5, inc=0.5)
        self.sp_head.pack(side="left")
        ttk.Label(r, text="phút (hình + tiếng gốc, tính từ mốc bắt đầu)", style="Hint.TLabel").pack(
            side="left", padx=8)

        b = ttk.LabelFrame(t1, text=" Phần còn lại ➜ ảnh random ", padding=(12, 8))
        b.pack(fill="x", pady=10)
        b.columnconfigure(1, weight=1)
        self.var_nostills = tk.BooleanVar(value=False)
        ttk.Checkbutton(b, text="Không dùng ảnh tĩnh ngẫu nhiên — cho video chạy bình thường từ đầu đến cuối",
                        variable=self.var_nostills, command=self._stills_toggle).grid(
            row=2, column=0, columnspan=2, sticky="w", pady=(6, 0))
        r = self._row(b, 0, "Cứ mỗi … giây lấy 1 ảnh:")
        self.sp_int = self._spin(r, 0.5, 3600, 10, width=7, inc=0.5)
        self.sp_int.pack(side="left")
        ttk.Label(r, text="giây").pack(side="left", padx=(6, 12))
        self.sec_btns = []
        for sec in (5, 10, 30, 60):
            bt = ttk.Button(r, text=f"{sec}s", width=4, style="Small.TButton",
                            command=lambda v=sec: self._set_spin(self.sp_int, v))
            bt.pack(side="left", padx=2)
            self.sec_btns.append(bt)
        ttk.Label(b, text="Mỗi ảnh được chọn ngẫu nhiên trong đúng khoảng thời gian đó và giữ đứng yên đến hết "
                          "khoảng. Số giây càng nhỏ ➜ càng nhiều ảnh ➜ render càng lâu (có thể nhập số lẻ, "
                          "vd 2.5).", style="Hint.TLabel", wraplength=470, justify="left").grid(
            row=1, column=0, columnspan=2, sticky="w", pady=(4, 0))

        c = ttk.LabelFrame(t1, text=" Chất lượng & tốc độ ", padding=(12, 8))
        c.pack(fill="x")
        c.columnconfigure(1, weight=1)
        r = self._row(c, 0, "Chất lượng:")
        ttk.Label(r, text="Tải nguồn").pack(side="left")
        self.cb_src = ttk.Combobox(r, values=list(self.QUALITY_SRC), state="readonly", width=7)
        self.cb_src.set("720p")
        self.cb_src.pack(side="left", padx=(6, 18))
        ttk.Label(r, text="Xuất").pack(side="left")
        self.cb_crf = ttk.Combobox(r, values=list(self.CRF), state="readonly", width=14)
        self.cb_crf.set("Vừa")
        self.cb_crf.pack(side="left", padx=6)
        r = self._row(c, 1, "Tốc độ mã hóa:")
        self.cb_preset = ttk.Combobox(r, values=list(self.PRESET), state="readonly", width=16)
        self.cb_preset.set("Nhanh")
        self.cb_preset.pack(side="left")
        r = self._row(c, 2, "Đa luồng:")
        ttk.Label(r, text="Video song song").pack(side="left")
        self.sp_vw = self._spin(r, 1, 4, 2, width=4)
        self.sp_vw.pack(side="left", padx=(6, 16))
        ttk.Label(r, text="Luồng ảnh / video").pack(side="left")
        self.sp_sw = self._spin(r, 1, 8, min(4, cpu), width=4)
        self.sp_sw.pack(side="left", padx=6)
        self.var_hw = tk.BooleanVar(value=True)
        ttk.Checkbutton(c, text="⚡ Tăng tốc bằng card đồ họa nếu có (NVIDIA/Intel/AMD, tự động dùng CPU nếu lỗi)",
                        variable=self.var_hw).grid(row=4, column=0, columnspan=2, sticky="w", pady=(4, 0))
        ttk.Label(c, text=f"Máy có {cpu} luồng CPU. Nhiều luồng nhanh hơn nhưng ngốn CPU/RAM; máy yếu để 1–2.",
                  style="Hint.TLabel").grid(row=3, column=0, columnspan=2, sticky="w")

        # ---------------- tab 2: hiệu ứng & chữ chạy
        t2 = ttk.Frame(nb, padding=(2, 10))
        nb.add(t2, text=" ✨ Hiệu ứng & chữ ")
        f5 = ttk.LabelFrame(t2, text=" Hiệu ứng cho các ảnh ", padding=(12, 8))
        f5.pack(fill="x")
        self.fx = {k: tk.BooleanVar(value=False) for k in ("fade", "zoom", "bw", "vignette", "kb_random", "grade")}
        self.fx["fade"].set(True)
        self.fx["kb_random"].set(True)
        self.fx["grade"].set(True)
        r = ttk.Frame(f5)
        r.pack(anchor="w", pady=3)
        ttk.Checkbutton(r, text="Fade vào/ra mỗi ảnh", variable=self.fx["fade"]).pack(side="left")
        self.sp_fade = self._spin(r, 0.1, 5, 1.0, width=5, inc=0.1)
        self.sp_fade.pack(side="left", padx=6)
        ttk.Label(r, text="giây").pack(side="left")
        r = ttk.Frame(f5)
        r.pack(anchor="w", pady=3)
        ttk.Checkbutton(r, text="Zoom chậm (Ken Burns)", variable=self.fx["zoom"]).pack(side="left")
        self.sp_zoom = self._spin(r, 1, 50, 10, width=5)
        self.sp_zoom.pack(side="left", padx=6)
        ttk.Label(r, text="%", style="Hint.TLabel").pack(side="left")
        ttk.Checkbutton(r, text="Hướng ngẫu nhiên (vào/ra/góc)", variable=self.fx["kb_random"]).pack(side="left", padx=(14, 0))
        r = ttk.Frame(f5)
        r.pack(anchor="w", pady=3)
        ttk.Checkbutton(r, text="Màu điện ảnh (đậm màu, nét hơn)", variable=self.fx["grade"]).pack(side="left", padx=(0, 14))
        r = ttk.Frame(f5)
        r.pack(anchor="w", pady=3)
        ttk.Checkbutton(r, text="Đen trắng", variable=self.fx["bw"]).pack(side="left", padx=(0, 14))
        ttk.Checkbutton(r, text="Vignette (tối viền)", variable=self.fx["vignette"]).pack(side="left")

        f6 = ttk.LabelFrame(t2, text=" Chữ chạy ngang dưới cùng video ", padding=(12, 8))
        f6.pack(fill="x", pady=(10, 0))
        f6.columnconfigure(1, weight=1)
        self.var_mq = tk.BooleanVar(value=False)
        ttk.Checkbutton(f6, text="Bật chữ chạy (áp dụng cho cả video, chạy liên tục)",
                        variable=self.var_mq).grid(row=0, column=0, columnspan=2, sticky="w")
        r = self._row(f6, 1, "Nội dung:")
        self.ent_mq = ttk.Entry(r)
        self.ent_mq.insert(0, "Đăng ký kênh để xem thêm video mới mỗi ngày!")
        self.ent_mq.pack(fill="x", expand=True, ipady=2)
        r = self._row(f6, 2, "Cỡ chữ:")
        self.sp_mqsize = self._spin(r, 2, 15, 5, width=4)
        self.sp_mqsize.pack(side="left", padx=(0, 4))
        ttk.Label(r, text="% chiều cao").pack(side="left", padx=(0, 14))
        ttk.Label(r, text="Chạy hết 1 màn hình trong").pack(side="left")
        self.sp_mqsec = self._spin(r, 2, 60, 10, width=4)
        self.sp_mqsec.pack(side="left", padx=4)
        ttk.Label(r, text="giây").pack(side="left")
        r = self._row(f6, 3, "Màu / nền:")
        self.cb_mqcol = ttk.Combobox(r, values=list(MARQUEE_COLORS), state="readonly", width=12)
        self.cb_mqcol.set("Trắng")
        self.cb_mqcol.pack(side="left")
        self.var_mqbox = tk.BooleanVar(value=True)
        ttk.Checkbutton(r, text="Nền đen mờ phía sau chữ", variable=self.var_mqbox).pack(side="left", padx=14)
        r = self._row(f6, 4, "Font (.ttf):")
        self.var_font = tk.StringVar(value=find_font())
        ttk.Entry(r, textvariable=self.var_font).pack(side="left", fill="x", expand=True, ipady=2)
        ttk.Button(r, text="Chọn...", command=self.pick_font).pack(side="left", padx=(8, 0))
        ttk.Label(f6, text="Font cần có tiếng Việt (Segoe UI, Arial, Tahoma... là ổn).",
                  style="Hint.TLabel").grid(row=5, column=0, columnspan=2, sticky="w")

        # ---------------- tab 3: nhạc cuối video
        t3 = ttk.Frame(nb, padding=(2, 10))
        nb.add(t3, text=" 🎵 Nhạc ")
        f9 = ttk.LabelFrame(t3, text=" Chèn nhạc giữa video (hình đứng yên) ", padding=(12, 8))
        f9.pack(fill="both", expand=True)
        f9.columnconfigure(0, weight=1)
        self.var_music = tk.BooleanVar(value=False)
        ttk.Checkbutton(f9, text="Chèn nhạc vào video (bỏ tick = không chèn)", variable=self.var_music,
                        command=self._music_toggle).grid(row=0, column=0, columnspan=2, sticky="w")
        lbox = ttk.Frame(f9)
        lbox.grid(row=1, column=0, sticky="nsew", pady=(8, 4))
        f9.rowconfigure(1, weight=1)
        self.lb = tk.Listbox(lbox, height=6, selectmode="extended", activestyle="none", relief="solid",
                             borderwidth=1, highlightthickness=0, bg="white", fg=C_TEXT,
                             selectbackground="#dbe7ff", selectforeground=C_TEXT, font=(self.fam, 10),
                             disabledforeground="#9ca3af")
        lsb = ttk.Scrollbar(lbox, orient="vertical", command=self.lb.yview)
        self.lb.configure(yscrollcommand=lsb.set)
        self.lb.pack(side="left", fill="both", expand=True)
        lsb.pack(side="right", fill="y")
        side = ttk.Frame(f9)
        side.grid(row=1, column=1, sticky="n", padx=(8, 0), pady=(8, 4))
        self.btn_madd = ttk.Button(side, text="➕ Thêm bài...", command=self.add_tracks)
        self.btn_mdel = ttk.Button(side, text="Xóa bài chọn", command=self.remove_tracks)
        self.btn_mup = ttk.Button(side, text="▲ Lên", command=lambda: self.move_tracks(-1))
        self.btn_mdn = ttk.Button(side, text="▼ Xuống", command=lambda: self.move_tracks(1))
        self.btn_mclr = ttk.Button(side, text="Xóa hết", command=self.clear_tracks)
        for bt in (self.btn_madd, self.btn_mdel, self.btn_mup, self.btn_mdn, self.btn_mclr):
            bt.pack(fill="x", pady=2)
        self.lbl_tracks = ttk.Label(f9, text="", style="Hint.TLabel")
        self.lbl_tracks.grid(row=2, column=0, columnspan=2, sticky="w")
        opt = ttk.Frame(f9)
        opt.grid(row=3, column=0, columnspan=2, sticky="we", pady=(8, 0))
        opt.columnconfigure(1, weight=1)
        r = self._row(opt, 0, "Chèn khi video chạy đến:")
        self.sp_mpct = self._spin(r, 0, 100, 70, width=5, inc=5)
        self.sp_mpct.pack(side="left")
        ttk.Label(r, text="% độ dài video  (70 = chạy 70% rồi dừng hình để phát nhạc)",
                  style="Hint.TLabel").pack(side="left", padx=6)
        r = self._row(opt, 1, "Âm lượng nhạc:")
        self.sp_mvol = self._spin(r, 0, 200, 100, width=5, inc=5)
        self.sp_mvol.pack(side="left")
        ttk.Label(r, text="%").pack(side="left", padx=(4, 18))
        ttk.Label(r, text="Mờ dần vào/ra").pack(side="left")
        self.sp_mfade = self._spin(r, 0, 15, 2, width=4, inc=0.5)
        self.sp_mfade.pack(side="left", padx=4)
        ttk.Label(r, text="giây").pack(side="left")
        r = self._row(opt, 2, "Thứ tự:")
        self.var_mshuf = tk.BooleanVar(value=True)
        self.chk_mshuf = ttk.Checkbutton(r, text="Phát ngẫu nhiên thứ tự các bài", variable=self.var_mshuf)
        self.chk_mshuf.pack(side="left")
        ttk.Label(f9, text="Khi video chạy đến mốc %, hình dừng lại ở 1 khung, tiếng gốc tạm dừng và phát ĐỦ tất "
                           "cả các bài (không cắt giữa chừng); hết nhạc thì video chạy tiếp từ chỗ đã dừng. "
                           "Thời gian đoạn nhạc = tổng độ dài các bài.", style="Hint.TLabel",
                  wraplength=470, justify="left").grid(row=4, column=0, columnspan=2, sticky="w", pady=(8, 0))
        self.music_widgets = [self.lb, self.btn_madd, self.btn_mdel, self.btn_mup, self.btn_mdn, self.btn_mclr,
                              self.sp_mpct, self.sp_mvol, self.sp_mfade, self.chk_mshuf]
        self._refresh_tracks()
        self._music_toggle()

        # ---------------- tab 3b: hiệu ứng động
        t5 = ttk.Frame(nb, padding=(2, 10))
        nb.add(t5, text=" 🎆 Hiệu ứng động ")
        f7 = ttk.LabelFrame(t5, text=" Hiệu ứng động chồng lên cả video (tick để bật) ", padding=(12, 8))
        f7.pack(fill="x")
        self.fxo = {k: tk.BooleanVar(value=False) for k, _ in OVERLAY_FX}
        grid = ttk.Frame(f7)
        grid.pack(fill="x")
        for i, (k, label) in enumerate(OVERLAY_FX):
            grid.columnconfigure(i % 2, weight=1)
            ttk.Checkbutton(grid, text=label, variable=self.fxo[k]).grid(row=i // 2, column=i % 2, sticky="w",
                                                                           padx=(0, 10), pady=1)
        r = ttk.Frame(f7)
        r.pack(fill="x", pady=(8, 0))
        ttk.Label(r, text="Số lượng:").pack(side="left")
        self.cb_fxden = ttk.Combobox(r, values=list(FX_DENSITY), state="readonly", width=7)
        self.cb_fxden.set("Vừa")
        self.cb_fxden.pack(side="left", padx=(6, 16))
        ttk.Label(r, text="Tốc độ:").pack(side="left")
        self.cb_fxspd = ttk.Combobox(r, values=list(FX_SPEED), state="readonly", width=7)
        self.cb_fxspd.set("Vừa")
        self.cb_fxspd.pack(side="left", padx=6)
        r = ttk.Frame(f7)
        r.pack(fill="x", pady=(6, 0))
        ttk.Label(r, text="Chữ trên nút đăng ký:").pack(side="left")
        self.ent_sub = ttk.Entry(r, width=22)
        self.ent_sub.insert(0, "ĐĂNG KÝ KÊNH")
        self.ent_sub.pack(side="left", padx=6, ipady=2)
        ttk.Label(f7, text="Để trống hết = không thêm hiệu ứng nào. Sóng nhạc / thanh EQ chạy theo âm thanh thật của "
                           "video. Nút đăng ký trượt vào 8 giây mỗi 35 giây (cần font ở tab 'Hiệu ứng & chữ'). "
                           "Bật nhiều hiệu ứng cùng lúc sẽ render lâu hơn; có thể bấm 'Xem trước' để thử.",
                  style="Hint.TLabel", wraplength=470, justify="left").pack(anchor="w", pady=(8, 0))

        # ---------------- tab 3c: logo
        t6 = ttk.Frame(nb, padding=(2, 10))
        nb.add(t6, text=" 🖼 Logo ")
        f8 = ttk.LabelFrame(t6, text=" Chèn logo vào video ", padding=(12, 8))
        f8.pack(fill="x")
        f8.columnconfigure(1, weight=1)
        self.var_logo = tk.BooleanVar(value=False)
        ttk.Checkbutton(f8, text="Chèn logo (bỏ tick = không chèn)", variable=self.var_logo).grid(
            row=0, column=0, columnspan=2, sticky="w")
        r = self._row(f8, 1, "File logo:")
        self.var_logopath = tk.StringVar(value="")
        ttk.Entry(r, textvariable=self.var_logopath).pack(side="left", fill="x", expand=True, ipady=2)
        ttk.Button(r, text="Chọn...", command=self.pick_logo).pack(side="left", padx=(8, 0))
        r = self._row(f8, 2, "Kích thước:")
        self.sp_lgw = self._spin(r, 2, 80, 15, width=5)
        self.sp_lgw.pack(side="left")
        ttk.Label(r, text="% chiều rộng video").pack(side="left", padx=(4, 16))
        ttk.Label(r, text="Độ đậm").pack(side="left")
        self.sp_lgop = self._spin(r, 5, 100, 100, width=5, inc=5)
        self.sp_lgop.pack(side="left", padx=4)
        ttk.Label(r, text="%").pack(side="left")
        r = self._row(f8, 3, "Vị trí nhanh:")
        self.cb_lgpos = ttk.Combobox(r, values=list(LOGO_PRESETS), state="readonly", width=12)
        self.cb_lgpos.set("Trên phải")
        self.cb_lgpos.pack(side="left")
        self.cb_lgpos.bind("<<ComboboxSelected>>", lambda _e: self._logo_preset())
        r = self._row(f8, 4, "Tọa độ:")
        ttk.Label(r, text="X").pack(side="left")
        self.sp_lgx = self._spin(r, 0, 100, 98, width=5)
        self.sp_lgx.pack(side="left", padx=(4, 12))
        ttk.Label(r, text="Y").pack(side="left")
        self.sp_lgy = self._spin(r, 0, 100, 3, width=5)
        self.sp_lgy.pack(side="left", padx=4)
        ttk.Label(r, text="(0 = sát trái/trên … 100 = sát phải/dưới)", style="Hint.TLabel").pack(side="left", padx=8)
        for sp in (self.sp_lgw, self.sp_lgx, self.sp_lgy):
            sp.configure(command=self._logo_manual)
            sp.bind("<KeyRelease>", lambda _e: self._logo_manual())
        self.cv_logo = tk.Canvas(f8, width=self.LG_W, height=self.LG_H, bg="#111827", highlightthickness=1,
                                 highlightbackground=C_BORDER, cursor="crosshair")
        self.cv_logo.grid(row=5, column=0, columnspan=2, pady=(8, 2))
        self.cv_logo.bind("<Button-1>", self._logo_drag)
        self.cv_logo.bind("<B1-Motion>", self._logo_drag)
        self.lbl_lgpx = ttk.Label(f8, text="", style="Hint.TLabel")
        self.lbl_lgpx.grid(row=6, column=0, columnspan=2)
        ttk.Label(f8, text="Bấm hoặc kéo chuột trên khung xem để đặt logo. Nên dùng PNG nền trong suốt.",
                  style="Hint.TLabel").grid(row=7, column=0, columnspan=2)
        self.logo_aspect = 0.5
        self._draw_logo()

        # ---------------- tab 4: kết nối YouTube
        t4 = ttk.Frame(nb, padding=(2, 10))
        nb.add(t4, text=" 🌐 YouTube ")
        g = ttk.LabelFrame(t4, text=" Đăng nhập (cookies) ", padding=(12, 8))
        g.pack(fill="x")
        r = ttk.Frame(g)
        r.pack(fill="x")
        ttk.Label(r, text="Cookies:").pack(side="left")
        self.cb_cookie = ttk.Combobox(r, values=["Tự động", "Không dùng", "firefox", "chrome", "edge", "brave",
                                                 "opera"], state="readonly", width=11)
        self.cb_cookie.set("Tự động")
        self.cb_cookie.pack(side="left", padx=6)
        self.cb_cookie.bind("<<ComboboxSelected>>", lambda e: (self.var_cfile.set(""), self.lbl_cfile.config(text="")))
        self.var_cfile = tk.StringVar()
        ttk.Button(r, text="hoặc cookies.txt...", command=self.pick_cookie_file).pack(side="left")
        self.lbl_cfile = ttk.Label(r, text="", style="Hint.TLabel")
        self.lbl_cfile.pack(side="left", padx=6)
        ttk.Label(g, text="Tự động: bị YouTube chặn (nghi bot) thì tool tự thử cookies Firefox/Edge/Chrome đã đăng "
                          "nhập YouTube. Chrome/Edge cần đóng hẳn trình duyệt.", style="Hint.TLabel",
                  wraplength=500, justify="left").pack(anchor="w", pady=(6, 0))

        f8 = ttk.LabelFrame(t4, text=" Chống bị YouTube chặn ", padding=(12, 8))
        f8.pack(fill="x", pady=10)
        f8.columnconfigure(1, weight=1)
        r = self._row(f8, 0, "Proxy (tùy chọn):")
        self.ent_proxy = ttk.Entry(r)
        self.ent_proxy.pack(fill="x", expand=True, ipady=2)
        ttk.Label(f8, text="Ví dụ: http://user:pass@host:port hoặc socks5://host:port (bỏ trống = IP của bạn)",
                  style="Hint.TLabel").grid(row=1, column=0, columnspan=2, sticky="w")
        r = self._row(f8, 2, "Tự động né chặn:")
        self.var_fallback = tk.BooleanVar(value=True)
        ttk.Checkbutton(r, text="Bị chặn thì tự đổi client (web_safari, mweb, tv)",
                        variable=self.var_fallback).pack(side="left")
        r = self._row(f8, 3, "Nghỉ giữa các video:")
        self.sp_sleep = self._spin(r, 0, 120, 3, width=5)
        self.sp_sleep.pack(side="left")
        ttk.Label(r, text="giây (ngẫu nhiên, tránh tải dồn dập)", style="Hint.TLabel").pack(side="left", padx=8)

        f10 = ttk.LabelFrame(t4, text=" Công cụ ", padding=(12, 8))
        f10.pack(fill="x")
        r = ttk.Frame(f10)
        r.pack(anchor="w")
        self.btn_upd = ttk.Button(r, text="⟳ Cập nhật yt-dlp", command=self.update_ytdlp)
        self.btn_upd.pack(side="left")
        ttk.Button(r, text="Kiểm tra (Deno / PO Token)", command=self.check_env).pack(side="left", padx=6)
        self.btn_pot = ttk.Button(r, text="Cài plugin PO Token", command=self.install_pot)
        self.btn_pot.pack(side="left")

        # =============================================================== tiến trình + nhật ký
        f7 = ttk.LabelFrame(root, text=" Tiến trình ", padding=(12, 8))
        f7.grid(row=2, column=0, sticky="we", pady=(10, 0))
        self.pb = ttk.Progressbar(f7, maximum=100)
        self.pb.pack(fill="x")
        self.lbl = ttk.Label(f7, text="Sẵn sàng", style="Status.TLabel")
        self.lbl.pack(anchor="w", pady=(6, 4))
        lf = ttk.Frame(f7)
        lf.pack(fill="x")
        self.log = tk.Text(lf, height=6, state="disabled", wrap="word", font=(self.fam, 9), relief="solid",
                           borderwidth=1, highlightthickness=0, background="white", padx=8, pady=6)
        lgs = ttk.Scrollbar(lf, orient="vertical", command=self.log.yview)
        self.log.configure(yscrollcommand=lgs.set)
        self.log.pack(side="left", fill="x", expand=True)
        lgs.pack(side="right", fill="y")
        self.log.tag_configure("err", foreground=C_DANGER)
        self.log.tag_configure("ok", foreground=C_OK)
        self.log.tag_configure("warn", foreground=C_WARN)

        # =============================================================== nút điều khiển
        fb = ttk.Frame(root)
        fb.grid(row=3, column=0, sticky="we", pady=(12, 0))
        self.btn_go = ttk.Button(fb, text="▶  Render", style="Accent.TButton", command=self.start)
        self.btn_go.pack(side="left")
        self.btn_prev = ttk.Button(fb, text="👁  Xem trước", command=self.preview)
        self.btn_prev.pack(side="left", padx=10, ipady=4)
        self.btn_stop = ttk.Button(fb, text="■  Dừng", style="Danger.TButton", command=self.stop,
                                   state="disabled")
        self.btn_stop.pack(side="left")
        self.btn_bg = ttk.Button(fb, text="⬇  Chạy ngầm", command=self.go_background)
        self.btn_bg.pack(side="left", padx=10, ipady=4)
        ttk.Label(fb, text="Xem trước: tải ~40 giây từ mốc bắt đầu, render thử với đúng cài đặt rồi mở bằng "
                           "trình phát của máy.", style="Hint.TLabel").pack(side="left", padx=14)
        self.btn_ff = ttk.Button(fb, text="Cài ffmpeg tự động", command=self.install_ffmpeg)
        if not (FFMPEG and FFPROBE):
            self.btn_ff.pack(side="right")

    # ------------------------------------------------------------ lưu / nạp cấu hình
    def _setting_fields(self):
        """Các ô nhập (lấy/gán bằng chuỗi) và các biến tick (True/False) được lưu vào file cấu hình."""
        txt = dict(start=self.ent_start, head=self.sp_head, interval=self.sp_int, src=self.cb_src,
                   crf=self.cb_crf, preset=self.cb_preset, vw=self.sp_vw, sw=self.sp_sw,
                   fade_sec=self.sp_fade, zoom_pct=self.sp_zoom, mq_text=self.ent_mq, mq_size=self.sp_mqsize,
                   mq_secs=self.sp_mqsec, mq_color=self.cb_mqcol, m_pct=self.sp_mpct, m_vol=self.sp_mvol,
                   m_fade=self.sp_mfade, fxo_den=self.cb_fxden, fxo_spd=self.cb_fxspd, fxo_sub=self.ent_sub,
                   lg_w=self.sp_lgw, lg_op=self.sp_lgop, lg_x=self.sp_lgx, lg_y=self.sp_lgy, lg_pos=self.cb_lgpos,
                   cookie=self.cb_cookie, proxy=self.ent_proxy, sleep=self.sp_sleep)
        var = dict(out=self.var_out, keep=self.var_keep, mq_on=self.var_mq, mq_box=self.var_mqbox,
                   font=self.var_font, music_on=self.var_music, m_shuf=self.var_mshuf,
                   cfile=self.var_cfile, fallback=self.var_fallback, no_stills=self.var_nostills,
                   logo_on=self.var_logo, logo_path=self.var_logopath, hw=self.var_hw)
        for k, v in self.fx.items():
            var["fx_" + k] = v
        for k, v in self.fxo.items():
            var["fxo_" + k] = v
        return txt, var

    @staticmethod
    def _put(w, v):
        v = str(v)
        if isinstance(w, ttk.Combobox):
            if v in [str(x) for x in w.cget("values")]:
                w.set(v)
        elif isinstance(w, ttk.Spinbox):
            w.set(v)
        else:
            w.delete(0, "end")
            w.insert(0, v)

    def _save_settings(self):
        try:
            txt, var = self._setting_fields()
            data = {k: w.get() for k, w in txt.items()}
            data.update({k: v.get() for k, v in var.items()})
            data["tracks"] = list(self.tracks)
            with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False, indent=2)
        except Exception:  # noqa  (không lưu được thì thôi, không làm phiền người dùng)
            pass

    def _load_settings(self):
        try:
            with open(SETTINGS_FILE, encoding="utf-8") as f:
                data = json.load(f)
            if not isinstance(data, dict):
                return
        except (OSError, ValueError):
            return
        txt, var = self._setting_fields()
        for k, w in txt.items():
            if k in data:
                try:
                    self._put(w, data[k])
                except Exception:  # noqa
                    pass
        for k, v in var.items():
            if k not in data:
                continue
            try:
                if k == "font" and data[k] and not os.path.isfile(data[k]):
                    continue                    # font cũ không còn -> giữ font mặc định của máy
                if k in ("cfile", "logo_path") and data[k] and not os.path.isfile(data[k]):
                    continue
                v.set(data[k])
            except Exception:  # noqa
                pass
        if self.var_cfile.get():
            self.lbl_cfile.config(text=os.path.basename(self.var_cfile.get()))
        for p in data.get("tracks") or []:
            if isinstance(p, str) and os.path.isfile(p) and p not in self.tracks:
                self.tracks.append(p)
                self.track_dur[p] = probe_duration(p)
        self._refresh_tracks()
        self._music_toggle()
        self._stills_toggle()
        self._probe_logo()
        self._draw_logo()

    # ------------------------------------------------------------ chế độ không dùng ảnh tĩnh
    def _stills_toggle(self):
        st = "disabled" if self.var_nostills.get() else "normal"
        for w in [self.sp_head, self.sp_int] + self.sec_btns:
            try:
                w.config(state=st)
            except tk.TclError:
                pass

    # ------------------------------------------------------------ nhạc cuối video
    def _music_toggle(self):
        st = "normal" if self.var_music.get() else "disabled"
        for w in self.music_widgets:
            try:
                w.config(state=st)
            except tk.TclError:
                pass

    def _refresh_tracks(self, select=()):
        old = str(self.lb.cget("state"))
        self.lb.config(state="normal")
        self.lb.delete(0, "end")
        for i, p in enumerate(self.tracks):
            self.lb.insert("end", f"{i + 1}.  {os.path.basename(p)}    [{fmt_dur(self.track_dur.get(p))}]")
        for i in select:
            self.lb.selection_set(i)
        self.lb.config(state=old)
        tot = sum(self.track_dur.get(p) or 0 for p in self.tracks)
        self.lbl_tracks.config(text=(f"{len(self.tracks)} bài • tổng {fmt_dur(tot)}" if self.tracks
                                     else "Chưa có bài nào — bấm ‘Thêm bài...’ (chọn được nhiều file cùng lúc)."))

    def add_tracks(self):
        ps = filedialog.askopenfilenames(
            title="Chọn nhạc (có thể chọn nhiều bài)",
            filetypes=[("Âm thanh", "*.mp3 *.wav *.m4a *.aac *.flac *.ogg *.opus *.wma"), ("Tất cả", "*.*")])
        for p in ps:
            if p not in self.tracks:
                self.tracks.append(p)
                self.track_dur[p] = probe_duration(p)
        self._refresh_tracks()

    def remove_tracks(self):
        for i in sorted(self.lb.curselection(), reverse=True):
            self.tracks.pop(i)
        self._refresh_tracks()

    def clear_tracks(self):
        self.tracks.clear()
        self._refresh_tracks()

    def move_tracks(self, d):
        sel = list(self.lb.curselection())
        if not sel or (d < 0 and sel[0] == 0) or (d > 0 and sel[-1] == len(self.tracks) - 1):
            return
        for i in (sel if d < 0 else sel[::-1]):
            self.tracks[i], self.tracks[i + d] = self.tracks[i + d], self.tracks[i]
        self._refresh_tracks(select=[i + d for i in sel])

    # ------------------------------------------------------------ tiện ích
    def _log(self, s):
        head = s[:14]
        tag = "err" if "✗" in head else "ok" if "✔" in head else "warn" if s.startswith("!") else None
        self.log.config(state="normal")
        self.log.insert("end", s + "\n", (tag,) if tag else ())
        self.log.see("end")
        self.log.config(state="disabled")

    def go_background(self):
        """Thu nhỏ xuống thanh tác vụ. Render vẫn chạy full tốc độ; % tiến độ hiện trên tiêu đề cửa sổ."""
        self.iconify()
        if self.busy:
            self._log("⬇ Đang chạy ngầm — mở lại từ thanh tác vụ khi cần.")

    def _set_busy(self, busy):
        keep_awake(busy)
        if not busy:
            self.title("Render video từ YouTube")
        self.busy = busy
        self.btn_go.config(state="disabled" if busy else "normal")
        self.btn_prev.config(state="disabled" if busy else "normal")
        self.btn_stop.config(state="normal" if busy else "disabled")

    def pick_out(self):
        d = filedialog.askdirectory(initialdir=self.var_out.get())
        if d:
            self.var_out.set(d)

    # ------------------------------------------------------------ logo
    LG_W, LG_H = 288, 162       # khung xem trước tỉ lệ 16:9

    def pick_logo(self):
        p = filedialog.askopenfilename(title="Chọn logo", filetypes=[
            ("Ảnh", "*.png *.jpg *.jpeg *.webp *.bmp"), ("Tất cả", "*.*")])
        if p:
            self.var_logopath.set(p)
            self.var_logo.set(True)
            self._probe_logo()
            self._draw_logo()

    def _probe_logo(self):
        """Đọc tỉ lệ cao/rộng của logo để vẽ khung xem trước đúng hình dạng."""
        p = self.var_logopath.get()
        self.logo_aspect = 0.5
        if not (p and os.path.isfile(p) and FFPROBE):
            return
        try:
            r = subprocess.run([FFPROBE, "-v", "error", "-select_streams", "v:0", "-show_entries",
                                "stream=width,height", "-of", "csv=p=0", p], capture_output=True, text=True,
                               creationflags=NO_WIN, timeout=15)
            w, h = [int(x) for x in r.stdout.strip().split(",")[:2]]
            if w > 0 and h > 0:
                self.logo_aspect = h / w
        except Exception:  # noqa
            pass

    def _logo_geom(self):
        wp = self._num(self.sp_lgw, 15, 2, 80)
        lw = self.LG_W * wp / 100.0
        lh = min(float(self.LG_H), lw * self.logo_aspect)
        return lw, lh

    def _draw_logo(self):
        cv = self.cv_logo
        cv.delete("all")
        lw, lh = self._logo_geom()
        px = self._num(self.sp_lgx, 98, 0, 100)
        py = self._num(self.sp_lgy, 3, 0, 100)
        x = (self.LG_W - lw) * px / 100.0
        y = (self.LG_H - lh) * py / 100.0
        cv.create_rectangle(x, y, x + lw, y + lh, fill="#3b82f6", outline="#bfdbfe", width=1)
        cv.create_text(x + lw / 2, y + lh / 2, text="LOGO", fill="white", font=(self.fam, 8, "bold"))
        vw, vh = 1920, 1080
        rw = vw * self._num(self.sp_lgw, 15, 2, 80) / 100.0
        rh = rw * self.logo_aspect
        self.lbl_lgpx.config(text=f"≈ x={int((vw - rw) * px / 100)} px, y={int((vh - rh) * py / 100)} px "
                                  f"(nếu video 1920×1080)")

    def _logo_manual(self):
        self.cb_lgpos.set("Tùy chỉnh")
        self._draw_logo()

    def _logo_preset(self):
        v = LOGO_PRESETS.get(self.cb_lgpos.get())
        if v:
            self._set_spin(self.sp_lgx, v[0])
            self._set_spin(self.sp_lgy, v[1])
        self._draw_logo()

    def _logo_drag(self, ev):
        lw, lh = self._logo_geom()
        fx_ = (ev.x - lw / 2) / max(1.0, self.LG_W - lw) * 100.0
        fy_ = (ev.y - lh / 2) / max(1.0, self.LG_H - lh) * 100.0
        self._set_spin(self.sp_lgx, int(round(max(0, min(100, fx_)))))
        self._set_spin(self.sp_lgy, int(round(max(0, min(100, fy_)))))
        self.cb_lgpos.set("Tùy chỉnh")
        self._draw_logo()

    def pick_font(self):
        p = filedialog.askopenfilename(title="Chọn font", filetypes=[("Font", "*.ttf *.otf *.ttc"), ("Tất cả", "*.*")])
        if p:
            self.var_font.set(p)

    def pick_cookie_file(self):
        p = filedialog.askopenfilename(title="Chọn cookies.txt", filetypes=[("cookies.txt", "*.txt"), ("Tất cả", "*.*")])
        if p:
            self.var_cfile.set(p)
            self.lbl_cfile.config(text=os.path.basename(p))
            self.cb_cookie.set("Không dùng")

    def get_net(self):
        return dict(cookies=self.get_cookies(), proxy=self.ent_proxy.get().strip(),
                    fallback=self.var_fallback.get(), sleep=self._num(self.sp_sleep, 3, 0, 120))

    def _pip_task(self, button, title, args, after):
        button.config(state="disabled")
        self._log(f"⟳ {title}...")

        def work():
            try:
                rc, out = pip_run(args)
                tail = [l for l in out.splitlines() if l.strip()][-3:]
                if rc == 0:
                    self.q.put(("log", "✔ " + title + " xong. " + after()))
                else:
                    self.q.put(("log", f"✗ {title} lỗi: " + " | ".join(tail)))
            except Exception as e:  # noqa
                self.q.put(("log", f"✗ {title} lỗi: {e}"))
            self.q.put(("call", lambda: button.config(state="normal")))

        threading.Thread(target=work, daemon=True).start()

    def update_ytdlp(self):
        old = ytdlp_version()
        self._pip_task(self.btn_upd, "Cập nhật yt-dlp", ["install", "-U", "yt-dlp[default]"],
                       lambda: (f"{old} → {ytdlp_version()}. Hãy ĐÓNG và MỞ LẠI tool để dùng bản mới."
                                if ytdlp_version() != old else "Bạn đang dùng bản mới nhất."))

    def install_pot(self):
        self._pip_task(self.btn_pot, "Cài plugin PO Token", ["install", "-U", "bgutil-ytdlp-pot-provider"],
                       lambda: "Plugin cần thêm SERVER PO Token chạy ở 127.0.0.1:4416 mới có tác dụng; "
                               "bấm 'Kiểm tra' để xem. Mở lại tool sau khi cài.")

    def check_env(self):
        self._log("🔎 Kiểm tra môi trường...")

        def work():
            for line in env_report():
                self.q.put(("log", "   " + line))

        threading.Thread(target=work, daemon=True).start()

    def get_cookies(self):
        b = self.cb_cookie.get()
        f = self.var_cfile.get().strip()
        if b not in ("Tự động", "Không dùng"):
            return dict(browser=b, file=None, auto=False)
        if f:
            return dict(browser=None, file=f, auto=False)
        if b == "Tự động":
            lf = local_cookie_file()
            if lf:
                return dict(browser=None, file=lf, auto=False)
            return dict(browser=None, file=None, auto=True)
        return None

    def open_out(self):
        d = self.var_out.get()
        try:
            os.makedirs(d, exist_ok=True)
        except OSError as e:
            return messagebox.showerror("Không mở được thư mục", f"{d}\n\n{e}")
        self._open_path(d)

    @staticmethod
    def _open_path(p):
        if IS_WIN:
            os.startfile(p)  # noqa
        elif sys.platform == "darwin":
            subprocess.Popen(["open", p])
        else:
            subprocess.Popen(["xdg-open", p])

    @staticmethod
    def _num(widget, default, lo=None, hi=None):
        try:
            v = float(str(widget.get()).replace(",", "."))
        except ValueError:
            v = default
        if lo is not None:
            v = max(lo, v)
        if hi is not None:
            v = min(hi, v)
        return v

    # --- danh sách video
    def _set_row(self, iid, **kw):
        it = self.items.get(iid)
        if not it:
            return
        it.update(kw)
        if self.tv.exists(iid):
            for col in ("title", "status"):
                if col in kw:
                    self.tv.set(iid, col, kw[col])
            if "date" in kw:
                self.tv.set(iid, "date", fmt_date(kw["date"]))
            if "views" in kw:
                self.tv.set(iid, "views", fmt_views(kw["views"]))
            if "dur" in kw:
                self.tv.set(iid, "dur", fmt_dur(kw["dur"]))
            if "status" in kw:
                stt = str(kw["status"])
                self.tv.item(iid, tags=("ok",) if stt.startswith("✔") else ("err",) if stt.startswith("✗") else ())

    def add_items(self, pairs):
        """pairs: [(url, tên hoặc None[, dict(views, dur, date, order)])] -> số video thực sự được thêm (bỏ trùng).
        Video nào thiếu tên / ngày đăng / view / thời gian thì tự lấy bổ sung ở luồng nền."""
        have = {video_key(it["url"]) for it in self.items.values()}
        todo, added = [], 0
        for p in pairs:
            url, title = p[0], p[1]
            meta = (p[2] if len(p) > 2 else None) or {}
            k = video_key(url)
            if k in have:
                continue
            have.add(k)
            iid = str(self._row_seq)
            self._row_seq += 1
            it = dict(url=url, title=title or "(đang lấy tên...)", status="Chờ", views=meta.get("views"),
                      dur=meta.get("dur"), date=meta.get("date") or "",
                      order=meta.get("order", 1000000 + self._row_seq))
            self.items[iid] = it
            self.tv.insert("", "end", iid=iid, values=(it["title"], url, fmt_date(it["date"]),
                                                       fmt_views(it["views"]), fmt_dur(it["dur"]), "Chờ"))
            added += 1
            if not title or not it["date"] or it["views"] is None or not it["dur"]:
                todo.append((iid, url, bool(title)))
        if todo:
            net = self.get_net()

            def work():
                for n, (iid, url, has_title) in enumerate(todo):
                    kw = {}
                    if n:
                        time.sleep(0.4)           # lấy thông tin lần lượt, không dồn dập
                    m = fetch_meta(url, net)
                    if not has_title:
                        kw["title"] = fetch_title(url) or m.get("title") or url
                    for key in ("views", "dur", "date"):
                        if m.get(key) not in (None, "", 0):
                            kw[key] = m[key]
                    kw = {k: v for k, v in kw.items() if v is not None}
                    if kw:
                        self.q.put(("row", (iid, kw)))
                self.q.put(("call", self._resort))
            threading.Thread(target=work, daemon=True).start()
        return added

    def _sort_main(self, col, toggle=True):
        """Sắp xếp danh sách video theo cột (bấm lại để đảo chiều). Thứ tự này cũng là thứ tự render."""
        if toggle:
            if self.sort_col == col:
                self.sort_rev = not self.sort_rev
            else:
                self.sort_col, self.sort_rev = col, SORT_DEFAULT_DESC.get(col, False)
        ids = order_by([(i, self.items[i]) for i in self.tv.get_children() if i in self.items],
                       col, self.sort_rev)
        for pos, iid in enumerate(ids):
            self.tv.move(iid, "", pos)
        mark_heads(self.tv, self.tv_heads, self.sort_col, self.sort_rev)

    def _resort(self):
        if self.sort_col:
            self._sort_main(self.sort_col, toggle=False)

    def add_links_text(self, text):
        urls = re.findall(r"https?://[^\s,;]+", text)
        if not urls:
            return messagebox.showinfo("Thiếu link", "Không thấy link nào (phải bắt đầu bằng http).")
        videos = [u for u in urls if is_video_url(u)]
        others = [u for u in urls if not is_video_url(u)]
        if videos:
            n = self.add_items([(u, None) for u in videos])
            if n < len(videos):
                self._log(f"! Bỏ qua {len(videos) - n} video đã có trong danh sách.")
        if others:
            self._log("! Đây là link kênh/playlist, mở 'Quét kênh' để chọn video.")
            self.open_channel(others[0])

    def add_from_entry(self):
        text = self.ent_link.get()
        if text.strip():
            self.ent_link.delete(0, "end")
            self.add_links_text(text)

    def paste_links(self):
        try:
            text = self.clipboard_get()
        except tk.TclError:
            return messagebox.showinfo("Dán link", "Clipboard đang trống.")
        self.add_links_text(text)
        return "break"

    def remove_selected(self):
        for iid in self.tv.selection():
            self.items.pop(iid, None)
            self.tv.delete(iid)

    def clear_items(self):
        self.items.clear()
        self.tv.delete(*self.tv.get_children())

    def open_channel(self, url=""):
        ChannelDialog(self, url, self.add_items, self.get_net)

    def collect_options(self):
        cpu = os.cpu_count() or 4
        fx = {k: v.get() for k, v in self.fx.items()}
        fx.update(fade_sec=self._num(self.sp_fade, 1.0, 0.1, 5), zoom_pct=self._num(self.sp_zoom, 10, 1, 50))
        mq = None
        text = self.ent_mq.get().strip()
        if self.var_mq.get() and text:
            mq = dict(text=text, size_pct=self._num(self.sp_mqsize, 5, 2, 15), secs=self._num(self.sp_mqsec, 10, 2, 60),
                      color=MARQUEE_COLORS[self.cb_mqcol.get()], box=self.var_mqbox.get(),
                      font=self.var_font.get().strip())
        music = None
        if self.var_music.get() and self.tracks:
            music = dict(tracks=list(self.tracks),
                         pct=self._num(self.sp_mpct, 70, 0, 100),
                         vol=self._num(self.sp_mvol, 100, 0, 200) / 100.0,
                         fade=self._num(self.sp_mfade, 2.0, 0, 15),
                         shuffle=self.var_mshuf.get())
        effects = [k for k, _ in OVERLAY_FX if self.fxo[k].get()]
        overlay = dict(effects=effects, density=FX_DENSITY.get(self.cb_fxden.get(), 1.0),
                       speed=FX_SPEED.get(self.cb_fxspd.get(), 1.0), sub_text=self.ent_sub.get().strip()) \
            if effects else None
        logo = None
        if self.var_logo.get() and self.var_logopath.get().strip():
            logo = dict(path=self.var_logopath.get().strip(), width_pct=self._num(self.sp_lgw, 15, 2, 80),
                        opacity=self._num(self.sp_lgop, 100, 5, 100),
                        x_pct=self._num(self.sp_lgx, 98, 0, 100), y_pct=self._num(self.sp_lgy, 3, 0, 100))
        vw = int(self._num(self.sp_vw, 2, 1, 4))
        sw = int(self._num(self.sp_sw, 4, 1, 8))
        return {
            "overlay": overlay, "logo": logo, "hw": self.var_hw.get(), "font": self.var_font.get().strip(),
            "start_min": max(0.0, parse_minutes(self.ent_start.get(), 0.0)),
            "head_min": self._num(self.sp_head, 5, 0, 600),
            "no_stills": self.var_nostills.get(),
            "interval_sec": self._num(self.sp_int, 10, 0.5, 3600),
            "fx": fx, "marquee": mq, "music": music,
            "preset": self.PRESET[self.cb_preset.get()], "crf": self.CRF[self.cb_crf.get()],
            "video_workers": vw, "seg_workers": sw,
            "threads_still": max(1, cpu // (vw * sw)), "threads_head": max(2, cpu // vw),
        }

    def _check_ready(self, o):
        if not (FFMPEG and FFPROBE):
            messagebox.showwarning("Thiếu ffmpeg", "Cần ffmpeg và ffprobe. Bấm 'Cài ffmpeg tự động' hoặc chép "
                                                   "ffmpeg.exe + ffprobe.exe cạnh file này.")
            return False
        if o["marquee"] and not os.path.isfile(o["marquee"]["font"]):
            messagebox.showwarning("Thiếu font", "Chữ chạy cần 1 file font .ttf có tiếng Việt. "
                                                 "Bấm 'Chọn...' ở mục Font.")
            return False
        if self.var_logo.get() and not os.path.isfile(self.var_logopath.get().strip()):
            messagebox.showwarning("Chưa có logo", "Bạn đã bật chèn logo nhưng chưa chọn file ảnh hợp lệ.\n"
                                                   "Vào tab 'Logo' bấm 'Chọn...' (hoặc bỏ tick để không chèn).")
            return False
        if self.var_music.get():
            if not self.tracks:
                messagebox.showwarning("Chưa có nhạc", "Bạn đã bật chèn nhạc nhưng chưa thêm bài nào.\n"
                                                       "Vào tab 'Chèn nhạc' bấm 'Thêm bài...' "
                                                       "(hoặc bỏ tick để không chèn nhạc).")
                return False
            miss = [os.path.basename(p) for p in self.tracks if not os.path.isfile(p)]
            if miss:
                messagebox.showwarning("Không thấy file nhạc", "Các file này không còn tồn tại:\n" + "\n".join(miss))
                return False
        return True

    # ------------------------------------------------------------ quản lý renderer (đa luồng)
    def _new_renderer(self, setp):
        r = Renderer(lambda s: self.q.put(("log", s)), setp, self.stop_flag.is_set)
        with self.rlock:
            self.renderers.add(r)
        return r

    def _drop_renderer(self, r):
        with self.rlock:
            self.renderers.discard(r)

    def _kill_all(self):
        with self.rlock:
            rs = list(self.renderers)
        for r in rs:
            r.kill()

    # ------------------------------------------------------------ chạy
    def start(self):
        if self.busy:
            return
        ids = list(self.tv.get_children())
        if not ids:
            return messagebox.showinfo("Thiếu video", "Thêm ít nhất 1 video: dán link hoặc bấm 'Quét kênh / playlist'.")
        o = self.collect_options()
        self._save_settings()
        if not self._check_ready(o):
            return
        outdir = self.var_out.get().strip()
        try:
            os.makedirs(outdir, exist_ok=True)
            if not os.access(outdir, os.W_OK):
                raise PermissionError("Không có quyền ghi vào thư mục này.")
        except (OSError, ValueError) as e:
            return messagebox.showerror("Không dùng được thư mục lưu",
                                        f"{outdir}\n\n{e}\n\nHãy bấm 'Chọn...' để chọn thư mục khác.")
        o["tmp_parent"] = outdir
        qh = self.QUALITY_SRC[self.cb_src.get()]
        keep = self.var_keep.get()
        net = self.get_net()
        urls = [self.items[i]["url"] for i in ids]
        n = len(urls)

        self.stop_flag.clear()
        self._set_busy(True)
        self.pb["value"] = 0
        for iid in ids:
            self._set_row(iid, status="Chờ")
        prog = [0.0] * n
        lastp = {}
        plock = threading.Lock()
        self._log(f"▶ Bắt đầu {n} video • {min(o['video_workers'], n)} video song song • "
                  f"từ phút {o['start_min']:g}")

        def row(i, **kw):
            self.q.put(("row", (ids[i], kw)))

        def setp(i, p, text):
            p = max(0.0, min(1.0, p))
            with plock:
                prog[i] = p
                total = sum(prog) / n * 100
            self.q.put(("progress", (total, f"[{i + 1}/{n}] {text}")))
            pct = int(p * 100)
            if lastp.get(i) != pct:
                lastp[i] = pct
                row(i, status=f"{pct}%")

        def run_one(i, url):
            if self.stop_flag.is_set():
                row(i, status="Đã dừng")
                return False
            tag = f"[{i + 1}/{n}] "
            if i > 0 and net["sleep"] > 0:  # nghỉ ngẫu nhiên giữa các video cho giống người dùng thật
                row(i, status="Nghỉ...")
                if self.stop_flag.wait(random.uniform(net["sleep"], net["sleep"] * 1.6)):
                    row(i, status="Đã dừng")
                    return False
            tmp = tempfile.mkdtemp(prefix="_dl_", dir=outdir)
            out, ok, rend, status = None, False, None, "Đã dừng"

            def hook(d):
                if self.stop_flag.is_set():
                    raise Cancelled()
                if d["status"] == "downloading":
                    tot = d.get("total_bytes") or d.get("total_bytes_estimate") or 0
                    if tot:
                        pct = d.get("downloaded_bytes", 0) * 100 / tot
                        setp(i, 0.15 * pct / 100, f"Đang tải video từ YouTube... {pct:.0f}%")

            try:
                setp(i, 0, "Đang tải video từ YouTube...")
                with DL_SEM:
                    src, title = download_auto(url, tmp, qh, hook, lambda s: self.q.put(("log", s)), net=net)
                if self.stop_flag.is_set():
                    raise Cancel()
                row(i, title=title)
                out = reserve_path(outdir, safe_name(title) + " - render")
                self.q.put(("log", f"{tag}Đã tải: {title}"))
                rend = self._new_renderer(lambda p, t: setp(i, 0.15 + 0.85 * p, t))
                rend.render(src, out, o)
                if keep:
                    shutil.move(src, os.path.join(outdir, safe_name(title) + " - nguon" + os.path.splitext(src)[1]))
                ok, status = True, "✔ Xong"
                self.q.put(("log", f"✔ {tag}Xong: {out}"))
            except (Cancel, Cancelled):
                pass
            except Exception as e:  # noqa
                status = "✗ Lỗi"
                self.q.put(("log", f"✗ {tag}Lỗi: {friendly(e)}"))
            finally:
                if rend:
                    self._drop_renderer(rend)
                shutil.rmtree(tmp, ignore_errors=True)
                if not ok and out and os.path.exists(out):
                    try:
                        os.remove(out)  # bỏ file giữ chỗ / file dở dang
                    except OSError:
                        pass
                row(i, status=status)
            return ok

        def work():
            with ThreadPoolExecutor(max_workers=min(o["video_workers"], n)) as ex:
                results = list(ex.map(lambda a: run_one(*a), enumerate(urls)))
            ok = sum(1 for r in results if r)
            if self.stop_flag.is_set():
                msg = "Đã dừng."
            else:
                msg = f"Xong {ok}/{n} video" + (" ✔" if ok == n else " (có lỗi, xem nhật ký bên dưới)")
            self.q.put(("done", (msg, ok == n)))

        threading.Thread(target=work, daemon=True).start()

    def stop(self):
        self.stop_flag.set()
        self._kill_all()
        self.lbl.config(text="Đang dừng...")

    # ------------------------------------------------------------ xem trước
    def _clear_preview(self):
        if self.preview_dir:
            shutil.rmtree(self.preview_dir, ignore_errors=True)
            self.preview_dir = None

    def preview(self):
        if self.busy:
            return
        ids = list(self.tv.get_children())
        if not ids:
            return messagebox.showinfo("Thiếu video", "Thêm ít nhất 1 video để xem trước.")
        sel = [i for i in self.tv.selection() if i in self.items]
        iid = sel[0] if sel else ids[0]   # ưu tiên dòng đang chọn
        url, vtitle = self.items[iid]["url"], self.items[iid]["title"]
        o = self.collect_options()
        self._save_settings()
        if not self._check_ready(o):
            return
        net = self.get_net()
        start = o["start_min"] * 60.0
        cpu = os.cpu_count() or 4
        # bản xem trước: mỗi ảnh tối đa 8 giây, đoạn giữ nguyên = 8 giây, nhạc cuối tối đa 10 giây
        # (không cắt thêm vì đã tải đúng từ mốc bắt đầu)
        po = dict(o, start_min=0.0, head_min=PREVIEW_HEAD / 60.0,
                  interval_sec=min(o["interval_sec"], PREVIEW_UNIT),
                  preset="ultrafast", crf=28, video_workers=1, threads_still=max(1, cpu // o["seg_workers"]),
                  threads_head=max(2, cpu // 2))
        if o["music"]:
            po["music"] = dict(o["music"], max_sec=PREVIEW_MUSIC)
        self._clear_preview()
        self.preview_dir = tempfile.mkdtemp(prefix="_preview_")
        po["tmp_parent"] = self.preview_dir
        pdir = self.preview_dir

        self.stop_flag.clear()
        self._set_busy(True)
        self.pb["value"] = 0
        self._log(f"👁 Xem trước «{vtitle}»: tải {PREVIEW_LEN}s từ phút {start / 60:.2f} (360p) rồi render thử...")

        def setp(p, text):
            self.q.put(("progress", (p * 100, "Xem trước: " + text)))

        def hook(d):
            if self.stop_flag.is_set():
                raise Cancelled()
            if d["status"] == "downloading":
                tot = d.get("total_bytes") or d.get("total_bytes_estimate") or 0
                if tot:
                    setp(0.3 * d.get("downloaded_bytes", 0) / tot, "đang tải đoạn mẫu...")
                else:
                    el = int(d.get("elapsed") or 0)
                    setp(0.1, f"đang tải đoạn mẫu... {el}s" if el else "đang tải đoạn mẫu...")
            elif d["status"] == "finished":
                setp(0.3, "đã tải xong, đang xử lý...")

        def work():
            rend, ok, msg = None, False, "Đã dừng."
            try:
                dl = os.path.join(pdir, "dl")
                os.makedirs(dl)
                setp(0, "đang tải đoạn mẫu...")
                with DL_SEM:
                    src, _ = download_auto(url, dl, 360, hook, lambda s: self.q.put(("log", s)),
                                           section=(start, start + PREVIEW_LEN), net=net)
                if self.stop_flag.is_set():
                    raise Cancel()
                out = os.path.join(pdir, "preview.mp4")
                rend = self._new_renderer(lambda p, t: setp(0.3 + 0.7 * p, t))
                setp(0.3, "đang chuẩn hóa đoạn mẫu...")
                try:   # đoạn tải theo keyframe hay lỗi timestamp -> chuyển thành mp4 sạch (rất nhanh, 360p)
                    src = rend.normalize_clip(src, os.path.join(pdir, "clip.mp4"), PREVIEW_LEN + 5)
                except Cancel:
                    raise
                except Exception as e:  # noqa
                    self.q.put(("log", f"! Không chuẩn hóa được đoạn mẫu, dùng nguyên bản ({friendly(e)[:120]})"))
                rend.render(src, out, po)
                ok, msg = True, "Xem trước xong ✔ (đang mở trình phát)"
                self.q.put(("open", out))
            except (Cancel, Cancelled):
                pass
            except Exception as e:  # noqa
                msg = "Xem trước lỗi"
                self.q.put(("log", f"✗ Xem trước lỗi: {friendly(e)}"))
            finally:
                if rend:
                    self._drop_renderer(rend)
                self.q.put(("done", (msg, ok)))

        threading.Thread(target=work, daemon=True).start()

    # ------------------------------------------------------------ cài ffmpeg
    def install_ffmpeg(self):
        if not IS_WIN:
            return messagebox.showinfo("Cài ffmpeg", "Mac: chạy  brew install ffmpeg\nLinux: chạy  sudo apt install ffmpeg")
        if not messagebox.askyesno("Cài ffmpeg", "Tool sẽ tải ffmpeg (khoảng 200 MB) về thư mục 'ffmpeg' cạnh file "
                                                 "này. Chỉ cần làm 1 lần. Tiếp tục?"):
            return
        self.btn_ff.config(state="disabled")

        def work():
            try:
                here = os.path.dirname(os.path.abspath(__file__))
                dest = os.path.join(here, "ffmpeg", "bin")
                os.makedirs(dest, exist_ok=True)
                zpath = os.path.join(here, "ffmpeg", "ffmpeg.zip")
                req = urllib.request.Request(FFMPEG_URL, headers={"User-Agent": "Mozilla/5.0"})
                with urllib.request.urlopen(req, timeout=60) as r, open(zpath, "wb") as f:
                    total = int(r.headers.get("Content-Length") or 0)
                    done, last = 0, -1
                    while True:
                        chunk = r.read(1 << 20)
                        if not chunk:
                            break
                        f.write(chunk)
                        done += len(chunk)
                        if total and int(done * 100 / total) != last:
                            last = int(done * 100 / total)
                            self.q.put(("status", f"Đang tải ffmpeg... {last}%"))
                with zipfile.ZipFile(zpath) as z:
                    for name in z.namelist():
                        base = os.path.basename(name)
                        if base in ("ffmpeg.exe", "ffprobe.exe") and "/bin/" in name:
                            with z.open(name) as src, open(os.path.join(dest, base), "wb") as out:
                                shutil.copyfileobj(src, out)
                os.remove(zpath)
                self.q.put(("ffmpeg_ok", None))
            except Exception as e:  # noqa
                self.q.put(("ffmpeg_err", str(e)))

        threading.Thread(target=work, daemon=True).start()

    def _poll(self):
        global FFMPEG, FFPROBE
        try:
            while True:
                kind, data = self.q.get_nowait()
                if kind == "log":
                    self._log(data)
                elif kind == "progress":
                    self.pb["value"] = data[0]
                    self.lbl.config(text=data[1])
                    if self.busy:
                        self.title(f"{data[0]:.0f}% • Render video từ YouTube")
                elif kind == "status":
                    self.lbl.config(text=data)
                elif kind == "call":
                    data()
                elif kind == "row":
                    self._set_row(data[0], **data[1])
                elif kind == "open":
                    try:
                        self._open_path(data)
                    except Exception as e:  # noqa
                        self._log(f"! Không mở được trình phát, mở thủ công file: {data} ({e})")
                elif kind == "done":
                    self.lbl.config(text=data[0])
                    if data[1]:
                        self.pb["value"] = 100
                    self._set_busy(False)
                    if self.state() == "iconic":      # đang chạy ngầm -> báo cho người dùng biết đã xong
                        self.title("✔ " + data[0])
                        flash_window(self)
                        try:
                            self.bell()
                        except Exception:  # noqa
                            pass
                elif kind == "ffmpeg_ok":
                    FFMPEG, FFPROBE = find_bin("ffmpeg"), find_bin("ffprobe")
                    if FFMPEG and FFPROBE:
                        self.btn_ff.pack_forget()
                        self.lbl.config(text="Sẵn sàng")
                        self._log("✔ Đã cài ffmpeg xong.")
                    else:
                        self.btn_ff.config(state="normal")
                        self._log("✗ Giải nén xong nhưng không tìm thấy ffmpeg.exe.")
                elif kind == "ffmpeg_err":
                    self.btn_ff.config(state="normal")
                    self.lbl.config(text="Sẵn sàng")
                    self._log(f"✗ Không tải được ffmpeg: {data}")
        except queue.Empty:
            pass
        self.after(100, self._poll)


if __name__ == "__main__":
    App().mainloop()
