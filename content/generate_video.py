#!/usr/bin/env python3
"""High-volume daily social media VIDEO + PHOTO generator with 4 creative styles.

Styles:
  aurora    - Glowing multi-orb mesh, tilted depth frame, quote mark, step dots
  editorial - Warm magazine poster, dot-grid, giant issue numeral, highlighter, sticker CTA
  cyber     - Obsidian HUD grid, skewed neon badge, hard-shadow frame, REC timer, equalizer
  spotlight - Dramatic radial studio spotlight, rotating dashed ring, serif cinema typography
  rotate    - Cycles automatically across all 4 styles daily / across batches

Modes:
  both | video | photo (photo mode does NOT require FFmpeg)
"""

from __future__ import annotations

import argparse
import array
import concurrent.futures
import hashlib
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
import wave
from datetime import datetime, timezone
from pathlib import Path

from PIL import Image, ImageDraw, ImageFilter, ImageFont, ImageOps

ROOT = Path(__file__).resolve().parent
CONFIG_PATH = ROOT / "config.json"
POSTS_PATH = ROOT / "content" / "posts.json"
CUSTOM_MUSIC_PATH = ROOT / "assets" / "music.mp3"
DEFAULT_BG_CANDIDATES = [
    ROOT / "assets" / "background.jpg",
    ROOT / "assets" / "background.jpeg",
    ROOT / "assets" / "background.png",
    ROOT / "assets" / "background.webp",
]
DEFAULT_OUTPUT_DIR = ROOT / "output"

FORMATS = {
    "vertical": (1080, 1920),
    "portrait": (1080, 1350),
    "square": (1080, 1080),
    "landscape": (1920, 1080),
}

STYLES = ("aurora", "editorial", "cyber", "spotlight")
VALID_MODES = {"both", "video", "photo"}
VALID_PHOTO_EXTS = {"png", "jpg"}
VALID_PRESETS = {"ultrafast", "superfast", "veryfast", "faster", "fast", "medium", "slow"}

COMPLEMENTARY_ACCENTS = {
    "#6366F1": "#EC4899",
    "#10B981": "#0EA5E9",
    "#0EA5E9": "#8B5CF6",
    "#F59E0B": "#EF4444",
    "#EC4899": "#F59E0B",
    "#8B5CF6": "#06B6D4",
    "#14B8A6": "#6366F1",
}

BOLD_FONT_CANDIDATES = [
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
    "/System/Library/Fonts/Helvetica.ttc",
    "C:/Windows/Fonts/arialbd.ttf",
]

REGULAR_FONT_CANDIDATES = [
    "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
    "/System/Library/Fonts/Helvetica.ttc",
    "C:/Windows/Fonts/arial.ttf",
]

SERIF_BOLD_CANDIDATES = [
    "/usr/share/fonts/truetype/dejavu/DejaVuSerif-Bold.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSerif-Bold.ttf",
    *BOLD_FONT_CANDIDATES,
]

SERIF_REG_CANDIDATES = [
    "/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSerif-Regular.ttf",
    *REGULAR_FONT_CANDIDATES,
]

MONO_BOLD_CANDIDATES = [
    "/usr/share/fonts/truetype/dejavu/DejaVuSansMono-Bold.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationMono-Bold.ttf",
    *BOLD_FONT_CANDIDATES,
]

CTRL_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]")
LUT_SIZE = 4096
SIN_LUT = [math.sin(2.0 * math.pi * i / LUT_SIZE) for i in range(LUT_SIZE)]


def load_json(path: Path) -> dict | list:
    with path.open("r", encoding="utf-8") as f:
        return json.load(f)


def atomic_write_text(path: Path, content: str) -> None:
    tmp_path = path.parent / f".tmp_{path.name}"
    try:
        tmp_path.write_text(content, encoding="utf-8")
        tmp_path.replace(path)
    except Exception:
        tmp_path.unlink(missing_ok=True)
        raise


def find_font_path(candidates: list[str]) -> str | None:
    for candidate in candidates:
        if Path(candidate).is_file():
            return candidate
    return None


def load_font(font_path: str | None, size: int) -> ImageFont.FreeTypeFont | ImageFont.ImageFont:
    if font_path:
        return ImageFont.truetype(font_path, max(8, int(size)))
    return ImageFont.load_default()


def normalize_hex_color(color: object, default: str = "#6366F1") -> str:
    if not isinstance(color, str):
        return default
    value = color.strip().lstrip("#")
    if len(value) == 3 and all(c in "0123456789abcdefABCDEF" for c in value):
        value = "".join(c * 2 for c in value)
    if len(value) != 6 or not all(c in "0123456789abcdefABCDEF" for c in value):
        return default
    return f"#{value.upper()}"


def hex_to_rgb(color: object) -> tuple[int, int, int]:
    norm = normalize_hex_color(color).lstrip("#")
    return (int(norm[0:2], 16), int(norm[2:4], 16), int(norm[4:6], 16))


def relative_luminance(rgb: tuple[int, int, int]) -> float:
    return 0.2126 * rgb[0] + 0.7152 * rgb[1] + 0.0722 * rgb[2]


def contrast_text_rgba(bg_rgb: tuple[int, int, int]) -> tuple[int, int, int, int]:
    return (15, 23, 42, 255) if relative_luminance(bg_rgb) > 175.0 else (255, 255, 255, 255)


def clean_text(value: object, max_len: int, fallback: str = "") -> str:
    if value is None:
        return fallback
    text = str(value).replace("\r\n", "\n").replace("\r", "\n")
    text = CTRL_RE.sub("", text).strip()
    if not text:
        return fallback
    if len(text) > max_len:
        text = text[: max_len - 1].rstrip() + "…"
    return text


def sanitize_post(raw: object, fallback_cta: str = "Save for tomorrow & follow daily") -> dict:
    if not isinstance(raw, dict):
        raise ValueError("Post entry must be a JSON object.")
    accent = normalize_hex_color(raw.get("accent"), "#6366F1")
    default_a2 = COMPLEMENTARY_ACCENTS.get(accent, "#EC4899")
    accent2 = normalize_hex_color(raw.get("accent2"), default_a2)
    return {
        "category": clean_text(raw.get("category"), 32, "DAILY TIP").upper(),
        "hook": clean_text(raw.get("hook"), 240, "Small daily steps create big results."),
        "body": clean_text(raw.get("body"), 800, "Stay consistent today and focus on one meaningful win."),
        "cta": clean_text(raw.get("cta"), 240, fallback_cta),
        "hashtags": clean_text(raw.get("hashtags"), 400, "#DailyTips #Reels #Shorts"),
        "accent": accent,
        "accent2": accent2,
        "image": clean_text(raw.get("image"), 240, ""),
    }


def normalize_config(raw: object) -> dict:
    if not isinstance(raw, dict):
        raise ValueError("config.json must be a JSON object.")
    mode = str(raw.get("mode", "both")).strip().lower()
    if mode not in VALID_MODES:
        mode = "both"

    style = str(raw.get("style", "rotate")).strip().lower()
    if style != "rotate" and style not in STYLES:
        style = "rotate"

    fmt = str(raw.get("format", "vertical")).strip().lower()
    if fmt not in FORMATS:
        fmt = "vertical"

    photo_fmt = str(raw.get("photo_format", "portrait")).strip().lower()
    if photo_fmt not in FORMATS:
        photo_fmt = "portrait"

    photo_ext = str(raw.get("photo_file_format", "png")).strip().lower().lstrip(".")
    if photo_ext == "jpeg":
        photo_ext = "jpg"
    if photo_ext not in VALID_PHOTO_EXTS:
        photo_ext = "png"

    preset = str(raw.get("preset", "veryfast")).strip().lower()
    if preset not in VALID_PRESETS:
        preset = "veryfast"

    try:
        fps = int(raw.get("fps", 30))
    except (TypeError, ValueError):
        fps = 30
    fps = max(1, min(60, fps))

    try:
        duration = float(raw.get("duration_seconds", 12))
    except (TypeError, ValueError):
        duration = 12.0
    duration = max(2.0, min(180.0, duration))

    try:
        crf = int(raw.get("crf", 22))
    except (TypeError, ValueError):
        crf = 22
    crf = max(16, min(32, crf))

    return {
        "brand_name": clean_text(raw.get("brand_name"), 48, "@YourBrand"),
        "niche": clean_text(raw.get("niche"), 200, "daily productivity tips"),
        "mode": mode,
        "style": style,
        "format": fmt,
        "photo_format": photo_fmt,
        "photo_file_format": photo_ext,
        "fps": fps,
        "duration_seconds": duration,
        "preset": preset,
        "crf": crf,
        "enable_ambient_music": bool(raw.get("enable_ambient_music", True)),
        "gemini_model": clean_text(raw.get("gemini_model"), 80, "gemini-2.5-flash"),
        "cta_default": clean_text(raw.get("cta_default"), 160, "Save for tomorrow & follow daily"),
    }


def resolve_style(style_setting: str, ordinal_or_idx: int) -> str:
    s = style_setting.strip().lower()
    if s in STYLES:
        return s
    return STYLES[ordinal_or_idx % len(STYLES)]


def lerp(a: float, b: float, t: float) -> float:
    return a + (b - a) * t


def lerp_rgb(c1: tuple[int, int, int], c2: tuple[int, int, int], t: float) -> tuple[int, int, int]:
    t = max(0.0, min(1.0, t))
    return (int(lerp(c1[0], c2[0], t)), int(lerp(c1[1], c2[1], t)), int(lerp(c1[2], c2[2], t)))


def clamp01(value: float) -> float:
    return max(0.0, min(1.0, value))


def ease_out_cubic(t: float) -> float:
    t = clamp01(t)
    return 1.0 - (1.0 - t) ** 3


def scene_alpha(t: float, start: float, end: float, fade: float) -> float:
    if t < start or t > end:
        return 0.0
    if fade <= 0.0:
        return 1.0
    fade_in = clamp01((t - start) / fade) if start > 0.0 else 1.0
    fade_out = clamp01((end - t) / fade)
    return min(fade_in, fade_out)


def resolve_background_photo(post: dict) -> Path | None:
    root_resolved = ROOT.resolve()
    rel = str(post.get("image", "")).strip()
    if rel:
        try:
            candidate = (ROOT / rel).resolve()
            if not candidate.is_relative_to(root_resolved):
                print(f"[warn] Blocked image path outside repo root: {rel}", file=sys.stderr)
            elif candidate.is_file():
                return candidate
            else:
                print(f"[warn] Requested image not found: {rel}", file=sys.stderr)
        except (OSError, ValueError):
            print(f"[warn] Invalid image path: {rel}", file=sys.stderr)
    for default_path in DEFAULT_BG_CANDIDATES:
        if default_path.is_file():
            return default_path
    return None


def load_background_photo(
    path: Path | None,
    width: int,
    height: int,
    accent: tuple[int, int, int],
) -> Image.Image | None:
    if path is None or not path.is_file() or path.stat().st_size == 0:
        return None
    try:
        with Image.open(path) as img:
            try:
                img.draft("RGB", (width, height))
            except Exception:
                pass
            rgb = ImageOps.exif_transpose(img).convert("RGB")
            fitted = ImageOps.fit(rgb, (width, height), method=Image.Resampling.BICUBIC)
        scrim = Image.new("RGB", (width, height), lerp_rgb((8, 12, 24), accent, 0.14))
        return Image.blend(fitted, scrim, 0.58)
    except Exception as exc:
        print(f"[warn] Ignoring unreadable background image {path.name}: {exc}", file=sys.stderr)
        return None


def fetch_gemini_post(config: dict, today_str: str) -> dict | None:
    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if not api_key:
        return None

    model = config["gemini_model"]
    niche = config["niche"]
    url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"

    prompt = (
        f"Create one engaging social media post for date {today_str} "
        f"about: {niche}. Respond strictly as a JSON object with keys: "
        f"category (1-2 uppercase words), hook (max 11 words), body (max 24 words), "
        f"cta (max 6 words), hashtags (5 space-separated hashtags), "
        f"accent (hex color), accent2 (complementary hex color). No markdown fences."
    )

    payload = json.dumps(
        {
            "contents": [{"parts": [{"text": prompt}]}],
            "generationConfig": {"responseMimeType": "application/json"},
        }
    ).encode("utf-8")

    req = urllib.request.Request(
        url,
        data=payload,
        headers={"Content-Type": "application/json", "x-goog-api-key": api_key},
        method="POST",
    )

    for attempt in range(2):
        try:
            with urllib.request.urlopen(req, timeout=25) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            text = data["candidates"][0]["content"]["parts"][0]["text"].strip()
            if text.startswith("```"):
                text = text.strip("`").removeprefix("json").strip()
            raw_post = json.loads(text)
            if not isinstance(raw_post, dict):
                raise ValueError("Gemini response JSON is not an object.")
            if not {"category", "hook", "body", "cta", "hashtags"}.issubset(raw_post.keys()):
                raise ValueError("Gemini response missing required keys.")
            return sanitize_post(raw_post, config["cta_default"])
        except urllib.error.HTTPError as exc:
            if exc.code in (429, 500, 502, 503, 504) and attempt == 0:
                time.sleep(2.0)
                continue
            print(f"[warn] Gemini HTTP {exc.code}; falling back to posts.json", file=sys.stderr)
            break
        except (urllib.error.URLError, KeyError, IndexError, ValueError, TimeoutError) as exc:
            print(f"[warn] Gemini fallback to content/posts.json: {type(exc).__name__}", file=sys.stderr)
            break
    return None


def load_posts(posts_path: Path, fallback_cta: str) -> list[dict]:
    raw = load_json(posts_path)
    if not isinstance(raw, list) or not raw:
        raise ValueError(f"{posts_path} must contain a non-empty JSON array.")
    return [sanitize_post(item, fallback_cta) for item in raw]


def _hard_break_word(draw: ImageDraw.ImageDraw, word: str, font: ImageFont.ImageFont, max_width: int) -> list[str]:
    if draw.textlength(word, font=font) <= max_width:
        return [word]
    chunks: list[str] = []
    remaining = word
    while remaining:
        lo, hi = 1, len(remaining)
        best = 1
        while lo <= hi:
            mid = (lo + hi) // 2
            if draw.textlength(remaining[:mid], font=font) <= max_width:
                best = mid
                lo = mid + 1
            else:
                hi = mid - 1
        chunks.append(remaining[:best])
        remaining = remaining[best:]
    return chunks


def wrap_text(draw: ImageDraw.ImageDraw, text: str, font: ImageFont.ImageFont, max_width: int) -> list[str]:
    lines: list[str] = []
    for paragraph in text.split("\n"):
        words = paragraph.split()
        if not words:
            if lines:
                lines.append("")
            continue
        current = ""
        for word in words:
            for piece in _hard_break_word(draw, word, font, max_width):
                candidate = piece if not current else f"{current} {piece}"
                if draw.textlength(candidate, font=font) <= max_width:
                    current = candidate
                else:
                    if current:
                        lines.append(current)
                    current = piece
        if current:
            lines.append(current)
    return lines


def fit_text_block(
    draw: ImageDraw.ImageDraw,
    text: str,
    font_path: str | None,
    max_size: int,
    min_size: int,
    max_width: int,
    max_height: int,
    line_spacing_ratio: float = 1.22,
) -> tuple[ImageFont.ImageFont, list[str], int]:
    if not text.strip():
        return load_font(font_path, min_size), [], int(min_size * line_spacing_ratio)
    for size in range(max_size, min_size - 1, -4):
        font = load_font(font_path, size)
        lines = wrap_text(draw, text, font, max_width)
        line_h = int(size * line_spacing_ratio)
        total_h = len(lines) * line_h
        max_lw = max((draw.textlength(line, font=font) for line in lines if line), default=0.0)
        if total_h <= max_height and max_lw <= max_width:
            return font, lines, line_h
    font = load_font(font_path, min_size)
    lines = wrap_text(draw, text, font, max_width)
    return font, lines, int(min_size * line_spacing_ratio)


def draw_star(draw: ImageDraw.ImageDraw, cx: int, cy: int, outer_r: int, fill: tuple[int, int, int, int]) -> None:
    inner_r = max(2, int(outer_r * 0.28))
    pts = []
    for i in range(8):
        angle = i * (math.pi / 4.0) - math.pi / 2.0
        r = outer_r if i % 2 == 0 else inner_r
        pts.append((cx + math.cos(angle) * r, cy + math.sin(angle) * r))
    draw.polygon(pts, fill=fill)


def paste_vertical_label(
    canvas: Image.Image,
    text: str,
    font: ImageFont.ImageFont,
    fill: tuple[int, int, int, int],
    right_x: int,
    bottom_y: int,
) -> None:
    dummy = Image.new("RGBA", (16, 16))
    dd = ImageDraw.Draw(dummy)
    bbox = dd.textbbox((0, 0), text, font=font)
    tw, th = bbox[2] - bbox[0] + 8, bbox[3] - bbox[1] + 8
    strip = Image.new("RGBA", (tw, th), (0, 0, 0, 0))
    sd = ImageDraw.Draw(strip)
    sd.text((4 - bbox[0], 4 - bbox[1]), text, font=font, fill=fill)
    rot = strip.rotate(90, expand=True)
    canvas.paste(rot, (right_x - rot.width, bottom_y - rot.height), rot)


def make_aurora_keyframe(
    width: int,
    height: int,
    accent: tuple[int, int, int],
    accent2: tuple[int, int, int],
    phase: float,
) -> Image.Image:
    sw, sh = 128, 128
    base = Image.new("RGB", (sw, sh), (7, 11, 22))
    draw = ImageDraw.Draw(base)
    dx = int(math.sin(phase * math.pi * 2.0) * 14)
    dy = int(math.cos(phase * math.pi * 2.0) * 12)
    draw.ellipse((-36 + dx, -30 + dy, 88 + dx, 76 + dy), fill=accent)
    draw.ellipse((42 - dx, 54 - dy, 166 - dx, 162 - dy), fill=accent2)
    draw.ellipse((28 + dy, 34 - dx, 100 + dy, 96 - dx), fill=lerp_rgb(accent, (255, 255, 255), 0.35))
    blurred = base.filter(ImageFilter.GaussianBlur(radius=22))
    return blurred.resize((width, height), Image.Resampling.BICUBIC)


def make_spotlight_bg(width: int, height: int, accent: tuple[int, int, int]) -> Image.Image:
    sw, sh = 64, 64
    img = Image.new("RGB", (sw, sh))
    px = img.load()
    cx, cy = sw * 0.5, sh * 0.42
    max_d = math.hypot(sw * 0.65, sh * 0.65)
    core = lerp_rgb((18, 18, 22), accent, 0.32)
    edge = (9, 9, 11)
    for y in range(sh):
        for x in range(sw):
            d = min(1.0, math.hypot(x - cx, y - cy) / max_d)
            px[x, y] = lerp_rgb(core, edge, d ** 1.35)
    return img.resize((width, height), Image.Resampling.BICUBIC)


def make_cyber_bg(width: int, height: int, accent: tuple[int, int, int], accent2: tuple[int, int, int]) -> Image.Image:
    sw, sh = 48, 48
    grad = Image.new("RGB", (sw, sh))
    px = grad.load()
    c1, c2 = (6, 6, 12), lerp_rgb((18, 12, 30), accent2, 0.16)
    for y in range(sh):
        t = y / (sh - 1)
        row_c = lerp_rgb(c1, c2, t)
        for x in range(sw):
            px[x, y] = row_c
    canvas = grad.resize((width, height), Image.Resampling.BICUBIC).convert("RGBA")
    grid = Image.new("RGBA", (width, height), (0, 0, 0, 0))
    gd = ImageDraw.Draw(grid)
    step = max(36, int(min(width, height) * 0.055))
    for x in range(0, width, step):
        gd.line((x, 0, x, height), fill=(255, 255, 255, 16), width=1)
    for y in range(0, height, step):
        gd.line((0, y, width, y), fill=(255, 255, 255, 16), width=1)
    # Top glowing neon stripe
    stripe_h = max(6, int(height * 0.006))
    for x in range(0, width, 4):
        c = lerp_rgb(accent, accent2, x / max(1, width - 1))
        gd.rectangle((x, 0, x + 4, stripe_h), fill=(c[0], c[1], c[2], 255))
    return Image.alpha_composite(canvas, grid).convert("RGB")


def make_editorial_bg(width: int, height: int, accent: tuple[int, int, int], issue_num: str, is_landscape: bool) -> Image.Image:
    canvas = Image.new("RGBA", (width, height), (250, 247, 242, 255))
    draw = ImageDraw.Draw(canvas)
    step = max(24, int(min(width, height) * 0.032))
    for y in range(step // 2, height, step):
        for x in range(step // 2, width, step):
            draw.ellipse((x - 1, y - 1, x + 1, y + 1), fill=(15, 23, 42, 28))
    # Giant ghost issue numeral
    num_font = load_font(find_font_path(BOLD_FONT_CANDIDATES), int(min(width, height) * (0.34 if is_landscape else 0.36)))
    nb = draw.textbbox((0, 0), issue_num, font=num_font)
    nw = nb[2] - nb[0]
    draw.text(
        (width - nw - int(width * 0.02) - nb[0], int(height * 0.02) - nb[1]),
        issue_num,
        font=num_font,
        fill=(accent[0], accent[1], accent[2], 38),
    )
    # Left thick accent spine
    spine_w = max(12, int(width * 0.014))
    draw.rectangle((0, 0, spine_w, height), fill=(accent[0], accent[1], accent[2], 255))
    return canvas.convert("RGB")


def draw_text_lines_aligned(
    draw: ImageDraw.ImageDraw,
    lines: list[str],
    font: ImageFont.ImageFont,
    line_height: int,
    x: int,
    top_y: int,
    fill: tuple[int, int, int, int],
    align: str = "left",
    max_width: int = 0,
    highlight_rgba: tuple[int, int, int, int] | None = None,
) -> int:
    y = top_y
    for line in lines:
        if line:
            bbox = draw.textbbox((0, 0), line, font=font)
            tw, th = bbox[2] - bbox[0], bbox[3] - bbox[1]
            lx = x if align == "left" else (x + (max_width - tw) // 2)
            ly = y + (line_height - th) // 2 - bbox[1]
            if highlight_rgba is not None:
                hl_top = y + int(line_height * 0.60)
                hl_bot = y + int(line_height * 0.94)
                draw.rectangle((lx - 6, hl_top, lx + tw + 6, hl_bot), fill=highlight_rgba)
            draw.text((lx - bbox[0], ly), line, font=font, fill=fill)
        y += line_height
    return y


def build_text_layer(
    lines: list[str],
    font: ImageFont.ImageFont,
    line_height: int,
    color: tuple[int, int, int],
    width: int,
    box_x: int,
    box_w: int,
    center_y: int,
    align: str = "left",
    highlight_rgba: tuple[int, int, int, int] | None = None,
) -> tuple[Image.Image, int, int] | None:
    if not lines:
        return None
    region_h = len(lines) * line_height + 44
    layer = Image.new("RGBA", (width, region_h), (0, 0, 0, 0))
    draw = ImageDraw.Draw(layer)
    draw_text_lines_aligned(
        draw, lines, font, line_height, box_x, 22,
        (color[0], color[1], color[2], 255),
        align=align, max_width=box_w, highlight_rgba=highlight_rgba,
    )
    crop_box = layer.getbbox()
    if crop_box is None:
        return None
    cropped = layer.crop(crop_box)
    return cropped, crop_box[0], center_y - region_h // 2 + crop_box[1]


def scale_rgba_alpha(src: Image.Image, alpha_factor: float, cache: dict[int, list[int]]) -> Image.Image:
    if alpha_factor >= 0.99:
        return src
    q = int(round(clamp01(alpha_factor) * 100))
    if q not in cache:
        sc = q / 100.0
        cache[q] = [int(v * sc) for v in range(256)]
    r, g, b, a = src.split()
    return Image.merge("RGBA", (r, g, b, a.point(cache[q])))


def make_stem(prefix: str, today: datetime, post: dict, style: str, fmt_name: str, item_index: int | None) -> str:
    date_slug = today.strftime("%Y-%m-%d")
    short_id = hashlib.sha256(f"{post['hook']}|{post['body']}|{style}|{fmt_name}".encode("utf-8")).hexdigest()[:6]
    if item_index is not None:
        return f"{prefix}_{date_slug}_{item_index:04d}_{style}_{fmt_name}_{short_id}"
    return f"{prefix}_{date_slug}_{style}_{fmt_name}_{short_id}"


def format_caption(post: dict) -> str:
    return f"{post['hook']}\n\n{post['body']}\n\n{post['cta']}\n\n{post['hashtags']}\n"


def generate_ambient_wav(path: Path, duration: float, sample_rate: int = 44100) -> None:
    chords = [
        (261.63, 329.63, 392.00, 493.88),
        (220.00, 261.63, 329.63, 392.00),
        (174.61, 220.00, 261.63, 329.63),
        (196.00, 261.63, 293.66, 392.00),
    ]
    total_samples = int((duration + 0.15) * sample_rate)
    chord_len = max(1, total_samples // len(chords))
    fade_in = int(min(1.0, duration * 0.15) * sample_rate)
    fade_out = int(min(1.5, duration * 0.2) * sample_rate)
    cross = max(1, int(0.35 * sample_rate))
    phase_steps = [[f * LUT_SIZE / sample_rate for f in chord] for chord in chords]
    lfo_step = 0.35 * LUT_SIZE / sample_rate
    mask = LUT_SIZE - 1
    lut = SIN_LUT
    samples = array.array("h", [0]) * total_samples
    norm = 1.0 / (len(chords[0]) * 1.35)
    for i in range(total_samples):
        ci = min(len(chords) - 1, i // chord_len)
        li = i - ci * chord_len
        s = 0.0
        for st in phase_steps[ci]:
            s += lut[int(i * st) & mask] + 0.35 * lut[int(i * st * 0.5) & mask]
        s *= norm
        ce = li / cross if (li < cross and ci > 0) else (max(0.0, (chord_len - li) / cross) if (li > chord_len - cross and ci < len(chords) - 1) else 1.0)
        ev = i / max(1, fade_in) if i < fade_in else (max(0.0, (total_samples - i) / max(1, fade_out)) if i > total_samples - fade_out else 1.0)
        lfo = 0.85 + 0.15 * lut[int(i * lfo_step) & mask]
        samples[i] = int(max(-1.0, min(1.0, s * ce * ev * lfo * 0.18)) * 32767)
    if sys.byteorder != "little":
        samples.byteswap()
    with wave.open(str(path), "wb") as wf:
        wf.setnchannels(1)
        wf.setsampwidth(2)
        wf.setframerate(sample_rate)
        wf.writeframes(samples.tobytes())


def probe_has_audio(path: Path) -> bool:
    if not path.is_file() or path.stat().st_size < 1024:
        return False
    ffprobe = shutil.which("ffprobe")
    if not ffprobe:
        return False
    try:
        res = subprocess.run(
            [ffprobe, "-v", "error", "-select_streams", "a:0", "-show_entries", "stream=codec_type", "-of", "csv=p=0", str(path)],
            capture_output=True, text=True, timeout=10, check=False,
        )
        return res.returncode == 0 and "audio" in res.stdout
    except (subprocess.SubprocessError, OSError):
        return False


def verify_photo_outputs(photo_path: Path, caption_path: Path, expected_w: int, expected_h: int, expected_ext: str | None = None) -> dict:
    if not photo_path.is_file() or photo_path.stat().st_size == 0:
        raise RuntimeError(f"Photo file missing or empty: {photo_path}")
    if not caption_path.is_file() or not caption_path.read_text(encoding="utf-8").strip():
        raise RuntimeError(f"Caption missing or empty: {caption_path}")
    with Image.open(photo_path) as img:
        img.load()
        if img.size != (expected_w, expected_h):
            raise RuntimeError(f"Photo size {img.size} != {(expected_w, expected_h)}")
        if img.mode != "RGB":
            raise RuntimeError(f"Photo mode {img.mode} != RGB")
        img_format = (img.format or "").upper()
    if expected_ext:
        want = "JPEG" if expected_ext.lower() in ("jpg", "jpeg") else "PNG"
        if img_format != want:
            raise RuntimeError(f"Photo format {img_format} != expected {want}")
    return {"image_format": img_format, "mode": "RGB", "width": expected_w, "height": expected_h}


def verify_video_outputs(video_path: Path, thumb_path: Path, caption_path: Path, expected_w: int, expected_h: int, expected_duration: float) -> dict:
    ffprobe, ffmpeg = shutil.which("ffprobe"), shutil.which("ffmpeg")
    if not ffprobe or not ffmpeg:
        raise RuntimeError("ffprobe and ffmpeg are required for --verify on videos.")
    if not video_path.is_file() or video_path.stat().st_size == 0:
        raise RuntimeError(f"Video file missing or empty: {video_path}")
    verify_photo_outputs(thumb_path, caption_path, expected_w, expected_h, expected_ext="png")
    probe = subprocess.run(
        [ffprobe, "-v", "error", "-print_format", "json", "-show_format", "-show_streams", str(video_path)],
        capture_output=True, text=True, timeout=30, check=False,
    )
    if probe.returncode != 0:
        raise RuntimeError(f"ffprobe failed: {probe.stderr.strip()}")
    info = json.loads(probe.stdout)
    streams = info.get("streams", [])
    vs = next((s for s in streams if s.get("codec_type") == "video"), None)
    aus = next((s for s in streams if s.get("codec_type") == "audio"), None)
    if not vs or not aus:
        raise RuntimeError("Missing required video or audio stream.")
    if vs.get("codec_name") != "h264" or vs.get("pix_fmt") != "yuv420p":
        raise RuntimeError(f"Bad video stream: {vs.get('codec_name')}/{vs.get('pix_fmt')}")
    if int(vs.get("width", 0)) != expected_w or int(vs.get("height", 0)) != expected_h:
        raise RuntimeError(f"Unexpected dimensions: {vs.get('width')}x{vs.get('height')}")
    actual_dur = float(info.get("format", {}).get("duration", 0.0))
    if abs(actual_dur - expected_duration) > 0.35:
        raise RuntimeError(f"Duration mismatch: {actual_dur:.2f}s vs {expected_duration:.2f}s")
    dec = subprocess.run([ffmpeg, "-v", "error", "-i", str(video_path), "-f", "null", "-"], capture_output=True, text=True, timeout=60, check=False)
    if dec.returncode != 0 or dec.stderr.strip():
        raise RuntimeError(f"Decode integrity check failed: {dec.stderr.strip()}")
    return {"duration_actual": round(actual_dur, 3), "video_codec": "h264", "audio_codec": aus.get("codec_name"), "pix_fmt": "yuv420p"}


def _get_style_fonts(style: str) -> tuple[str | None, str | None]:
    if style == "spotlight":
        return find_font_path(SERIF_BOLD_CANDIDATES), find_font_path(SERIF_REG_CANDIDATES)
    if style == "cyber":
        return find_font_path(BOLD_FONT_CANDIDATES), find_font_path(REGULAR_FONT_CANDIDATES)
    return find_font_path(BOLD_FONT_CANDIDATES), find_font_path(REGULAR_FONT_CANDIDATES)


def _draw_styled_chrome(
    canvas: Image.Image,
    style: str,
    post: dict,
    brand: str,
    date_label: str,
    issue_num: str,
    accent: tuple[int, int, int],
    accent2: tuple[int, int, int],
    is_video: bool,
    is_landscape: bool,
    has_bg_photo: bool,
) -> dict:
    """Draws static chrome for each creative style and returns layout bounds dict."""
    w, h = canvas.size
    min_dim = min(w, h)
    draw = ImageDraw.Draw(canvas)
    bold_p, reg_p = _get_style_fonts(style)
    mono_p = find_font_path(MONO_BOLD_CANDIDATES)

    pad_x = int(w * (0.085 if style != "editorial" else 0.08))
    pad_y = int(h * (0.075 if not is_video else 0.09))
    inner_x = pad_x
    inner_w = w - 2 * pad_x
    is_editorial_light = style == "editorial" and not has_bg_photo
    ink = (15, 23, 42, 255) if is_editorial_light else (255, 255, 255, 255)
    muted = (71, 85, 105, 230) if is_editorial_light else (226, 232, 240, 215)

    badge_f = load_font(bold_p, max(20, int(min_dim * 0.025)))
    meta_f = load_font(mono_p if style == "cyber" else reg_p, max(18, int(min_dim * 0.022)))
    brand_f = load_font(bold_p, max(22, int(min_dim * 0.028)))

    if style == "aurora":
        # Tilted backing glass frame
        card_pad_x, card_pad_y = int(w * 0.08), int(h * (0.11 if is_video else 0.07))
        back = Image.new("RGBA", (w, h), (0, 0, 0, 0))
        bd = ImageDraw.Draw(back)
        bd.rounded_rectangle(
            (card_pad_x, card_pad_y, w - card_pad_x, h - card_pad_y),
            radius=int(min_dim * 0.05),
            fill=(255, 255, 255, 10),
            outline=(accent[0], accent[1], accent[2], 90),
            width=3,
        )
        rot_back = back.rotate(2.8, resample=Image.Resampling.BICUBIC)
        canvas.paste(rot_back, (0, 0), rot_back)
        draw = ImageDraw.Draw(canvas)

        top_y = int(h * (0.11 if is_video else 0.08))
        cb = draw.textbbox((0, 0), post["category"], font=badge_f)
        cw, ch = cb[2] - cb[0], cb[3] - cb[1]
        pill_h = ch + 28
        pill_w = min(inner_w - 140, cw + 74)
        draw.rounded_rectangle((pad_x, top_y, pad_x + pill_w, top_y + pill_h), radius=pill_h // 2, fill=(255, 255, 255, 36), outline=(255, 255, 255, 72), width=2)
        dot_r = 7
        draw.ellipse((pad_x + 22 - dot_r, top_y + pill_h // 2 - dot_r, pad_x + 22 + dot_r, top_y + pill_h // 2 + dot_r), fill=(accent[0], accent[1], accent[2], 255))
        draw.text((pad_x + 40 - cb[0], top_y + (pill_h - ch) // 2 - cb[1]), post["category"], font=badge_f, fill=ink)

        tag = issue_num if is_video else f"DAILY · {issue_num}"
        tb = draw.textbbox((0, 0), tag, font=meta_f)
        draw.text((w - pad_x - (tb[2] - tb[0]) - tb[0], top_y + (pill_h - (tb[3] - tb[1])) // 2 - tb[1]), tag, font=meta_f, fill=muted)

        header_bottom = top_y + pill_h + 26
        brand_y = h - pad_y - (40 if is_video else 24)
        footer_top = brand_y - 26
        return {"align": "left", "box_x": pad_x, "box_w": inner_w, "header_bottom": header_bottom, "footer_top": footer_top, "brand_y": brand_y, "ink": ink, "muted": muted, "highlight": None, "brand_f": brand_f, "is_editorial_light": False}

    if style == "editorial":
        spine_w = max(12, int(w * 0.014))
        left_x = max(pad_x, spine_w + int(w * 0.055))
        box_w = w - left_x - pad_x
        top_y = pad_y
        cb = draw.textbbox((0, 0), post["category"], font=badge_f)
        ch = cb[3] - cb[1]
        dot_r = 7
        draw.ellipse((left_x, top_y + ch // 2 - dot_r, left_x + dot_r * 2, top_y + ch // 2 + dot_r), fill=(accent[0], accent[1], accent[2], 255))
        draw.text((left_x + dot_r * 2 + 14 - cb[0], top_y - cb[1]), post["category"], font=badge_f, fill=ink)
        tag = f"VOL. 2026 · {issue_num}" if not is_video else date_label[:6]
        tb = draw.textbbox((0, 0), tag, font=meta_f)
        draw.text((w - pad_x - (tb[2] - tb[0]) - tb[0], top_y + (ch - (tb[3] - tb[1])) // 2 - tb[1]), tag, font=meta_f, fill=muted)
        rule_y = top_y + ch + 18
        draw.line((left_x, rule_y, w - pad_x, rule_y), fill=ink, width=4)

        footer_rule_y = h - pad_y - (78 if is_video else 82)
        draw.line((left_x, footer_rule_y, w - pad_x, footer_rule_y), fill=ink, width=4)
        brand_y = footer_rule_y + 20
        if not is_landscape:
            paste_vertical_label(canvas, "CURATED DAILY · 2026", meta_f, (100, 116, 139, 185) if is_editorial_light else (203, 213, 225, 160), w - int(w * 0.025), footer_rule_y - 24)
        return {"align": "left", "box_x": left_x, "box_w": box_w - (36 if not is_landscape else 0), "header_bottom": rule_y + 24, "footer_top": footer_rule_y - 22, "brand_y": brand_y, "ink": ink, "muted": (51, 65, 85, 255) if is_editorial_light else muted, "highlight": (accent[0], accent[1], accent[2], 82), "brand_f": brand_f, "is_editorial_light": is_editorial_light}

    if style == "cyber":
        # Corner crosshairs
        ch_pad = int(min_dim * 0.032)
        arm = 12
        for cx, cy, col in [(ch_pad, ch_pad, accent), (w - ch_pad, ch_pad, accent2), (ch_pad, h - ch_pad, accent2), (w - ch_pad, h - ch_pad, accent)]:
            draw.line((cx - arm, cy, cx + arm, cy), fill=(col[0], col[1], col[2], 190), width=3)
            draw.line((cx, cy - arm, cx, cy + arm), fill=(col[0], col[1], col[2], 190), width=3)
        top_y = int(h * (0.09 if is_video else 0.075))
        cb = draw.textbbox((0, 0), post["category"], font=badge_f)
        cw, ch = cb[2] - cb[0], cb[3] - cb[1]
        pw, ph = cw + 44, ch + 26
        draw.rectangle((pad_x + 8, top_y + 8, pad_x + pw + 8, top_y + ph + 8), fill=(accent2[0], accent2[1], accent2[2], 255))
        draw.rectangle((pad_x, top_y, pad_x + pw, top_y + ph), fill=(accent[0], accent[1], accent[2], 255))
        draw.text((pad_x + (pw - cw) // 2 - cb[0], top_y + (ph - ch) // 2 - cb[1]), post["category"], font=badge_f, fill=contrast_text_rgba(accent))
        if not is_video:
            tag = f"#{issue_num} // DAILY"
            tb = draw.textbbox((0, 0), tag, font=meta_f)
            draw.text((w - pad_x - (tb[2] - tb[0]) - tb[0], top_y + (ph - (tb[3] - tb[1])) // 2 - tb[1]), tag, font=meta_f, fill=(accent[0], accent[1], accent[2], 255))
        header_bottom = top_y + ph + 32
        brand_y = h - pad_y - (42 if is_video else 24)
        footer_top = brand_y - 32
        # Hard-shadow content box
        box_top = header_bottom + int((footer_top - header_bottom) * 0.06)
        box_bot = footer_top - int((footer_top - header_bottom) * 0.06)
        draw.rectangle((pad_x + 10, box_top + 10, w - pad_x + 10, box_bot + 10), fill=(accent2[0], accent2[1], accent2[2], 255))
        draw.rectangle((pad_x, box_top, w - pad_x, box_bot), fill=(8, 10, 20, 224), outline=(accent[0], accent[1], accent[2], 210), width=3)
        return {"align": "left", "box_x": pad_x + 36, "box_w": inner_w - 72, "header_bottom": box_top + 30, "footer_top": box_bot - 30, "brand_y": brand_y, "ink": ink, "muted": (203, 213, 225, 240), "highlight": None, "brand_f": brand_f, "is_editorial_light": False}

    # spotlight (cinema)
    cx, cy = w // 2, h // 2
    ring_r = int(min_dim * (0.37 if not is_landscape else 0.38))
    draw.ellipse((cx - ring_r, cy - ring_r, cx + ring_r, cy + ring_r), outline=(255, 255, 255, 24), width=2)
    outer_r = int(min_dim * (0.44 if not is_landscape else 0.44))
    for deg in range(0, 360, 18):
        draw.arc((cx - outer_r, cy - outer_r, cx + outer_r, cy + outer_r), deg, deg + 9, fill=(accent[0], accent[1], accent[2], 120), width=2)
    top_y = int(h * (0.10 if is_video else 0.08))
    cat_label = f"{post['category']} · {issue_num}" if not is_video else post["category"]
    cb = draw.textbbox((0, 0), cat_label, font=badge_f)
    cw, ch = cb[2] - cb[0], cb[3] - cb[1]
    draw.text((cx - cw // 2 - cb[0], top_y - cb[1]), cat_label, font=badge_f, fill=(accent[0], accent[1], accent[2], 245))
    draw.line((cx - 48, top_y + ch + 18, cx + 48, top_y + ch + 18), fill=(255, 255, 255, 90), width=2)
    draw_star(draw, cx, top_y + ch + 54, 14, (accent[0], accent[1], accent[2], 235))
    brand_y = h - pad_y - (40 if is_video else 24)
    return {"align": "center", "box_x": pad_x + 30, "box_w": inner_w - 60, "header_bottom": top_y + ch + 78, "footer_top": brand_y - 34, "brand_y": brand_y, "ink": ink, "muted": muted, "highlight": None, "brand_f": brand_f, "is_editorial_light": False}


def _draw_brand_handle(canvas: Image.Image, style: str, brand: str, layout: dict) -> None:
    draw = ImageDraw.Draw(canvas)
    w = canvas.width
    bf = layout["brand_f"]
    bb = draw.textbbox((0, 0), brand, font=bf)
    bw, bh = bb[2] - bb[0], bb[3] - bb[1]
    by = layout["brand_y"]
    if style == "spotlight":
        bx = w // 2 - bw // 2 - bb[0]
    elif style == "editorial":
        bx = w - int(w * 0.08) - bw - bb[0]
    else:
        bx = layout["box_x"] - bb[0]
    draw.text((bx, by - bb[1]), brand, font=bf, fill=layout["ink"])


def build_photo(
    config: dict,
    post: dict,
    today: datetime,
    fmt_name: str,
    style: str,
    issue_num: str,
    output_dir: Path,
    item_index: int | None = None,
    do_verify: bool = False,
) -> dict:
    start_ts = time.perf_counter()
    fmt_name = fmt_name if fmt_name in FORMATS else "portrait"
    width, height = FORMATS[fmt_name]
    min_dim = min(width, height)
    is_landscape = fmt_name == "landscape"
    accent, accent2 = hex_to_rgb(post["accent"]), hex_to_rgb(post["accent2"])
    date_label = today.strftime("%b %d, %Y").upper()
    bold_p, reg_p = _get_style_fonts(style)

    bg_photo = load_background_photo(resolve_background_photo(post), width, height, accent)
    if bg_photo is not None:
        base = bg_photo
    elif style == "aurora":
        base = make_aurora_keyframe(width, height, accent, accent2, 0.2)
    elif style == "editorial":
        base = make_editorial_bg(width, height, accent, issue_num, is_landscape)
    elif style == "cyber":
        base = make_cyber_bg(width, height, accent, accent2)
    else:
        base = make_spotlight_bg(width, height, accent)

    canvas = base.convert("RGBA")
    layout = _draw_styled_chrome(canvas, style, post, config["brand_name"], date_label, issue_num, accent, accent2, False, is_landscape, bg_photo is not None)
    draw = ImageDraw.Draw(canvas)

    header_bottom, footer_top = layout["header_bottom"], layout["footer_top"]
    middle_h = max(140, footer_top - header_bottom)
    gap = max(18, int(middle_h * 0.04))
    usable_h = max(100, middle_h - 2 * gap)
    bx, bw, align = layout["box_x"], layout["box_w"], layout["align"]

    hook_f, hook_lines, hook_lh = fit_text_block(draw, post["hook"], bold_p, int(min_dim * 0.072), 24, bw, int(usable_h * 0.38), 1.18)
    body_f, body_lines, body_lh = fit_text_block(draw, post["body"], reg_p, int(min_dim * 0.042), 18, bw, int(usable_h * 0.42), 1.32)
    cta_f, cta_lines, cta_lh = fit_text_block(draw, post["cta"], bold_p, int(min_dim * 0.032), 16, max(100, bw - 48), max(34, int(usable_h * 0.20) - 24), 1.24)

    cta_pad_v = 12
    cta_box_h = (len(cta_lines) * cta_lh + 2 * cta_pad_v) if cta_lines else 0
    total_h = len(hook_lines) * hook_lh + len(body_lines) * body_lh + cta_box_h + 2 * gap
    if total_h > middle_h:
        gap = max(8, (middle_h - (len(hook_lines) * hook_lh + len(body_lines) * body_lh + cta_box_h)) // 2)
        total_h = len(hook_lines) * hook_lh + len(body_lines) * body_lh + cta_box_h + 2 * gap

    cy = header_bottom + max(0, (middle_h - total_h) // 2)
    cy = draw_text_lines_aligned(draw, hook_lines, hook_f, hook_lh, bx, cy, layout["ink"], align=align, max_width=bw, highlight_rgba=layout["highlight"])
    cy += gap
    cy = draw_text_lines_aligned(draw, body_lines, body_f, body_lh, bx, cy, layout["muted"], align=align, max_width=bw)

    if cta_lines:
        cy += gap
        if cy + cta_box_h > footer_top:
            cy = max(header_bottom, footer_top - cta_box_h)
        max_cta_w = max(draw.textlength(line, font=cta_f) for line in cta_lines if line)
        pill_w = min(bw, int(max_cta_w + 48))
        px = bx if align == "left" else bx + (bw - pill_w) // 2
        if style == "editorial":
            draw.rectangle((px + 8, cy + 8, px + pill_w + 8, cy + cta_box_h + 8), fill=(accent[0], accent[1], accent[2], 255))
            draw.rectangle((px, cy, px + pill_w, cy + cta_box_h), fill=(15, 23, 42, 255))
            cta_fg = (250, 247, 242, 255)
        elif style == "aurora":
            draw.rounded_rectangle((px, cy, px + pill_w, cy + cta_box_h), radius=cta_box_h // 2, fill=(accent[0], accent[1], accent[2], 235))
            cta_fg = contrast_text_rgba(accent)
        elif style == "cyber":
            draw.rectangle((px, cy, px + pill_w, cy + cta_box_h), fill=(accent[0], accent[1], accent[2], 38), outline=(accent[0], accent[1], accent[2], 220), width=2)
            cta_fg = (accent[0], accent[1], accent[2], 255)
        else:
            cta_fg = (accent[0], accent[1], accent[2], 255)
        draw_text_lines_aligned(draw, cta_lines, cta_f, cta_lh, px, cy + cta_pad_v, cta_fg, align="center", max_width=pill_w)

    _draw_brand_handle(canvas, style, config["brand_name"], layout)
    final_img = canvas.convert("RGB")

    output_dir.mkdir(parents=True, exist_ok=True)
    ext = config.get("photo_file_format", "png")
    stem = make_stem("daily_photo", today, post, style, fmt_name, item_index)
    photo_path = output_dir / f"{stem}.{ext}"
    tmp_photo = output_dir / f".tmp_{stem}.{ext}"
    caption_path = output_dir / f"{stem}.txt"
    try:
        if ext == "jpg":
            final_img.save(tmp_photo, format="JPEG", quality=92, optimize=True)
        else:
            final_img.save(tmp_photo, format="PNG", optimize=True)
        tmp_photo.replace(photo_path)
        atomic_write_text(caption_path, format_caption(post))
    except Exception:
        tmp_photo.unlink(missing_ok=True)
        photo_path.unlink(missing_ok=True)
        caption_path.unlink(missing_ok=True)
        raise

    return {
        "status": "ok",
        "kind": "photo",
        "style": style,
        "file": str(photo_path),
        "caption": str(caption_path),
        "format": fmt_name,
        "resolution": f"{width}x{height}",
        "bytes": photo_path.stat().st_size,
        "render_seconds": round(time.perf_counter() - start_ts, 3),
        "verified": verify_photo_outputs(photo_path, caption_path, width, height, ext) if do_verify else None,
    }


def build_video(
    config: dict,
    post: dict,
    today: datetime,
    fmt_name: str,
    style: str,
    issue_num: str,
    output_dir: Path,
    item_index: int | None = None,
    shared_wav_path: Path | None = None,
    do_verify: bool = False,
) -> dict:
    start_ts = time.perf_counter()
    fmt_name = fmt_name if fmt_name in FORMATS else "vertical"
    width, height = FORMATS[fmt_name]
    fps = int(config["fps"])
    total_frames = max(fps * 2, int(round(fps * float(config["duration_seconds"]))))
    exact_duration = total_frames / fps
    is_landscape = fmt_name == "landscape"
    accent, accent2 = hex_to_rgb(post["accent"]), hex_to_rgb(post["accent2"])
    date_label = today.strftime("%b %d, %Y").upper()
    bold_p, reg_p = _get_style_fonts(style)
    mono_p = find_font_path(MONO_BOLD_CANDIDATES)
    min_dim = min(width, height)

    bg_photo = load_background_photo(resolve_background_photo(post), width, height, accent)
    if bg_photo is not None:
        bg_a = bg_b = bg_photo
    elif style == "aurora":
        bg_a = make_aurora_keyframe(width, height, accent, accent2, 0.0)
        bg_b = make_aurora_keyframe(width, height, accent, accent2, 0.5)
    elif style == "editorial":
        bg_a = bg_b = make_editorial_bg(width, height, accent, issue_num, is_landscape)
    elif style == "cyber":
        bg_a = bg_b = make_cyber_bg(width, height, accent, accent2)
    else:
        bg_a = bg_b = make_spotlight_bg(width, height, accent)

    static_chrome = Image.new("RGBA", (width, height), (0, 0, 0, 0))
    layout = _draw_styled_chrome(static_chrome, style, post, config["brand_name"], date_label, issue_num, accent, accent2, True, is_landscape, bg_photo is not None)
    _draw_brand_handle(static_chrome, style, config["brand_name"], layout)

    # Progress bar geometry
    pb_x = layout["box_x"] if style != "spotlight" else int(width * 0.18)
    pb_w = layout["box_w"] if style != "spotlight" else int(width * 0.64)
    pb_y = height - int(height * 0.055)
    pb_h = 8 if style != "editorial" else 10
    sd = ImageDraw.Draw(static_chrome)
    track_col = (15, 23, 42, 42) if layout["is_editorial_light"] else (255, 255, 255, 55)
    sd.rounded_rectangle((pb_x, pb_y, pb_x + pb_w, pb_y + pb_h), radius=pb_h // 2, fill=track_col)

    mid_y = (layout["header_bottom"] + layout["footer_top"]) // 2
    max_text_h = max(160, int((layout["footer_top"] - layout["header_bottom"]) * 0.80))
    text_rgb = layout["ink"][:3]
    body_rgb = layout["muted"][:3]

    dummy = Image.new("RGB", (16, 16))
    dd = ImageDraw.Draw(dummy)
    hook_f, hook_lines, hook_lh = fit_text_block(dd, post["hook"], bold_p, int(min_dim * 0.088), 28, layout["box_w"], max_text_h, 1.16)
    body_f, body_lines, body_lh = fit_text_block(dd, post["body"], reg_p, int(min_dim * 0.054), 22, layout["box_w"], max_text_h, 1.28)
    cta_f, cta_lines, cta_lh = fit_text_block(dd, post["cta"], bold_p, int(min_dim * 0.064), 24, layout["box_w"], max_text_h, 1.20)

    hook_layer = build_text_layer(hook_lines, hook_f, hook_lh, text_rgb, width, layout["box_x"], layout["box_w"], mid_y, layout["align"], layout["highlight"])
    body_layer = build_text_layer(body_lines, body_f, body_lh, body_rgb, width, layout["box_x"], layout["box_w"], mid_y, layout["align"], None)
    cta_layer = build_text_layer(cta_lines, cta_f, cta_lh, text_rgb, width, layout["box_x"], layout["box_w"], mid_y, layout["align"], layout["highlight"])

    fade = min(0.35, exact_duration * 0.06)
    s1_end = s2_start = exact_duration * 0.30
    s2_end = s3_start = exact_duration * 0.76
    thumb_t = min(max(0.0, s1_end - fade - 0.05), max(0.0, s1_end * 0.45))
    thumb_idx = min(total_frames - 1, int(round(fps * thumb_t)))
    hud_font = load_font(mono_p, max(18, int(min_dim * 0.022))) if style == "cyber" else None

    output_dir.mkdir(parents=True, exist_ok=True)
    stem = make_stem("daily_video", today, post, style, fmt_name, item_index)
    video_path = output_dir / f"{stem}.mp4"
    tmp_video = output_dir / f".tmp_{stem}.mp4"
    thumb_path = output_dir / f"{stem}_thumb.png"
    tmp_thumb = output_dir / f".tmp_{stem}_thumb.png"
    caption_path = output_dir / f"{stem}.txt"

    alpha_cache: dict[int, list[int]] = {}
    eq_w = 8
    eq_gap = 6
    eq_base_y = pb_y - 18
    eq_right_x = width - int(width * 0.085)

    with tempfile.TemporaryDirectory() as tmpdir:
        stderr_log = Path(tmpdir) / "ffmpeg_err.log"
        if probe_has_audio(CUSTOM_MUSIC_PATH):
            audio_args = ["-stream_loop", "-1", "-i", str(CUSTOM_MUSIC_PATH)]
            af_args = ["-af", f"afade=t=in:st=0:d=0.6,afade=t=out:st={max(0.0, exact_duration - 1.2):.2f}:d=1.2"]
        elif config["enable_ambient_music"]:
            wav_path = shared_wav_path if (shared_wav_path and shared_wav_path.is_file()) else Path(tmpdir) / "ambient.wav"
            if not wav_path.is_file():
                generate_ambient_wav(wav_path, exact_duration)
            audio_args = ["-i", str(wav_path)]
            af_args = []
        else:
            audio_args = ["-f", "lavfi", "-i", "anullsrc=channel_layout=stereo:sample_rate=44100"]
            af_args = []

        cmd = [
            "ffmpeg", "-y", "-loglevel", "error",
            "-f", "rawvideo", "-vcodec", "rawvideo", "-pix_fmt", "rgb24",
            "-s", f"{width}x{height}", "-r", str(fps), "-i", "-",
            *audio_args,
            "-map", "0:v:0", "-map", "1:a:0",
            "-c:v", "libx264", "-preset", config["preset"], "-crf", str(config["crf"]), "-pix_fmt", "yuv420p",
            *af_args,
            "-c:a", "aac", "-b:a", "128k", "-shortest", "-movflags", "+faststart",
            str(tmp_video),
        ]

        proc: subprocess.Popen | None = None
        rc = -1
        try:
            with stderr_log.open("wb") as err_f:
                proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stderr=err_f)
                assert proc.stdin is not None
                try:
                    for fi in range(total_frames):
                        t = fi / fps
                        prog = fi / max(1, total_frames - 1)
                        frame = bg_a.copy() if bg_a is bg_b else Image.blend(bg_a, bg_b, 0.5 + 0.5 * math.sin(prog * math.pi * 2.0))
                        frame.paste(static_chrome, (0, 0), static_chrome)
                        fdraw = ImageDraw.Draw(frame, "RGBA")

                        # Scene text
                        a1 = scene_alpha(t, 0.0, s1_end, fade)
                        if hook_layer and a1 > 0.01:
                            img_l, lx, ly = hook_layer
                            sl = int((1.0 - ease_out_cubic(t / min(0.55, max(0.15, s1_end * 0.4)))) * 34)
                            scaled = scale_rgba_alpha(img_l, a1, alpha_cache)
                            frame.paste(scaled, (lx, ly + sl), scaled)

                        a2 = scene_alpha(t, s2_start, s2_end, fade)
                        if body_layer and a2 > 0.01:
                            img_l, lx, ly = body_layer
                            sl = int((1.0 - ease_out_cubic((t - s2_start) / min(0.55, max(0.15, (s2_end - s2_start) * 0.4)))) * 34)
                            scaled = scale_rgba_alpha(img_l, a2, alpha_cache)
                            frame.paste(scaled, (lx, ly + sl), scaled)

                        a3 = scene_alpha(t, s3_start, exact_duration, fade)
                        if cta_layer and a3 > 0.01:
                            img_l, lx, ly = cta_layer
                            sl = int((1.0 - ease_out_cubic((t - s3_start) / min(0.55, max(0.15, (exact_duration - s3_start) * 0.4)))) * 30)
                            scaled = scale_rgba_alpha(img_l, a3, alpha_cache)
                            frame.paste(scaled, (lx, ly + sl), scaled)

                        # Style-specific dynamic touches
                        if style == "aurora":
                            step_idx = 0 if t < s1_end else (1 if t < s2_end else 2)
                            dot_r_x = width - int(width * 0.085)
                            dot_y = pb_y - 26
                            for di in (2, 1, 0):
                                dw = 34 if di == step_idx else 14
                                dcol = (255, 255, 255, 240) if di == step_idx else (255, 255, 255, 90)
                                fdraw.rounded_rectangle((dot_r_x - dw, dot_y, dot_r_x, dot_y + 8), radius=4, fill=dcol)
                                dot_r_x -= dw + 10
                        elif style == "cyber":
                            if hud_font:
                                rec_text = f"REC 00:{int(t):02d}"
                                rb = fdraw.textbbox((0, 0), rec_text, font=hud_font)
                                fdraw.text((width - int(width * 0.085) - (rb[2] - rb[0]), int(height * 0.095)), rec_text, font=hud_font, fill=(accent[0], accent[1], accent[2], 240))
                            for bi in range(10):
                                bh = int(12 + 28 * abs(math.sin(t * 5.2 + bi * 0.7)))
                                bx_i = eq_right_x - (10 - bi) * (eq_w + eq_gap)
                                fdraw.rounded_rectangle((bx_i, eq_base_y - bh, bx_i + eq_w, eq_base_y), radius=2, fill=(accent[0], accent[1], accent[2], 235))

                        fill_col = (15, 23, 42, 255) if layout["is_editorial_light"] else (accent[0], accent[1], accent[2], 255)
                        fdraw.rounded_rectangle((pb_x, pb_y, pb_x + max(8, int(pb_w * prog)), pb_y + pb_h), radius=pb_h // 2, fill=fill_col)

                        if fi == thumb_idx:
                            frame.save(tmp_thumb, format="PNG")
                        proc.stdin.write(frame.tobytes())
                except (BrokenPipeError, OSError):
                    pass
                finally:
                    if proc.stdin:
                        try:
                            proc.stdin.close()
                        except OSError:
                            pass
                    rc = proc.wait()
        except Exception:
            if proc and proc.poll() is None:
                proc.kill()
                proc.wait()
            tmp_video.unlink(missing_ok=True)
            tmp_thumb.unlink(missing_ok=True)
            raise

        if rc != 0:
            err = stderr_log.read_text(encoding="utf-8", errors="replace").strip()
            tmp_video.unlink(missing_ok=True)
            tmp_thumb.unlink(missing_ok=True)
            raise RuntimeError(f"FFmpeg failed (code {rc}): {err}")

    if not tmp_video.is_file() or tmp_video.stat().st_size == 0:
        tmp_video.unlink(missing_ok=True)
        tmp_thumb.unlink(missing_ok=True)
        raise RuntimeError("FFmpeg produced an empty output file.")

    try:
        tmp_video.replace(video_path)
        if tmp_thumb.is_file():
            tmp_thumb.replace(thumb_path)
        atomic_write_text(caption_path, format_caption(post))
    except Exception:
        for p in (tmp_video, tmp_thumb, video_path, thumb_path, caption_path):
            p.unlink(missing_ok=True)
        raise

    return {
        "status": "ok",
        "kind": "video",
        "style": style,
        "file": str(video_path),
        "thumbnail": str(thumb_path),
        "caption": str(caption_path),
        "format": fmt_name,
        "resolution": f"{width}x{height}",
        "bytes": video_path.stat().st_size,
        "render_seconds": round(time.perf_counter() - start_ts, 3),
        "verified": verify_video_outputs(video_path, thumb_path, caption_path, width, height, exact_duration) if do_verify else None,
    }


def _render_worker(task: tuple) -> dict:
    kind, config, post, iso_date, fmt_name, style, issue_num, out_dir_str, idx, shared_wav_str, do_verify = task
    try:
        today = datetime.fromisoformat(iso_date)
        if kind == "photo":
            return build_photo(config, post, today, fmt_name, style, issue_num, Path(out_dir_str), idx, do_verify)
        return build_video(config, post, today, fmt_name, style, issue_num, Path(out_dir_str), idx, Path(shared_wav_str) if shared_wav_str else None, do_verify)
    except Exception as exc:
        return {"status": "error", "kind": kind, "style": style, "index": idx, "format": fmt_name, "error": str(exc)}


def _parse_formats(raw: str, default_fmt: str) -> list[str]:
    parsed = [f.strip().lower() for f in raw.split(",") if f.strip().lower() in FORMATS]
    return parsed if parsed else [default_fmt]


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Creative daily social media VIDEO + PHOTO generator")
    p.add_argument("--mode", type=str, default="", choices=["", "both", "video", "photo"])
    p.add_argument("--style", type=str, default="", choices=["", "rotate", *STYLES])
    p.add_argument("--batch-count", type=int, default=1)
    p.add_argument("--formats", type=str, default="")
    p.add_argument("--photo-formats", type=str, default="")
    p.add_argument("--photo-ext", type=str, default="", choices=["", "png", "jpg"])
    p.add_argument("--workers", type=int, default=0)
    p.add_argument("--duration", type=float, default=None)
    p.add_argument("--fps", type=int, default=None)
    p.add_argument("--preset", type=str, default=None)
    p.add_argument("--output-dir", type=str, default=str(DEFAULT_OUTPUT_DIR))
    p.add_argument("--verify", action="store_true")
    p.add_argument("--manifest", action="store_true")
    p.add_argument("--strict", action="store_true")
    p.add_argument("--no-ai", action="store_true")
    return p.parse_args()


def main() -> int:
    args = parse_args()
    try:
        config = normalize_config(load_json(CONFIG_PATH))
    except Exception as exc:
        print(f"[error] Invalid config.json: {exc}", file=sys.stderr)
        return 1

    mode = (args.mode or os.environ.get("MEDIA_MODE", "") or config["mode"]).strip().lower()
    if mode not in VALID_MODES:
        mode = "both"
    style_setting = (args.style or os.environ.get("MEDIA_STYLE", "") or config["style"]).strip().lower()
    if style_setting != "rotate" and style_setting not in STYLES:
        style_setting = "rotate"

    if mode in ("video", "both") and not shutil.which("ffmpeg"):
        print("[error] ffmpeg not found in PATH (required for video/both mode).", file=sys.stderr)
        return 1

    if args.duration is not None:
        config["duration_seconds"] = max(2.0, min(180.0, args.duration))
    if args.fps is not None:
        config["fps"] = max(1, min(60, args.fps))
    if args.preset in VALID_PRESETS:
        config["preset"] = args.preset
    if args.photo_ext in VALID_PHOTO_EXTS:
        config["photo_file_format"] = args.photo_ext

    output_dir = Path(args.output_dir)
    output_dir.mkdir(parents=True, exist_ok=True)
    if args.batch_count > 1 and mode in ("video", "both"):
        if shutil.disk_usage(output_dir).free / (1024 * 1024) < 200:
            print("[error] Low disk space (<200 MB free).", file=sys.stderr)
            return 1

    video_formats = _parse_formats(args.formats or os.environ.get("VIDEO_FORMAT", ""), config["format"])
    photo_formats = _parse_formats(args.photo_formats or os.environ.get("PHOTO_FORMAT", ""), config["photo_format"])
    today = datetime.now(timezone.utc)
    try:
        posts = load_posts(POSTS_PATH, config["cta_default"])
    except Exception as exc:
        print(f"[error] Invalid content/posts.json: {exc}", file=sys.stderr)
        return 1

    batch_count = max(1, args.batch_count)
    custom_hook = os.environ.get("CUSTOM_HOOK", "").strip()
    custom_body = os.environ.get("CUSTOM_BODY", "").strip()

    selected: list[dict] = []
    if batch_count == 1 and custom_hook:
        selected.append(sanitize_post({"category": os.environ.get("CUSTOM_CATEGORY", "DAILY TIP"), "hook": custom_hook, "body": custom_body or "Take one bold step today.", "cta": config["cta_default"], "hashtags": "#DailyTips #Reels #Shorts"}, config["cta_default"]))
    elif batch_count == 1 and not args.no_ai:
        ai_post = fetch_gemini_post(config, today.strftime("%Y-%m-%d"))
        selected.append(ai_post if ai_post else posts[today.toordinal() % len(posts)])
    else:
        start_idx = today.toordinal() % len(posts)
        selected = [posts[(start_idx + i) % len(posts)] for i in range(batch_count)]

    raw_jobs = []
    multi = batch_count > 1 or len(video_formats) > 1 or len(photo_formats) > 1
    idx = 1
    for i, post in enumerate(selected):
        style = resolve_style(style_setting, today.toordinal() + i)
        issue_num = f"{((today.toordinal() + i) % 99) + 1:02d}"
        if mode in ("video", "both"):
            for fn in video_formats:
                raw_jobs.append(("video", post, fn, style, issue_num, idx if multi else None))
                idx += 1
        if mode in ("photo", "both"):
            for fn in photo_formats:
                raw_jobs.append(("photo", post, fn, style, issue_num, idx if multi else None))
                idx += 1

    workers = args.workers if args.workers > 0 else (1 if len(raw_jobs) == 1 else min(os.cpu_count() or 2, 4))
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory() as shared_tmp:
        shared_wav = None
        if mode in ("video", "both") and config["enable_ambient_music"] and not probe_has_audio(CUSTOM_MUSIC_PATH):
            shared_wav = Path(shared_tmp) / "shared_ambient.wav"
            frames = max(config["fps"] * 2, int(round(config["fps"] * config["duration_seconds"])))
            generate_ambient_wav(shared_wav, frames / config["fps"])

        tasks = [(k, config, p, today.isoformat(), fn, st, num, str(output_dir), jidx, str(shared_wav) if (k == "video" and shared_wav) else None, args.verify) for k, p, fn, st, num, jidx in raw_jobs]
        if workers == 1 or len(tasks) == 1:
            results = [_render_worker(t) for t in tasks]
        else:
            with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
                results = list(pool.map(_render_worker, tasks))

    elapsed = time.perf_counter() - t0
    ok = [r for r in results if r.get("status") == "ok"]
    fail = [r for r in results if r.get("status") != "ok"]
    summary = {
        "mode": mode,
        "style": style_setting,
        "total": len(results),
        "succeeded": len(ok),
        "videos": sum(1 for r in ok if r.get("kind") == "video"),
        "photos": sum(1 for r in ok if r.get("kind") == "photo"),
        "failed": len(fail),
        "workers": workers,
        "wall_seconds": round(elapsed, 3),
        "items_per_minute": round((len(ok) / max(elapsed, 0.001)) * 60.0, 2),
        "total_mb": round(sum(r.get("bytes", 0) for r in ok) / (1024 * 1024), 2),
        "results": results,
    }
    if args.manifest or len(tasks) > 1:
        atomic_write_text(output_dir / "manifest.json", json.dumps(summary, indent=2))
    print(f"[done] mode={mode} style={style_setting} | {summary['succeeded']}/{summary['total']} ok ({summary['videos']} videos, {summary['photos']} photos, {summary['failed']} failed) in {summary['wall_seconds']}s | {summary['total_mb']} MB")
    if fail:
        for e in fail[:10]:
            print(f"[fail] {e.get('kind')}/{e.get('style')} #{e.get('index')}: {e.get('error')}", file=sys.stderr)
        if args.strict or len(fail) == len(results):
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
