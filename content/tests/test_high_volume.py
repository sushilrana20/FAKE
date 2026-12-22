#!/usr/bin/env python3
"""Automated test suite covering TC-01 through TC-20 for all 4 creative styles."""

from __future__ import annotations

import argparse
import concurrent.futures
import io
import json
import os
import subprocess
import sys
import tempfile
import time
import urllib.error
from datetime import date, datetime, timezone
from pathlib import Path
from unittest import mock

from PIL import Image, ImageDraw

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import generate_video as gv  # noqa: E402

STRESS_POSTS = [
    {
        "category": "EXTREME URL",
        "hook": "Check https://superlongdomainname.example.com/articles/wrapping-unbreakable-strings",
        "body": "Line one.\n\nLine two with SUPERLONGTOKENABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789.",
        "cta": "Save & share this today!",
        "hashtags": "#Test #Wrap",
        "accent": "#FFFFFF",
        "accent2": "#6366F1",
    },
    {
        "category": "UNICODE",
        "hook": "Café résumé naïve — 100% focus, €10 value",
        "body": "Smart quotes “hello”, em—dashes, ellipsis… and symbols ± × ÷.",
        "cta": "Follow @YourBrand",
        "hashtags": "#Unicode #I18n",
        "accent": "#0A0",
    },
    {
        "category": "LONG BODY",
        "hook": "A long tip designed to stress-test auto font shrinking across all styles.",
        "body": " ".join(["Consistency compounds faster than talent when you show up daily."] * 12),
        "cta": "Bookmark & follow for daily posts.",
        "hashtags": "#LongText #AutoFit",
        "accent": "NOT_A_HEX",
    },
    {
        "category": "SHORT",
        "hook": "Ship it.",
        "body": "Done > perfect.",
        "cta": "Follow.",
        "hashtags": "#Ship",
        "accent": "#10B981",
    },
    {"category": "", "hook": None, "body": 12345, "cta": "", "hashtags": None, "accent": None},
]


def run_unit_checks() -> list[str]:
    passed = []
    assert gv.normalize_hex_color("#0f8") == "#00FF88"
    assert gv.normalize_hex_color("invalid") == "#6366F1"
    passed.append("TC-01")

    assert gv.contrast_text_rgba((255, 255, 255)) == (15, 23, 42, 255)
    assert gv.contrast_text_rgba((10, 14, 28)) == (255, 255, 255, 255)
    passed.append("TC-02")

    cfg = gv.normalize_config({"fps": 0, "duration_seconds": -99, "mode": "bad", "style": "unknown", "photo_file_format": "jpeg"})
    assert cfg["fps"] == 1 and cfg["duration_seconds"] == 2.0 and cfg["mode"] == "both" and cfg["style"] == "rotate" and cfg["photo_file_format"] == "jpg"
    passed.append("TC-03")

    clean = gv.sanitize_post({"category": "\x00hi", "hook": None, "body": "a" * 5000})
    assert clean["category"] == "HI" and clean["hook"] and len(clean["body"]) <= 800
    passed.append("TC-04")

    fp = gv.find_font_path(gv.BOLD_FONT_CANDIDATES)
    d = ImageDraw.Draw(Image.new("RGB", (600, 600)))
    font, lines, _ = gv.fit_text_block(d, "A" * 180 + " https://example.com/" + "seg" * 20, fp, 64, 20, 400, 300)
    assert lines and max(d.textlength(l, font=font) for l in lines) <= 401
    passed.append("TC-05")

    res = gv.resolve_background_photo({"image": "../../etc/passwd"})
    assert res is None or str(res).startswith(str(ROOT.resolve()))
    passed.append("TC-06")

    with tempfile.TemporaryDirectory() as td:
        empty = Path(td) / "empty.mp3"
        empty.write_bytes(b"")
        assert gv.probe_has_audio(empty) is False
        passed.append("TC-07")
        bad = Path(td) / "bad.jpg"
        bad.write_bytes(b"not-an-image")
        assert gv.load_background_photo(bad, 1080, 1080, (99, 102, 241)) is None
        passed.append("TC-08")

        bg = Path(td) / "bg.jpg"
        Image.new("RGB", (1600, 900), (40, 90, 140)).save(bg, format="JPEG")
        for fmt, (w, h) in gv.FORMATS.items():
            out = gv.load_background_photo(bg, w, h, (99, 102, 241))
            assert out is not None and out.size == (w, h) and out.mode == "RGB", fmt
        passed.append("TC-09")

    assert date(2025, 1, 1).toordinal() == date(2024, 12, 31).toordinal() + 1
    assert [gv.resolve_style("rotate", i) for i in range(4)] == list(gv.STYLES)
    passed.append("TC-11")

    gcfg = gv.normalize_config({"gemini_model": "gemini-2.5-flash", "niche": "tech"})
    def fail_500(req, timeout=25):
        assert req.get_header("X-goog-api-key") == "test-key" and "key=" not in req.full_url
        raise urllib.error.HTTPError(req.full_url, 500, "err", {}, io.BytesIO(b""))
    with mock.patch.dict(os.environ, {"GEMINI_API_KEY": "test-key"}), mock.patch("urllib.request.urlopen", side_effect=fail_500), mock.patch("time.sleep"):
        assert gv.fetch_gemini_post(gcfg, "2026-12-22") is None
    passed.append("TC-12")

    with tempfile.TemporaryDirectory() as td:
        p, c = Path(td) / "wrong.jpg", Path(td) / "wrong.txt"
        Image.new("RGB", (100, 100), (0, 0, 0)).save(p, format="PNG")
        c.write_text("cap", encoding="utf-8")
        try:
            gv.verify_photo_outputs(p, c, 100, 100, "jpg")
            raise AssertionError("Expected format mismatch error")
        except RuntimeError:
            pass
    passed.append("TC-13")
    return passed


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=16)
    ap.add_argument("--duration", type=float, default=4.0)
    ap.add_argument("--workers", type=int, default=2)
    args = ap.parse_args()

    passed = run_unit_checks()
    with tempfile.TemporaryDirectory() as td:
        out = Path(td)
        now = datetime.now(timezone.utc)

        # TC-14: Short 2s video across cyber style
        short_cfg = gv.normalize_config({"fps": 30, "duration_seconds": 2.0, "preset": "veryfast"})
        short_res = gv.build_video(short_cfg, gv.sanitize_post(STRESS_POSTS[3]), now, "vertical", "cyber", "01", out / "s2", 9001, do_verify=True)
        passed.append("TC-14")

        # TC-15: Long 30s video across aurora style
        long_cfg = gv.normalize_config({"fps": 30, "duration_seconds": 30.0, "preset": "veryfast"})
        long_res = gv.build_video(long_cfg, gv.sanitize_post(STRESS_POSTS[2]), now, "vertical", "aurora", "02", out / "l30", 9999, do_verify=True)
        passed.append("TC-15")

        # TC-16: Orphan cleanup on FFmpeg failure
        fail_dir = out / "orphan"
        fail_dir.mkdir()
        class DeadProc:
            def __init__(self, *a, **kw): self.stdin = io.BytesIO()
            def poll(self): return 1
            def wait(self): return 1
            def kill(self): pass
        with mock.patch("subprocess.Popen", side_effect=DeadProc):
            try:
                gv.build_video(short_cfg, gv.sanitize_post(STRESS_POSTS[3]), now, "vertical", "editorial", "03", fail_dir, 1)
                raise AssertionError("Expected RuntimeError")
            except RuntimeError:
                pass
        assert list(fail_dir.iterdir()) == []
        passed.append("TC-16")

        # TC-17: End-to-end CLI photo-only across all 4 styles
        cli_dir = out / "cli_photo"
        cli = subprocess.run(
            [sys.executable, str(ROOT / "generate_video.py"), "--mode", "photo", "--style", "rotate", "--batch-count", "4", "--photo-formats", "portrait", "--photo-ext", "jpg", "--output-dir", str(cli_dir), "--verify", "--manifest", "--strict", "--no-ai"],
            capture_output=True, text=True, timeout=60, check=False,
        )
        assert cli.returncode == 0, cli.stderr
        assert len(list(cli_dir.glob("daily_photo_*.jpg"))) == 4
        assert len(list(cli_dir.glob("*.mp4"))) == 0
        passed.append("TC-17")

        # TC-19: All 4 creative styles verified as standalone photos across all 4 formats
        for s_idx, st in enumerate(gv.STYLES):
            for fmt in ("vertical", "portrait", "square", "landscape"):
                gv.build_photo(gv.normalize_config({"photo_file_format": "png"}), gv.sanitize_post(STRESS_POSTS[s_idx]), now, fmt, st, f"{s_idx+1:02d}", out / "matrix", None, do_verify=True)
        passed.append("TC-19")

        # TC-10, TC-18, TC-20: High-volume parallel batch across all 4 styles & 4 formats
        bcfg = gv.normalize_config({"fps": 30, "duration_seconds": args.duration, "preset": "veryfast", "crf": 24})
        all_fmts = ["vertical", "portrait", "square", "landscape"]
        t0 = time.perf_counter()
        batch_dir = out / "batch"
        with tempfile.TemporaryDirectory() as shared_tmp:
            wav = Path(shared_tmp) / "shared.wav"
            gv.generate_ambient_wav(wav, args.duration)
            tasks, idx = [], 1
            for i in range(args.count):
                post = gv.sanitize_post(STRESS_POSTS[i % len(STRESS_POSTS)])
                fmt = all_fmts[i % len(all_fmts)]
                st = gv.STYLES[i % len(gv.STYLES)]
                num = f"{(i % 99) + 1:02d}"
                pcfg = dict(bcfg, photo_file_format="jpg" if i % 2 else "png")
                tasks.append(("video", bcfg, post, now.isoformat(), fmt, st, num, str(batch_dir), idx, str(wav), True)); idx += 1
                tasks.append(("photo", pcfg, post, now.isoformat(), fmt, st, num, str(batch_dir), idx, None, True)); idx += 1
            with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as pool:
                results = list(pool.map(gv._render_worker, tasks))
        wall = time.perf_counter() - t0
        assert not list(batch_dir.glob(".tmp_*")), "Leftover .tmp_* files found"
        ok = [r for r in results if r["status"] == "ok"]
        fail = [r for r in results if r["status"] != "ok"]
        assert len({r["file"] for r in ok}) == len(ok), "Duplicate filenames found"
        if not fail:
            passed.extend(["TC-10", "TC-18", "TC-20"])

    report = {
        "passed_test_cases": sorted(passed),
        "short_2s": short_res,
        "long_30s": long_res,
        "batch": {
            "pairs": args.count,
            "total_jobs": len(results),
            "succeeded": len(ok),
            "failed": len(fail),
            "workers": args.workers,
            "wall_seconds": round(wall, 3),
            "items_per_minute": round((len(ok) / max(wall, 0.001)) * 60.0, 2),
            "total_mb": round(sum(r["bytes"] for r in ok) / (1024 * 1024), 2),
            "failures": fail,
        },
    }
    (ROOT / "stress_report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 1 if fail else 0


if __name__ == "__main__":
    raise SystemExit(main())
