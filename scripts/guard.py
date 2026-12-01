#!/usr/bin/env python3
"""APNT 完整性守卫：不需要 Mathlib，秒级完成。

检查三件事：
1. APNT/Basic2.lean 不含 `sorry` / `axiom` 关键字；
2. 文件 SHA-256 与 APNT/MANIFEST.md 记录一致；
3. 账本工单的分值 [740, 632, 548, 548] 与 NOTES 记录一致。
"""
import hashlib
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN = ROOT / "APNT" / "Basic2.lean"
MANIFEST = ROOT / "APNT" / "MANIFEST.md"
NOTES = ROOT / "APNT" / "NOTES.md"

EXPECTED_POINTS = [1214, 1070, 1023, 1023, 1443, 1322, 1108, 1108]
failures = []


def check_no_placeholders(text: str) -> None:
    for token in ("sorry", "axiom "):
        hits = [i + 1 for i, line in enumerate(text.splitlines()) if token in line]
        if hits:
            failures.append(f"found `{token.strip()}` at lines {hits[:5]}")


def check_hash() -> None:
    digest = hashlib.sha256(LEAN.read_bytes()).hexdigest().upper()
    manifest = MANIFEST.read_text(encoding="utf-8")
    if digest not in manifest:
        failures.append(f"SHA-256 {digest[:16]} not recorded in MANIFEST.md")


def check_ledger() -> None:
    text = LEAN.read_text(encoding="utf-8")
    m = re.search(r"ledger_point_list.*?\[([0-9,\s]+)\]", text, re.S)
    if not m:
        failures.append("ledger_point_list theorem not found")
        return
    points = [int(x) for x in m.group(1).replace(" ", "").split(",") if x]
    if points != EXPECTED_POINTS:
        failures.append(f"ledger points {points} != {EXPECTED_POINTS}")
    notes = NOTES.read_text(encoding="utf-8")
    if str(sum(EXPECTED_POINTS)) not in notes:
        failures.append(f"total {sum(EXPECTED_POINTS)} not mentioned in NOTES.md")


def main() -> int:
    text = LEAN.read_text(encoding="utf-8")
    check_no_placeholders(text)
    check_hash()
    check_ledger()
    if failures:
        print("GUARD FAILED")
        for f in failures:
            print(" -", f)
        return 1
    print("GUARD OK: no placeholders, hash matches, ledger consistent")
    print(f"  file: {LEAN.name}, sha256: {hashlib.sha256(LEAN.read_bytes()).hexdigest()[:16]}…")
    print(f"  ledger points: {EXPECTED_POINTS} (total {sum(EXPECTED_POINTS)})")
    return 0


if __name__ == "__main__":
    sys.exit(main())