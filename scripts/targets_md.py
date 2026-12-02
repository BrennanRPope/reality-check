#!/usr/bin/env python3
"""Write TARGETS.md from RealityCheck/Targets.lean, so the list people read is the list Lean runs.

    python3 scripts/targets_md.py          # rewrite TARGETS.md
    python3 scripts/targets_md.py --check  # fail if TARGETS.md is out of date (CI runs this)
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "RealityCheck" / "Targets.lean"
OUT = ROOT / "TARGETS.md"

AREAS = [
    ("matter", "Matter and particles"),
    ("forces", "Forces"),
    ("gravity", "Gravity"),
    ("light", "Light, the speed limit and moving frames"),
    ("quantum", "Quantum behaviour"),
    ("time", "Time, heat and information"),
    ("conservation", "What is conserved"),
    ("cosmos", "The universe as a whole"),
    ("numbers", "The numbers nature picked"),
]

ROW = re.compile(
    r'^\s*t "(\w+)" \.(\w+) "([^"]*)" "([^"]*)" "([^"]*)"'
    r'(?: \(\.interval "([^"]*)" (-?\d+) (-?\d+)\))?,?\s*$'
)


def read_targets():
    rows, ids = [], set()
    for line in SRC.read_text(encoding="utf-8").splitlines():
        if not re.match(r'^\s*t "', line):
            continue
        m = ROW.match(line)
        if not m:
            sys.exit(f"can't read this target line in {SRC.name}:\n{line}")
        tid, area, observed, measured, via, unit, lo, hi = m.groups()
        if tid in ids:
            sys.exit(f"target id {tid} is used twice")
        if area not in dict(AREAS):
            sys.exit(f"target {tid} names an unknown area .{area}")
        if unit and int(lo) > int(hi):
            sys.exit(f"target {tid}: its interval is empty")
        ids.add(tid)
        rows.append(dict(id=tid, area=area, observed=observed, measured=measured, via=via,
                         unit=unit, lo=lo, hi=hi))
    return rows


def render(rows):
    out = [
        "# The targets",
        "",
        "Written by `scripts/targets_md.py` from [RealityCheck/Targets.lean](RealityCheck/Targets.lean); "
        "edit that file, not this one.",
        "",
        f"{len(rows)} targets. **Raw** means read off the experiment; **fitted** means the number passed "
        "through another theory's model on the way, so a different theory should refit the raw data before "
        "claiming a match. A **range** is a number the theory must predict, in the unit given.",
    ]
    for key, title in AREAS:
        here = [r for r in rows if r["area"] == key]
        if not here:
            continue
        out += ["", f"## {title}", "", "| Id | What is observed | Measured | How it was got | Range |",
                "|---|---|---|---|---|"]
        for r in here:
            rng = f"{r['lo']} to {r['hi']} ({r['unit']})" if r["unit"] else ""
            out.append(f"| {r['id']} | {r['observed']} | {r['measured']} | {r['via']} | {rng} |")
    return "\n".join(out) + "\n"


def main():
    text = render(read_targets())
    if "--check" in sys.argv:
        if not OUT.exists() or OUT.read_text(encoding="utf-8") != text:
            sys.exit("TARGETS.md is out of date: run python3 scripts/targets_md.py")
        print("TARGETS.md is current")
        return
    OUT.write_text(text, encoding="utf-8")
    print(f"wrote {OUT.name}")


if __name__ == "__main__":
    main()
