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

GOALS = ROOT / "RealityCheck" / "Goals.lean"

NUM = r'\(?(-?\d+)\)?'
ROW = re.compile(
    r'^\s*t "(\w+)" \.(\w+) "([^"]*)" "([^"]*)" "([^"]*)"\s*"([^"]*)"'
    r'(?: \(\.interval "([^"]*)" ' + NUM + ' ' + NUM + r'\))?,?\s*$'
)


def entries(text):
    """Each target as one string: its `t "..."` line joined with the lines that continue it."""
    out = []
    for line in text.splitlines():
        if re.match(r'^\s*t "', line):
            out.append(line)
        elif out and re.match(r'^\s+"', line) and not out[-1].rstrip().endswith(","):
            out[-1] += " " + line.strip()
    return out


def goal_ids_and_ranges():
    src = GOALS.read_text(encoding="utf-8")
    ids = re.findall(r'\| ([A-Z]\d+)', src.split("inductive TId where")[1].split("deriving")[0])
    ranges = {k: (a, b) for k, a, b in re.findall(r'\| \.(\w+) => \((-?\d+), (-?\d+)\)', src)}
    stated = set(re.findall(r'^  \| \.(\w+), m =>', src, re.M))
    return ids, ranges, stated


def read_targets():
    rows, ids = [], set()
    goal_ids, ranges, stated = goal_ids_and_ranges()
    for line in entries(SRC.read_text(encoding="utf-8")):
        m = ROW.match(line)
        if not m:
            sys.exit(f"can't read this target in {SRC.name}:\n{line}")
        tid, area, observed, measured, via, test, unit, lo, hi = m.groups()
        if tid not in goal_ids or tid not in stated:
            sys.exit(f"target {tid} has no Lean goal in {GOALS.name} (add it to TId and Statement)")
        if unit and ranges.get(tid) != (lo, hi):
            sys.exit(f"target {tid}: its range in {SRC.name} ({lo}, {hi}) differs from {GOALS.name} {ranges.get(tid)}")
        if tid in ids:
            sys.exit(f"target id {tid} is used twice")
        if area not in dict(AREAS):
            sys.exit(f"target {tid} names an unknown area .{area}")
        if unit and int(lo) > int(hi):
            sys.exit(f"target {tid}: its interval is empty")
        ids.add(tid)
        rows.append(dict(id=tid, area=area, observed=observed, measured=measured, via=via, test=test,
                         unit=unit, lo=lo, hi=hi))
    missing = [i for i in goal_ids if i not in ids]
    if missing:
        sys.exit(f"{GOALS.name} has goals for ids that aren't targets: {missing}")
    return rows


def render(rows):
    out = [
        "# The targets",
        "",
        "Written by `scripts/targets_md.py` from [RealityCheck/Targets.lean](RealityCheck/Targets.lean); "
        "edit that file, not this one.",
        "",
        f"{len(rows)} targets. Each has a goal a theory can prove in Lean: **To pass** says it in words, and "
        "[RealityCheck/Goals.lean](RealityCheck/Goals.lean) states it exactly, about the pieces a theory hands "
        "over ([RealityCheck/Model.lean](RealityCheck/Model.lean)). A target counts as met only with a proof of "
        "that goal, which Lean checks.",
        "",
        "**Raw** means read off the experiment; **fitted** means the number passed through another theory's model "
        "on the way, so a different theory should refit the raw data before claiming a match. A **range** is a "
        "number the theory must predict, in the unit given.",
    ]
    for key, title in AREAS:
        here = [r for r in rows if r["area"] == key]
        if not here:
            continue
        out += ["", f"## {title}", "",
                "| Id | What is observed | Measured | How it was got | To pass | Range |",
                "|---|---|---|---|---|---|"]
        for r in here:
            rng = f"{r['lo']} to {r['hi']} ({r['unit']})" if r["unit"] else ""
            out.append(f"| {r['id']} | {r['observed']} | {r['measured']} | {r['via']} | {r['test']} | {rng} |")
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
