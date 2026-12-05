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

STR = r'"((?:[^"\\]|\\.)*)"'
HEAD = re.compile(r'\(?t "(\w+)" \.(\w+) \.([SWD]) ' + STR + r'\s*' + STR + r'\s*' + STR + r'\s*' + STR)
GOAL = re.compile(r'\(goal := \.interval "([^"]*)" \(?(-?\d+)\)? \(?(-?\d+)\)?\)')
OWN = re.compile(r'\(own := \[([^\]]*)\]\)')
PROV = re.compile(r'\(provisional := ' + STR + r'\)')
RETIRE = re.compile(r'\)\.retire\s*' + STR)

FORMS = {"S": "structure", "W": "window", "D": "derived number"}

# Proposed, awaiting approval: not targets, not counted, no ids taken until approved.
PROPOSED = [
    ("G10", "Split from G6", "The orbit of the Hulse–Taylor pulsar shrinks at the rate gravitational waves would "
     "carry its energy away, as a number worked out from declared inputs. Until approved, G6 stays one target."),
    ("N6", "Split from F5", "The Higgs boson's mass as a multiple of the Z's (137057 to 137541, in units of 10⁻⁵), "
     "as a number no theory yet predicts. Until approved, F5 stays one target."),
    ("L7", "New; the owner wants it as a measurement (Dec 5, 2026)", "Mass lost against energy given off: when a "
     "silicon or sulfur nucleus gives off gamma rays after taking in a neutron, the mass it loses (weighed in a "
     "Penning trap) times c² matches the gamma rays' energy (measured by crystal diffraction): "
     "1 − Δmc²/E = (−1.4 ± 4.4) × 10⁻⁷ (Rainville et al., Nature 438, 1096, 2005)."),
    ("G11", "New; the audit says add", "The Cassini radar delay past the Sun: γ − 1 = (2.1 ± 2.3) × 10⁻⁵."),
    ("Q10", "New; the audit says add, lower priority", "Contextuality: 5.46 ± 0.04 against a bound of 4 for "
     "pre-existing values (Kirchmair et al. 2009)."),
    ("Q11", "New; the audit says add, with a note", "The muon's magnetic anomaly, measured value only: "
     "1 165 920 715 (145) × 10⁻¹²."),
    ("M13", "New; the audit says hold", "The number of light neutrino kinds, 2.996 ± 0.007, inferred through the "
     "Standard Model's Z line shape."),
    ("G12", "New; the audit says hold", "Gravity Probe B's geodetic drift, −6601.8 ± 18.3 milliarcseconds a year."),
]


def unq(x):
    return x.replace('\\"', '"').replace("|", "\\|")


def entries(text):
    """Each target's source text, from its `t "..."` to the next one."""
    body = text.split("def targets : List Target := [", 1)[1]
    starts = [m.start() for m in re.finditer(r'^\s*\(?t "', body, re.M)]
    return [body[a:b] for a, b in zip(starts, starts[1:] + [len(body)])]


def goal_ids_and_ranges():
    src = GOALS.read_text(encoding="utf-8")
    ids = re.findall(r'\| ([A-Z]\d+)', src.split("inductive TId where")[1].split("deriving")[0])
    ranges = {k: (a, b) for k, a, b in re.findall(r'\| \.(\w+) => \((-?\d+), (-?\d+)\)', src)}
    return ids, ranges


def read_targets():
    rows, ids = [], set()
    goal_ids, ranges = goal_ids_and_ranges()
    for chunk in entries(SRC.read_text(encoding="utf-8")):
        m = HEAD.search(chunk)
        if not m:
            sys.exit(f"can't read this target in {SRC.name}:\n{chunk[:200]}")
        tid, area, form, observed, measured, via, test = m.groups()
        rest = chunk[m.end():]
        g, o, pv, rt = GOAL.search(rest), OWN.search(rest), PROV.search(rest), RETIRE.search(rest)
        unit, lo, hi = g.groups() if g else ("", "", "")
        if tid not in goal_ids:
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
        rows.append(dict(id=tid, area=area, form=form, observed=unq(observed), measured=unq(measured),
                         via=unq(via), test=unq(test), unit=unit, lo=lo, hi=hi,
                         own=re.findall(r'"([^"]*)"', o.group(1)) if o else [],
                         provisional=unq(pv.group(1)) if pv else "",
                         retired=unq(rt.group(1)) if rt else ""))
    missing = [i for i in goal_ids if i not in ids]
    if missing:
        sys.exit(f"{GOALS.name} has goals for ids that aren't targets: {missing}")
    return rows


def render(rows):
    live = [r for r in rows if not r["retired"]]
    gone = [r for r in rows if r["retired"]]
    out = [
        "# The targets",
        "",
        "Written by `scripts/targets_md.py` from [RealityCheck/Targets.lean](RealityCheck/Targets.lean); "
        "edit that file, not this one.",
        "",
        f"{len(live)} targets count. Each has a goal a theory can prove in Lean: **To pass** says it in words, and "
        "[RealityCheck/Goals.lean](RealityCheck/Goals.lean) states it exactly, about the pieces a theory hands "
        "over ([RealityCheck/Model.lean](RealityCheck/Model.lean)). A target counts as met only with a proof of "
        "that goal, which Lean checks. Every target was audited in December 2026: see "
        "[docs/TARGET-AUDIT.md](docs/TARGET-AUDIT.md).",
        "",
        "Which results a theory predicted before they were measured, and which were measured first: "
        "[docs/PREDICTIONS.md](docs/PREDICTIONS.md).",
        "",
        "**Form** says what kind of goal it is. A **structure** goal is an exact statement about the theory's "
        "pieces. A **window** goal holds a measured tolerance or bound inside the statement. A **derived number** "
        "is a number the theory must work out from measured inputs it declares, by a formula, with a Lean proof "
        "that it lands in the range; the target's own measurement can't be one of the inputs.",
        "",
        "**How it was got** opens with `raw:` (read off the experiment), `bound:` (a limit, nothing seen) or "
        "`inferred through …:` (the number passed through another theory's model on the way, so a different "
        "theory may refit the raw data and answer \"does not apply\"). A note marked **Provisional** says which "
        "part of the target still waits on a source being re-opened.",
    ]
    for key, title in AREAS:
        here = [r for r in live if r["area"] == key]
        if not here:
            continue
        out += ["", f"## {title}", "",
                "| Id | Form | What is observed | Measured | How it was got | To pass | Range |",
                "|---|---|---|---|---|---|---|"]
        for r in here:
            rng = f"{r['lo']} to {r['hi']} ({r['unit']})" if r["unit"] else ""
            test = r["test"]
            if r["own"]:
                test += " Can't be used as inputs: " + ", ".join(f"`{x}`" for x in r["own"]) + "."
            if r["provisional"]:
                test += " **Provisional:** " + r["provisional"]
            out.append(f"| {r['id']} | {FORMS[r['form']]} | {r['observed']} | {r['measured']} | {r['via']} | "
                       f"{test} | {rng} |")
    out += ["", "## Merged targets", "",
            "These ids are kept and never reused. They no longer count, and nothing can meet them.", "",
            "| Id | What was observed | What happened |", "|---|---|---|"]
    for r in gone:
        out.append(f"| {r['id']} | {r['observed']} | {r['retired']} |")
    out += ["", "## Proposed, awaiting approval", "",
            "Not targets. None of these counts, and no id is taken until the owner says yes. The reasons are in "
            "[docs/TARGET-AUDIT.md](docs/TARGET-AUDIT.md).", "",
            "| Proposed id | Kind | What it would say |", "|---|---|---|"]
    for pid, kind, words in PROPOSED:
        out.append(f"| {pid} | {kind} | {words} |")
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
