#!/usr/bin/env python3
"""Write TARGETS.md and data/targets.json from RealityCheck/Targets.lean, so the list people and agents read is
the list Lean runs.

    python3 scripts/targets_md.py          # rewrite TARGETS.md and data/targets.json
    python3 scripts/targets_md.py --check  # fail if either is out of date (CI runs this)
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "RealityCheck" / "Targets.lean"
OVERLAP = ROOT / "RealityCheck" / "Overlap.lean"
BASIC = ROOT / "RealityCheck" / "Basic.lean"
THEORIES = ROOT / "Theories"
OUT = ROOT / "TARGETS.md"
DATA = ROOT / "data" / "targets.json"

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
HEAD = re.compile(r'\(?t "(\w+)" \.(\w+) \[([^\]]*)\] \.([SWD]) ' + STR + r'\s*' + STR + r'\s*' + STR + r'\s*' + STR)
GOAL = re.compile(r'\(goal := \.interval "([^"]*)" \(?(-?\d+)\)? \(?(-?\d+)\)?\)')
OWN = re.compile(r'\(own := \[([^\]]*)\]\)')
PROV = re.compile(r'\(provisional := ' + STR + r'\)')
WEAK = re.compile(r'\(weak := ' + STR + r'\)')
RETIRE = re.compile(r'\)\.retire\s*' + STR)

FORMS = {"S": "structure", "W": "window", "D": "derived number"}

# Proposed, awaiting approval: not targets, not counted, no ids taken until approved. Empty since Dec 17, 2026, when
# the two held here (M13, G12) were added as targets; a new proposal goes here as (id, kind, words).
PROPOSED = []


# Proposed overlap requirements, awaiting approval: not in the tier, not counted, no ids taken until approved.
PROPOSED_OVERLAP = [
    ("O4", "Gravity, quantum, heat and information", "Black hole evaporation keeps information: a black hole "
     "that forms and radiates away takes a definite starting state to a definite final state, as T4 asks of every "
     "isolated system. Grounded in Hawking's 1976 argument that it does not, and Page's 1993 curve for what "
     "keeping it would look like; no black hole has been seen to evaporate."),
    ("O5", "Gravity, quantum", "The gravity of a mass in a superposition of two places: the theory says what a "
     "nearby test mass feels, and whether two such masses become entangled through gravity alone. Experiments "
     "are proposed (Bose et al. 2017; Marletto and Vedral 2017) and none has been done, so today it is a "
     "consistency requirement; a result would make it an experimental target."),
    ("O6", "Gravity, quantum, particles", "At energies far below the Planck energy the theory gives general "
     "relativity's quantum corrections as an ordinary effective field theory does (Donoghue 1994), for instance "
     "the leading correction to Newton's potential. A calculation, far too small to measure."),
]


def domains():
    """The domains, in order, as (key, title), read from Basic.lean."""
    src = BASIC.read_text(encoding="utf-8")
    keys = re.findall(r'\| (\w+)', src.split("inductive Domain where")[1].split("deriving")[0])
    titles = dict(re.findall(r'\| \.(\w+) => "([^"]*)"', src.split("def Domain.title")[1].split("def Domain.all")[0]))
    order = re.findall(r'\.(\w+)', src.split("def Domain.all : List Domain :=")[1].split("]")[0])
    if sorted(keys) != sorted(order) or set(keys) != set(titles):
        sys.exit(f"{BASIC.name}: Domain, Domain.title and Domain.all don't list the same domains")
    return [(k, titles[k]) for k in order]


def tags(text, known, where):
    """A `[.a, .b]` list of domains as keys, each checked to be a real domain."""
    out = re.findall(r'\.(\w+)', text)
    for k in out:
        if k not in known:
            sys.exit(f"{where} names an unknown domain .{k}")
    if len(set(out)) != len(out):
        sys.exit(f"{where} lists a domain twice")
    return out


def read_overlap(known):
    """The overlap tier, read from Overlap.lean: (id, meets, title, requirement, grounded, sources)."""
    body = OVERLAP.read_text(encoding="utf-8").split("def overlapTier : List Overlap := [", 1)[1]
    pat = re.compile(r'o "(\w+)" \[([^\]]*)\] ' + STR + r'\s*' + STR + r'\s*' + STR + r'\s*' + STR)
    rows = []
    for m in pat.finditer(body):
        oid, meets = m.group(1), tags(m.group(2), known, f"overlap requirement {m.group(1)}")
        if not re.fullmatch(r'O\d+', oid):
            sys.exit(f"overlap requirement {oid}: ids in the overlap tier are O1, O2, ...")
        if "not a measurement" not in m.group(5):
            sys.exit(f"overlap requirement {oid} must say plainly that it is not a measurement")
        if len(meets) < 2:
            sys.exit(f"overlap requirement {oid} must be where at least two domains meet")
        rows.append((oid, meets) + tuple(unq(x) for x in m.groups()[2:]))
    if len(rows) != len(re.findall(r'^\s*o "', body, re.M)):
        sys.exit(f"can't read every requirement in {OVERLAP.name}")
    if len({r[0] for r in rows}) != len(rows):
        sys.exit("an overlap id is used twice")
    return rows


def check_sheets(known, counts, overlap_ids):
    """Every sample sheet declares real domains that hold targets, or claims to unify; overlap answers name real
    requirements. (Lean already rejects a domain that doesn't exist; this says so in plain words and catches an
    empty or duplicated declaration.)"""
    for f in sorted(THEORIES.glob("*.lean")):
        src = f.read_text(encoding="utf-8")
        m = re.search(r'^  domains := \[([^\]]*)\]', src, re.M)
        unifies = re.search(r'^  unifies := true', src, re.M)
        if f.stem == "Blank":
            continue
        if not m and not unifies:
            sys.exit(f"{f.name} declares no domains: add `domains := [...]` or `unifies := true`")
        if m:
            ds = tags(m.group(1), known, f.name)
            if not ds:
                sys.exit(f"{f.name} declares an empty list of domains")
            if not any(counts[d] for d in ds):
                sys.exit(f"{f.name} declares only domains with no targets")
        ov = re.search(r'^  overlap := \[(.*?)\],\n', src, re.M | re.S)
        for oid in re.findall(r'id := "(\w+)"', ov.group(1)) if ov else []:
            if oid not in overlap_ids:
                sys.exit(f"{f.name}: its overlap answers name {oid}, which is not an overlap requirement")
        if ov and not unifies:
            sys.exit(f"{f.name} answers the overlap tier without `unifies := true`")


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
        tid, area, doms, form, observed, measured, via, test = m.groups()
        doms = tags(doms, dict(domains()), f"target {tid}")
        if not doms:
            sys.exit(f"target {tid} has no domain: tag it with at least one (docs/DOMAINS.md)")
        rest = chunk[m.end():]
        g, o, pv, rt, wk = GOAL.search(rest), OWN.search(rest), PROV.search(rest), RETIRE.search(rest), WEAK.search(rest)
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
        rows.append(dict(id=tid, area=area, domains=doms, form=form, observed=unq(observed), measured=unq(measured),
                         via=unq(via), test=unq(test), unit=unit, lo=lo, hi=hi,
                         own=re.findall(r'"([^"]*)"', o.group(1)) if o else [],
                         provisional=unq(pv.group(1)) if pv else "",
                         weak=unq(wk.group(1)) if wk else "",
                         retired=unq(rt.group(1)) if rt else ""))
    missing = [i for i in goal_ids if i not in ids]
    if missing:
        sys.exit(f"{GOALS.name} has goals for ids that aren't targets: {missing}")
    return rows


def render(rows):
    live = [r for r in rows if not r["retired"]]
    gone = [r for r in rows if r["retired"]]
    doms = domains()
    dtitle = dict(doms)
    counts = {k: sum(1 for r in live if k in r["domains"]) for k, _ in doms}
    empty = [k for k, n in counts.items() if not n]
    if empty:
        sys.exit(f"domains with no target: {empty}")
    overlap = read_overlap(dtitle)
    if any(o[0] in {r["id"] for r in rows} for o in overlap):
        sys.exit("an overlap id clashes with a target id")
    check_sheets(dtitle, counts, {o[0] for o in overlap})
    out = [
        "# The targets",
        "",
        "Written by `scripts/targets_md.py` from [RealityCheck/Targets.lean](RealityCheck/Targets.lean); "
        "edit that file, not this one.",
        "",
        f"{len(live)} targets count. Each has a goal a theory can prove in Lean: **To pass** says it in words, and "
        "[RealityCheck/Goals.lean](RealityCheck/Goals.lean) states it exactly, about the pieces a theory hands "
        "over ([RealityCheck/Model.lean](RealityCheck/Model.lean)). A target counts as met only with a proof of "
        "that goal, which Lean checks. The targets were audited against their sources in December 2026 "
        "([docs/TARGET-AUDIT.md](docs/TARGET-AUDIT.md)); those added on Dec 17 were each read in the source named on "
        "them, and [docs/CURATION.md](docs/CURATION.md) says why each is here.",
        "",
        "Which results a theory predicted before they were measured, and which were measured first: "
        "[docs/PREDICTIONS.md](docs/PREDICTIONS.md).",
        "",
        "Every target placed on a grid of regimes of nature (slow or fast, classical or quantum, with or without "
        "gravity), to show where the list has measurements and where it has gaps: [docs/REGIMES.md](docs/REGIMES.md).",
        "",
        "**Form** says what kind of goal it is. A **structure** goal is an exact statement about the theory's "
        "pieces. A **window** goal holds a measured tolerance or bound inside the statement. A **derived number** "
        "is a number the theory must work out from measured inputs it declares, by a formula, with a Lean proof "
        "that it lands in the range; the target's own measurement can't be one of the inputs.",
        "",
        "**How it was got** opens with `raw:` (read off the experiment), `bound:` (a limit, nothing seen) or "
        "`inferred through …:` (the number passed through another theory's model on the way, so a different "
        "theory may refit the raw data and answer \"does not apply\"). A note marked **Provisional** says which "
        "part of the target still waits on a source being re-opened. A note marked **Weak** (review of Dec 8, 2026) "
        "says how the goal can be passed by writing the answer into a piece: a proof of a weak goal, or of a derived "
        "number, counts only when the answer says where its pieces are built from the theory's own starting points, "
        "and the lookup table in [examples/Cheater.lean](examples/Cheater.lean) checks in CI that every goal it can "
        "meet that way is marked.",
        "",
        "**Domains** says which domains of physics the target belongs to; a target can sit in more than one. A "
        "theory is graded on the targets in the domains it declares, and the rest are shown as outside its domain "
        "([docs/DOMAINS.md](docs/DOMAINS.md) has the rule for choosing them and for scoring). The sections below "
        "are the list's own grouping, kept as it was; the domains are the tags.",
        "",
        "| Domain | Targets in it | Which |",
        "|---|---|---|",
    ]
    for k, title in doms:
        out.append(f"| {title} | {counts[k]} | " + ", ".join(r["id"] for r in live if k in r["domains"]) + " |")
    out += ["",
            f"{sum(1 for r in live if len(r['domains']) > 1)} of the {len(live)} targets sit in more than one domain, "
            f"so the counts add up to more than {len(live)}. The [overlap tier](#overlap-tier-consistency-requirements-"
            "not-measurements) at the end is separate: consistency requirements for where domains meet, which are "
            "not measurements and are never counted."]
    for key, title in AREAS:
        here = [r for r in live if r["area"] == key]
        if not here:
            continue
        out += ["", f"## {title}", "",
                "| Id | Domains | Form | What is observed | Measured | How it was got | To pass | Range |",
                "|---|---|---|---|---|---|---|---|"]
        for r in here:
            rng = f"{r['lo']} to {r['hi']} ({r['unit']})" if r["unit"] else ""
            test = r["test"]
            if r["own"]:
                test += " Can't be used as inputs: " + ", ".join(f"`{x}`" for x in r["own"]) + "."
            if r["provisional"]:
                test += " **Provisional:** " + r["provisional"]
            if r["weak"]:
                test += " **Weak:** " + r["weak"]
            out.append(f"| {r['id']} | {', '.join(dtitle[k] for k in r['domains'])} | {FORMS[r['form']]} | {r['observed']} | {r['measured']} | {r['via']} | "
                       f"{test} | {rng} |")
    out += ["", "## Merged targets", "",
            "These ids are kept and never reused. They no longer count, and nothing can meet them.", "",
            "| Id | What was observed | What happened |", "|---|---|---|"]
    for r in gone:
        out.append(f"| {r['id']} | {r['observed']} | {r['retired']} |")
    out += ["", "## Proposed, awaiting approval", "",
            "Not targets. None of these counts, and no id is taken until the owner says yes. The measured results "
            "looked at and not added are listed, each with its reason, in [docs/CURATION.md](docs/CURATION.md) and "
            "[docs/REGIMES.md](docs/REGIMES.md#still-proposed-with-the-reason-each-was-not-added).", ""]
    if PROPOSED:
        out += ["| Proposed id | Kind | What it would say |", "|---|---|---|"]
        for pid, kind, words in PROPOSED:
            out.append(f"| {pid} | {kind} | {words} |")
    else:
        out.append("None at present.")
    out += ["", "## Overlap tier: consistency requirements, not measurements", "",
            "Written from [RealityCheck/Overlap.lean](RealityCheck/Overlap.lean). **Nothing in this section is an "
            "experimental target, and nothing in it counts toward any experimental score.** These are consistency "
            "requirements for where domains meet and data is scarce or absent. Each says what it is grounded in. "
            "They have their own ids (O1, O2, ...), and only a theory that claims to unify everything is asked for "
            "them; its page shows them apart from its score. None has a Lean goal yet, so none can be shown as met.",
            "",
            "| Id | Where domains meet | The requirement | What it is grounded in | Sources |", "|---|---|---|---|---|"]
    for oid, meets, title, req, grounded, sources in overlap:
        out.append(f"| {oid} | **{title}** ({', '.join(dtitle[k] for k in meets)}) | {req} | {grounded} | {sources} |")
    out += ["", "### Proposed for the overlap tier, awaiting approval", "",
            "Not in the tier. None of these is asked of any theory, and no id is taken until the owner says yes.", "",
            "| Proposed id | Where domains meet | What it would ask |", "|---|---|---|"]
    for pid, meets, words in PROPOSED_OVERLAP:
        out.append(f"| {pid} | {meets} | {words} |")
    return "\n".join(out) + "\n"


def via_kind(via):
    """How the number was got: raw, bound or inferred (the word the via line opens with)."""
    for k in ("raw", "bound", "inferred"):
        if via.startswith(k):
            return k
    return "other"


def render_json(rows):
    """The same list as one JSON file, for a program or an agent to load. Text is as written in Targets.lean."""
    keep = []
    for r in rows:
        d = {k: v.replace("\\|", "|") if isinstance(v, str) else v for k, v in r.items()}
        d["via_kind"] = via_kind(d["via"])
        d["window"] = {"unit": d.pop("unit"), "lo": int(d.pop("lo")), "hi": int(d.pop("hi"))} if r["unit"] else None
        if not r["unit"]:
            d.pop("unit"), d.pop("lo"), d.pop("hi")
        keep.append(d)
    head = {"source": "RealityCheck/Targets.lean", "written_by": "scripts/targets_md.py", "targets": keep}
    return json.dumps(head, ensure_ascii=False, indent=1) + "\n"


def main():
    rows = read_targets()
    outs = [(OUT, render(rows)), (DATA, render_json(rows))]
    if "--check" in sys.argv:
        stale = [p.relative_to(ROOT).as_posix() for p, t in outs if not p.exists() or p.read_text(encoding="utf-8") != t]
        if stale:
            sys.exit(", ".join(stale) + " out of date: run python3 scripts/targets_md.py")
        print("TARGETS.md and data/targets.json are current")
        return
    for p, t in outs:
        p.parent.mkdir(exist_ok=True)
        p.write_text(t, encoding="utf-8")
        print(f"wrote {p.relative_to(ROOT).as_posix()}")


if __name__ == "__main__":
    main()
