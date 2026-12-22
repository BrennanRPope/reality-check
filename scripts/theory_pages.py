#!/usr/bin/env python3
"""Write a score page for each sample theory, and an index comparing them, into theory-pages/.

    python3 scripts/theory_pages.py --json-dir DIR [--list theory-pages/theories.tsv] [--out theory-pages]

DIR holds one run JSON per theory, named after its Lean identifier (newton.json, ...). Each theory gets
theory-pages/<slug>/README.md and reality-check.svg; theory-pages/README.md lists them all side by side.
The Theory pages workflow runs this on every change to the theories or the targets and commits the result.
"""
import argparse
import csv
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from compare import chart, table, tally  # noqa: E402
from report import page, svg, write_swatches  # noqa: E402

RC_LIVE = "https://github.com/BrennanRPope/root-composition/blob/reality-check-results/REALITY-CHECK.md"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json-dir", required=True)
    ap.add_argument("--list", default="theory-pages/theories.tsv")
    ap.add_argument("--out", default="theory-pages")
    args = ap.parse_args()
    out = pathlib.Path(args.out)
    with open(args.list, encoding="utf-8") as f:
        items = list(csv.DictReader(f, delimiter="\t"))
    groups = {"past": [], "leading": []}
    for it in items:
        data = json.loads((pathlib.Path(args.json_dir) / f"{it['ident']}.json").read_text(encoding="utf-8"))
        labels = {e["key"]: e["label"] for e in data["evidence"]}
        d = out / it["slug"]
        d.mkdir(parents=True, exist_ok=True)
        text = page(data, labels).replace(" This page is written by Reality Check's workflow on every run.",
                                          " This page is written by the Theory pages workflow from "
                                          f"[the answer sheet](../../Theories/{it['file']}.lean).")
        (d / "README.md").write_text(text, encoding="utf-8")
        (d / "reality-check.svg").write_text(svg(data, labels), encoding="utf-8")
        write_swatches(d)
        groups[it["era"]].append((it, data))
    allruns = [data for g in ("past", "leading") for _, data in groups[g]]
    rows, shown, labels = tally(allruns)
    (out / "compare.svg").write_text(chart(rows, shown, labels), encoding="utf-8")
    lines = [
        "# Theories run against Reality Check",
        "",
        "How far each theory gets on the targets in [TARGETS.md](../TARGETS.md), under one rule for all: a target "
        "counts as met only when the theory proves its goal in Lean from its own starting points (Derived). Every "
        "answer also carries a label. **Not yet in Lean** means the theory is known to give this, derived in the "
        "published literature the answer names, and nobody has formalized it here: that is different from "
        "**Ruled out**, where the theory gets it wrong. **Input** is a measured constant the theory takes as given. "
        "The others are Partly derived, Adapted (made to fit), Unproven (leaned on without proof), Does not apply "
        "(the number is inferred through another theory's model) and Not yet.",
        "",
        "**Each theory is graded on what it claims to cover** ([docs/DOMAINS.md](../docs/DOMAINS.md)). Every target "
        "is tagged with one or more of seven domains, each sheet declares its domains, and its score is the targets "
        "met out of the targets in those domains. Targets outside them are shown as \"outside its domain\": they "
        "count neither for nor against the theory, so Newton is not marked wrong about quanta it never spoke of. "
        "Its wrong answers inside its own domains still count. The table shows how many domains each theory "
        "declares, so a small test reads as a small test, and the **Whole list** column gives the same sheet "
        "against all the targets. A theory that claims to unify everything is graded on every domain, and is also "
        "asked for the **overlap tier**: three consistency requirements for where domains meet (black hole "
        "interiors, the very early universe, black hole entropy). Those are not measurements, none has a Lean goal "
        "yet, and they are never counted in a score.",
        "",
        "**Choice-free** counts the met targets whose proofs do without the axiom of choice, so each could in principle "
        "be run to produce what it says exists. It never lowers a score: a target proved with choice is met just the "
        "same ([why both are shown](../README.md#proofs-without-choice)).",
        "",
        "**Read the gaps with care.** The distance between string theory or loop quantum gravity (0) and the "
        "Standard Model is mostly formalization effort, not physics: their results are established in the "
        "literature (\"Not yet in Lean\") and nobody has built them in Lean here. The score measures what has been "
        "formalized under one rule, not which theory is right. Since the review of Dec 8, 2026, a goal that can be "
        "passed by typing the answer into a piece (marked weak in TARGETS.md, and every derived number) counts only "
        "when the answer says where its pieces are built; the sample scores dropped when that rule came in.",
        "",
        "These answer sheets are a first pass with sources named in each, written Dec 3 to 5, 2026, and re-scored "
        "on Dec 5 against the audited targets ([docs/TARGET-AUDIT.md](../docs/TARGET-AUDIT.md)) and again by "
        "domain, and on Dec 6 with seven targets added and the results each theory is known to give proved in Lean "
        "where the runner allows. Corrections from people who know these theories are welcome. Only a target "
        "proved in Lean counts. Some passes are thin, and each sheet says so: a few formulas are written in rather "
        "than derived, and some conservation targets pass on a single free body. String theory, loop quantum "
        "gravity and the combined Standard Model + general relativity sheet meet none yet. Where a result is "
        "established in the literature but not proved here, the page says \"Not yet in Lean\", which is a "
        "statement about the formalizing, not about the theory; most of what is left needs real-number models, "
        "which the runner does not take yet.",
        "",
        "![Progress by label for each theory](compare.svg)",
        "",
    ]
    for g, title in (("past", "Theories from the past"), ("leading", "Leading theories today")):
        r, s, lab = tally([data for _, data in groups[g]])
        lines += [f"## {title}", "", table(r, shown, labels, [f"{it['slug']}/" for it, _ in groups[g]])]
    lines += ["## Theories that run it themselves", "",
              f"- [Root Composition]({RC_LIVE}): it claims to unify, so it is graded on every domain and asked "
              "for the overlap tier. Its answers live in its own repo, and it runs this repo's reusable workflow "
              "on every push.", ""]
    (out / "README.md").write_text("\n".join(lines), encoding="utf-8")
    print(table(rows, shown, labels), end="")


if __name__ == "__main__":
    main()
