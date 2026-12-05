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
        "counts as met only when the theory proves it in Lean from its own starting points (Derived). Every answer "
        "also carries a coloured label for how much of it is the theory's own: Partly derived (some steps its own, "
        "in Lean or worked out by hand or script), Adapted (an outside idea reworked to fit, or a piece chosen to "
        "match), Unproven (leaned on without proof: another theory's result or data processed through it, or an "
        "unproved guess), Not yet, or Ruled out (it predicts something "
        "else).",
        "",
        "These answer sheets are a first pass with sources named in each, written Dec 3 to 5, 2026. Corrections "
        "from people who know these theories are welcome. Only a target proved in Lean counts, so most meet none "
        "yet; quantum mechanics, special relativity and Newton meet a few with small models built on their own "
        "sheets, and the theories whose results need differential geometry or quantum field theory (general "
        "relativity, the Standard Model, ΛCDM, string theory, loop quantum gravity) meet none, because core Lean "
        "without Mathlib can't state those derivations yet. The bars show how much each gets right beyond that.",
        "",
        "![Progress by label for each theory](compare.svg)",
        "",
    ]
    for g, title in (("past", "Theories from the past"), ("leading", "Leading theories today")):
        r, s, lab = tally([data for _, data in groups[g]])
        lines += [f"## {title}", "", table(r, shown, labels, [f"{it['slug']}/" for it, _ in groups[g]])]
    lines += ["## Theories that run it themselves", "",
              f"- [Root Composition]({RC_LIVE}): its answers live in its own repo, and it runs this repo's "
              "reusable workflow on every push.", ""]
    (out / "README.md").write_text("\n".join(lines), encoding="utf-8")
    print(table(rows, shown, labels), end="")


if __name__ == "__main__":
    main()
