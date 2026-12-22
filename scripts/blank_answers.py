#!/usr/bin/env python3
"""Print a blank answer sheet: every target in RealityCheck/Targets.lean set to "not yet".

    python3 scripts/blank_answers.py --name "My theory" > RealityCheckAnswers.lean

The reusable workflow (.github/workflows/run.yml) writes this file for a theory that has no answer sheet yet,
so it starts at 0 and fills in answers over time.
"""
import argparse
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
ID = re.compile(r'^  t "(\w+)" \.(\w+) \[[^\]]*\] \.[SWD] "((?:[^"\\]|\\.)*)"', re.M)  # live targets only: merged ones start with `(t`


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--name", default="My theory", help="the theory's name, shown on its score page")
    ap.add_argument("--targets", default=str(ROOT / "RealityCheck" / "Targets.lean"))
    args = ap.parse_args()
    rows = ID.findall(pathlib.Path(args.targets).read_text(encoding="utf-8"))
    name = args.name.replace("\\", "").replace('"', "'")
    out = [
        "import RealityCheck",
        "-- Import your theory's library here, then cite its theorems in `proofs`, e.g.",
        "-- import MyTheory",
        "",
        "/-!",
        f"# Reality Check answer sheet: {name}",
        "",
        "One answer per target (https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md).",
        "Every target starts at `.notYet`. Change an answer as the theory gets further:",
        "",
        "    { id := \"L1\", evidence := .proved, proofs := [``MyTheory.top_speed], note := \"velocity addition caps at c\" }",
        "",
        "Evidence: .proved (in Lean), .established (true of the theory in the published literature, not yet in Lean;",
        "give `origin`), .checked (by a script), .partly, .input (a measured constant the theory takes as given),",
        ".adapted, .forcedFit, .unproven, .notApplicable (only where the target's number is inferred through another",
        "theory's model), .notYet, .ruledOut. Each shows as a coloured label: Derived (.proved and met), Not yet in Lean,",
        "Partly derived, Input, Adapted, Unproven, Does not apply (refit), Not yet, Ruled out.",
        "A target counts as met only when it is .proved and `met` holds a proof of its goal for your `model`",
        "(see RealityCheck/Goals.lean and examples/ToyTheory.lean in the Reality Check repo). A target whose goal is a",
        "derived number also needs declared `inputs` and a `Derived` formula with its proof (examples/DerivedNumber.lean).",
        "Domains: add `domains := [.gravity, .motion]` (from .gravity, .light, .quantum, .particles, .thermal,",
        ".cosmology, .motion) to be graded on the targets in the domains your theory claims to cover; the rest are",
        "then shown as outside its domain. With no domains declared, as here, the sheet is graded on the whole list.",
        "A theory that claims to unify everything sets `unifies := true` instead: it is graded on every domain and",
        "asked for the overlap tier, answered in `overlap := [{ id := \"O1\", evidence := .notYet }, ...]`.",
        "The last line audits every proof here: nothing may rest on sorry, native_decide or an axiom of your own.",
        "Add `logic := .constructive` to have it turn down any use of the axiom of choice too; without it, the score page",
        "marks which met targets are proved without choice.",
        "-/",
        "",
        "namespace RealityCheckAnswers",
        "",
        "open RealityCheck",
        "",
        f'def theory : Theory := {{ name := "{name}", answers := [',
    ]
    for i, (tid, area, observed) in enumerate(rows):
        comma = "," if i < len(rows) - 1 else ""
        out.append(f'  {{ id := "{tid}", evidence := .notYet }}{comma}  -- {observed if len(observed) <= 90 else observed[:88].rstrip() + "…"}')
    out += [
        "] }",
        "",
        "end RealityCheckAnswers",
        "",
        "def main : IO UInt32 := RealityCheck.run RealityCheckAnswers.theory",
        "",
        "#reality_check_audit",
        "",
    ]
    print("\n".join(out), end="")


if __name__ == "__main__":
    main()
