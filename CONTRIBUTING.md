# Contributing targets

**What this is:** the rules for adding or rewording a target in [RealityCheck/Targets.lean](RealityCheck/Targets.lean).
The list they produce is [TARGETS.md](TARGETS.md); how the goals are scored is in [README.md](README.md#the-rule).

## Targets are observations only

A target says what was seen or measured: the quantity, its value and uncertainty, and the source. It does not say
what a theory predicts, explains or expects, and it does not compare the measurement with a theory. A theory
under test should be able to read every target without meeting any other theory's answer in it.

Example, light bending at the Sun (G3):

- Before: "Light passing the Sun bends by twice what Newton's gravity would give."
- After: "Light passing the Sun bends: a ray grazing its edge is turned by about 1.75″."

The comparison with Newton and Einstein is still worth keeping. It goes in the theory column of
[scripts/predictions.py](scripts/predictions.py), which writes [docs/PREDICTIONS.md](docs/PREDICTIONS.md), a page
that records who predicted what and is not scored.

Three cases need care:

- **A number reported through a theory's model** (a fitted parameter such as the PPN γ, a residual left over by a
  fit, a value read through a model of the source). State the number as reported, open the source line with
  `inferred through …:`, and say where the raw data are, so another theory may refit them.
- **A goal phrased in a theory's own terms** (its pieces, its equations). The observed and measured columns stay
  plain; if the goal itself can only be met by that theory's structure, say so in the change log and raise it
  before rewording the goal, since rewording a goal can change which theories pass.
- **A first or famous measurement.** History, such as who first saw it and with what value, may stay in the
  measured column when it is a measurement. Who predicted it belongs in docs/PREDICTIONS.md.

## The library stays choice-free

The goals, the runner, the core kits and the default numbers use no axiom of choice
([why, and how scores show it](README.md#proofs-without-choice)). `#reality_check_audit_kits` checks this on every push
and names whatever reaches it. When it fails, these are the usual causes and what to write instead:

| Uses choice | Write instead |
|---|---|
| `grind`, `by_contra`, `Classical.em` | `constructive_ring`, `constructive_field` or `constructive_arith`; `Decidable.byCases` or `cases` on a decidable fact |
| core Lean's `Rat` | the library's `Fraction` (`fractionScalars`); closed facts go by `decide +kernel` |
| `omega` or `simp` on some goals | the lemma by name; `#print axioms` on the theorem says which one did it |
| a `match` on two things at once, or with a catch-all `_` over many cases | one `match` inside another, with the cases listed |

The calculus layer uses Mathlib, so it uses choice and sits outside this check. A proof with choice on an
answer sheet is fine: it is met, and marked.

## After editing

Run `python3 scripts/targets_md.py`, `python3 scripts/regimes.py` and, if you touched the theory
column, `python3 scripts/predictions.py`, and record the change in [CHANGELOG.md](CHANGELOG.md). A new Lean file goes on its layer's list (`RealityCheck.lean`,
`RealityCheckCalculus.lean` or `Theories.lean`), or it is never built; `python3 scripts/imports.py` says which are missing.
