# Reality Check

**What any theory of everything has to match, written as Lean goals you can run.**

A theory of everything has to give back the world we already measure: particles that last, charge in whole
steps, spin one half, light bending round the Sun, entanglement that beats Bell's limit, an expanding universe.
Reality Check lists those facts in one place, states each one about **observations**, never about a theory,
and gives any theory a way to plug in and see how far it gets. The run fails until every target is met, so
passing it is a way to tell people a theory has made it.

The full list is [TARGETS.md](TARGETS.md): 60 targets in nine areas (matter and particles, forces, gravity,
light and moving frames, quantum behaviour, time and information, what is conserved, the universe as a
whole, and the numbers nature picked).

## The rule

A target is **met** only when a theory's answer:

1. is marked **proved**, meaning derived from the theory's own starting points and proved in Lean;
2. names at least one Lean theorem (names are written ``` ``Like.this ```, so the file stops compiling if one
   doesn't exist); and
3. for a target with a range, gives a predicted number that lands inside it.

Anything less is reported honestly but doesn't count: **checked** (a script, not Lean), **partly**,
**borrowed** (a piece taken from another theory), **forced fit** (a parameter chosen to match), **not yet**,
or **ruled out** (the theory as it stands predicts something else).

## Raw and fitted numbers

Many famous numbers were already passed through a theory before anyone wrote them down: light bending is
reported as general relativity's PPN parameter γ, the matter–antimatter ratio comes through the standard
cosmological model, the fine-structure constant through QED. Each target says how its number was got.
**Raw** means read off the experiment; **fitted** means it went through another theory's model, so a theory
that isn't that one should refit the raw data before claiming a match.

## Plug in your theory

Two steps, both in your theory's repo.

**1. Add one file**, `.github/workflows/reality-check.yml`:

```yaml
name: Reality Check
on:
  push:
    branches: [main]
  schedule:
    - cron: "17 6 * * *"   # once a day, so a new target shows up in your score
  workflow_dispatch:
permissions:
  contents: write
jobs:
  reality-check:
    uses: BrennanRPope/reality-check/.github/workflows/run.yml@main
    with:
      setup: lake build    # whatever builds your theory's Lean library
```

**2. Fill in your answer sheet.** The first run creates `RealityCheckAnswers.lean` in your repo with every target
set to not yet, so you start at 0. Import your library at the top and change answers as your theory gets further:

```lean
{ id := "L1", evidence := .proved, proofs := [``MyTheory.top_speed], note := "velocity addition caps at c" }
{ id := "G4", evidence := .checked, value := some 4298, note := "perihelion script, my repo" }
```

Theorem names go in double backticks, so the sheet stops building if one is renamed. Each run's summary
(the Actions tab) shows your score and a badge line to paste into your README, like
`[![Reality Check](https://img.shields.io/endpoint?url=...)](...)`.

What it does: on every push to main, and once a day, it fetches the latest targets, builds your theory, runs your
sheet and publishes a score page, a picture and the badge to a `reality-check-results` branch in your repo. The
daily run skips the work if neither your theory nor the target list changed. It **reports without blocking**: the
check passes while targets are open, and fails only if your sheet doesn't build. Add `strict: true` under `with:`
to make it fail until every target is met.

Optional settings under `with:`:

| Setting | Default | Use it when |
|---|---|---|
| `answers` | `RealityCheckAnswers.lean` | your sheet lives somewhere else |
| `setup` | none | your library needs building first (`lake build`, or your own script) |
| `lean-path` | `lake env`'s path | you build without Lake: the folders holding your `.olean` files |
| `toolchain` | `lean-toolchain` | your Lean version file lives somewhere else |
| `strict` | `false` | you want the check red until every target is met |

Reality Check is core Lean with no dependencies, so it compiles next to any library on any recent Lean 4. It is
also a Lake package (`require RealityCheck from git "https://github.com/BrennanRPope/reality-check" @ "main"`), if you
would rather run it locally with `lake env lean --run RealityCheckAnswers.lean`; the workflow above doesn't need that.

## Run it here

**Actions** tab, **Reality Check**, **Run workflow** runs the workflow above on this repo as if it were a new theory
(blank sheet, 0 of every target). Locally, with [elan](https://github.com/leanprover/elan):

```
lake build
lake exe reality-check
```

## Shared kits

Some targets come with theory-neutral Lean facts any theory can cite or copy, so it only has to supply its own
step. [RealityCheck/Bell.lean](RealityCheck/Bell.lean), for Q5: fixed answers give a CHSH sum of exactly ±2
(Bell's limit), and correlations that are dot products of unit directions satisfy 8 − S² = a sum of squares
(Tsirelson's bound, never past 2√2), reached exactly at the usual settings. A kit is known mathematics; citing it
doesn't meet a target, since the theory still has to derive that its pairs behave that way.
[RealityCheck/Reversible.lean](RealityCheck/Reversible.lean), for T4 and L4: a two-step update next = cur +
μ·(cur − prev) + F(cur) undoes exactly for any F when μ is invertible, so the last two states fix the whole history;
undoing is the same kind of step with 1/μ, so the update picks no arrow; one step's determinant is μ.

## What it can't do yet

- **Most targets are in words.** Only numbers with a measured range are Lean propositions so far. "A particle
  lasts" can't be stated neutrally until there is a shared language for space, states and time evolution.
  [PhysLean](https://github.com/HEPLean/PhysLean) (now Physlib) formalizes much of that language for
  standard physics (the Lorentz group, the Standard Model's fields and charges) and is the natural place to
  take precise statements from as they are added; it is not a dependency yet, so this stays a one-minute build.
- **It checks that a named theorem exists, not that it says what the answer claims.** Reading the theorem is
  still a person's job; the answer's note says where to look.
- **The list is not finished.** Propose a target with its measurement and source; ids are permanent and a
  retired target keeps its id.

## Theories run against it

- [Root Composition](https://github.com/BrennanRPope/root-composition), where the list started. Its answers
  live in its own repo, it runs this repo's reusable workflow, and its live score is
  [here](https://github.com/BrennanRPope/root-composition/blob/reality-check-results/REALITY-CHECK.md).
- [Every sample theory, side by side](theory-pages/README.md), each with its own page: theories from the past
  (Newton's mechanics and gravity, Maxwell's electromagnetism, special relativity, Bohr's atom) and leading
  theories today (the Standard Model with general relativity, string theory, loop quantum gravity). The answer
  sheets are in [Theories/](Theories), a first pass with sources named in each, scored by the same rule as any
  theory. None meets a target yet, because almost nothing about the physical world is proved in Lean; the pages
  show how much each gets right without that. Corrections from people who work on these theories are welcome.

## Licence

Apache-2.0 ([LICENSE](LICENSE)). Started by Brennan Pope, December 2026.
