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

## Run it

On GitHub: open the **Actions** tab, pick **Reality Check**, press **Run workflow**. It runs the blank
template theory, so it lists every target and fails, as it should.

On your own computer, with [elan](https://github.com/leanprover/elan) installed:

```
lake build
lake exe reality-check
```

## Plug in your theory

Copy [Theories/Blank.lean](Theories/Blank.lean) and give one answer per target id you can speak to:

```lean
{ id := "L1", evidence := .proved, proofs := [``MyTheory.top_speed], note := "velocity addition caps at c" }
{ id := "G4", evidence := .checked, value := some 4298, note := "perihelion script, my repo" }
```

then call `RealityCheck.run myTheory` from a `main`. The library is core Lean with no dependencies, so a theory
can add it as a lake dependency, or compile its files (Basic, Bell, Targets, Run, then RealityCheck) with plain `lean` next to its own library.

## Shared kits

Some targets come with theory-neutral Lean facts any theory can cite or copy, so it only has to supply its own
step. [RealityCheck/Bell.lean](RealityCheck/Bell.lean), for Q5: fixed answers give a CHSH sum of exactly ±2
(Bell's limit), and correlations that are dot products of unit directions satisfy 8 − S² = a sum of squares
(Tsirelson's bound, never past 2√2), reached exactly at the usual settings. A kit is known mathematics; citing it
doesn't meet a target, since the theory still has to derive that its pairs behave that way.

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
  live in its own repo.

## Licence

Apache-2.0 ([LICENSE](LICENSE)). Started by Brennan Pope, December 2026.
