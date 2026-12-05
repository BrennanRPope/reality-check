# Reality Check

**What any theory of everything has to match, written as Lean goals you can run.**

A theory of everything has to give back the world we already measure: particles that last, charge in whole
steps, spin one half, light bending round the Sun, entanglement that beats Bell's limit, an expanding universe.
Reality Check lists those facts in one place, states each one about **observations**, never about a theory,
and gives any theory a way to plug in and see how far it gets. The run fails until every target is met, so
passing it is a way to tell people a theory has made it.

The full list is [TARGETS.md](TARGETS.md): 60 targets in nine areas (matter and particles, forces, gravity,
light and moving frames, quantum behaviour, time and information, what is conserved, the universe as a
whole, and the numbers nature picked). When a goal's statement changes, [CHANGELOG.md](CHANGELOG.md) says what
changed and why; ids never change.

## Start here: bringing your own theory

You don't need to answer all 60 targets, or any of them, to start. A first run scores 0 and that is fine.

1. **Read [TARGETS.md](TARGETS.md)** and pick the targets your theory actually speaks to. Each says what is observed,
   how the number was got (raw, or fitted through another theory) and the Lean goal.
2. **Hand over only what your theory builds.** The goals are about a `model`: your constants, your rule for composing
   velocities, your particle kinds, your states, your entropy ([RealityCheck/Model.lean](RealityCheck/Model.lean)).
   Leave a kit as `none` until you have it; its goals are then false, not trivially true. If you hand over part of a
   kit, make the rest empty (`Empty`, `False`) so nothing passes by accident.
3. **Prove a goal for that model.** `Statement .L1 model` is the exact claim; put the proof in `met`. Lean checks it.
4. **Label every other answer honestly**: partly derived, adapted, unproven, not yet. These cost nothing and tell
   readers where the theory stands; only Derived counts toward the score.
5. **Add the workflow** below, so the score, picture and badge update on every push.

A worked example: [Theories/SpecialRelativity.lean](Theories/SpecialRelativity.lean) hands over c and a velocity
kit (a velocity named by its Doppler factor, composed by multiplying) built from its own postulates, and proves
light's speed limit (L1), boosts (L2), causes (L4) and moving clocks (L5) for it, using the Lorentz kit's algebra.
[examples/ToyTheory.lean](examples/ToyTheory.lean) is a smaller complete sheet. End the sheet with
`#reality_check_audit`: it fails if any proof rests on `sorry`, `native_decide` or an axiom of your own, and the
workflow runs it on every sheet either way. If a goal says something your theory denies, mark it ruled out; a theory that is wrong
about the world should say where.

## The rule

Every target has a goal a theory can prove in Lean ([RealityCheck/Goals.lean](RealityCheck/Goals.lean)). The
goal is either a statement about the pieces the theory hands over (its numbers, its rule for adding speeds, its
particle kinds, its states and probabilities, its entropy, its expansion: [RealityCheck/Model.lean](RealityCheck/Model.lean)),
or a number it must predict inside the measured range. Every goal is about the same model, so pieces chosen to pass
one goal have to pass the rest too.

A target is **met** only when a theory:

1. marks its answer **proved**, meaning derived from the theory's own starting points and proved in Lean; and
2. gives a proof of that target's goal for its own model, in its `met` list. Lean checks the proof's type when the
   sheet compiles, so a theorem about anything else is rejected ([examples/WrongProof.lean](examples/WrongProof.lean)).

Anything less is reported honestly but doesn't count. Every answer carries one coloured **label** for how much of it
is the theory's own, and the score page shows a progress bar split by these labels next to the score:

| Label | Colour | Means | Evidence it covers |
|---|---|---|---|
| **Derived** | blue | fully proved in Lean from the theory's own starting points; the only label that counts | `.proved`, with a typed proof in `met` |
| **Partly derived** | sky blue | some steps are the theory's own (in Lean, or checked by a script); the rest is open | `.checked`, `.partly` (and `.proved` without its typed proof) |
| **Adapted** | yellow | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | `.adapted`, `.forcedFit` |
| **Unproven** | orange | leaned on without proof here: another theory's result, data already processed through another theory (LIGO's GR-template fits, say), or the theory's own unproved guess | `.unproven` (or the older `.borrowed`) |
| **Ruled out** | vermillion | the theory as it stands predicts something else | `.ruledOut` |
| **Not yet** | grey | nothing yet | `.notYet` |

The colours are the Okabe–Ito palette, chosen to stay distinct with colour blindness, and the words are always shown
beside them. Blues are the theory's own work; warm colours come from outside. An idea that came from another theory
counts as Derived once it is proved in Lean from the theory's own starting points; credit where it came from with
`origin := "Einstein, 1915"`, shown as "Originally from …" on the score page. It stays Unproven while it is put in by
hand or rests on outside results. Sheets written before the labels existed work unchanged: each evidence word maps
to its label as in the table.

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
def theory : Theory := {
  name := "My theory",
  model := { consts := some MyTheory.constants, kin := some MyTheory.kinematics },
  met := [⟨.L1, MyTheory.l1⟩],   -- MyTheory.l1 : Statement .L1 model
  answers := [
    { id := "L1", evidence := .proved, proofs := [``MyTheory.l1], note := "velocity addition caps at c" },
    { id := "G4", evidence := .checked, value := some 4298, note := "perihelion script, my repo" },
    { id := "G3", evidence := .unproven, origin := "Einstein, 1915", note := "uses GR's deflection formula" } ] }
```

`proofs` cites your theorems for readers (double backticks, so the sheet stops building if one is renamed); what
counts is the proof in `met`. [examples/ToyTheory.lean](examples/ToyTheory.lean) is a complete small sheet. Each run's summary
(the Actions tab) shows your score, the count under each label and a badge line to paste into your README, like
`[![Reality Check](https://img.shields.io/endpoint?url=...)](...)`.

What it does: on every push to main, and once a day, it fetches the latest targets, builds your theory, runs your
sheet and publishes a score page (with the progress bar by label), a picture and the badge to a `reality-check-results` branch in your repo. The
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

Theory-neutral Lean facts any theory can cite or copy, so it only has to supply its own step. Each is known
mathematics in core Lean, and **none hands over a model**: citing a kit meets no target, because the theory still
has to build its own pieces and prove the goal for them. CI audits the kits too (`#reality_check_audit_kits`), so
a kit can't lean on `sorry`, `native_decide` or an added axiom.

| Kit | For | What it proves |
|---|---|---|
| [Lorentz](RealityCheck/Lorentz.lean) | L1, L2, L4, L5, L6 | A velocity named by its Doppler factor (Bondi's k-calculus): its speed, its clock rate, when it is below or at light, that speeds add up (`speed_lt_speed`) by Einstein's rule w·(1 + u·v) = u + v (`vel_add`); and boosts in light-cone coordinates: they keep the interval and the forward cone, compose by multiplying factors, and are undone by the inverse factor. |
| [Cone](RealityCheck/Cone.lean) | L4 | In any grid written row by row by a local rule, a change spreads at most one cell per row (`cone`, `inside`). |
| [Collision](RealityCheck/Collision.lean) | C1, C2 | Two bodies bouncing elastically on a line (Newton): kinetic energy and momentum are the same after, for any masses that don't add to zero. |
| [Exchange](RealityCheck/Exchange.lean) | C1 to C4 | If every change is a trade, the total stays: one hand-over between two parts (`transfer_total`, `transfer_moves`), pairwise trades among n parts with f i j + f j i = 0 (`pairwise_total`, Newton's third law), and a quantity one step keeps is kept by any number of steps and by the step's undoing (`iter_keeps`, `flow_keeps`). |
| [Undo](RealityCheck/Undo.lean) | T4 | A step with an undoing never merges states, reaches every state, has only one undoing, composes with other such steps, and fixes the past from the present (`past_from_present`). |
| [Reversible](RealityCheck/Reversible.lean) | T4, L4 | A two-step update next = cur + μ·(cur − prev) + F(cur) undoes exactly for any F when μ is invertible; undoing is the same kind of step with 1/μ; one step's determinant is μ. |
| [Mixing](RealityCheck/Mixing.lean) | T2, T4 | Mixing two cells keeps the total and lowers p² + q² by exactly 2λ(1 − λ)(p − q)², so spread (linear entropy) never falls and rises when there is something to even out (`spread_never_falls`); and an undoable step keeps the count of distinct states (`count_kept`), which is why rising entropy needs a coarser description. |
| [Decay](RealityCheck/Decay.lean) | M2, K3 | The memoryless curve read once per step: rⁿ⁺ᵐ = rⁿ·rᵐ, positive, never rising, below 1 after a step; `stepSurvival_m2` is M2's whole survival clause for the staircase r^⌊t⌋; `planck` and `planck_mul` give 1 + 1/n = xᵏ for n = 1/(xᵏ − 1), K3's blackbody rule per frequency step. |
| [Complex](RealityCheck/Complex.lean) | Q1 to Q6 | Complex numbers with rational parts as a ring `grind` understands, usable as a theory's amplitudes: i² = −1, a squared size that multiplies and vanishes only at zero, the interference term (`normSq_add`), a dark fringe (`dark`), a two-state step that keeps total probability (`mix_unitary`), and probabilities of a unit pair adding to 1 (`born_total`). |
| [Bell](RealityCheck/Bell.lean) | Q5 | Fixed answers give a CHSH sum of exactly ±2, and any weighted mix of them stays within 2 (`chsh_mix`), so no local model meets Q5 (`local_misses_q5`); correlations that are dot products of unit directions lie in [−1, 1], have S² ≤ 8 (Tsirelson, as a sum of squares and as an inequality), reach 2√2 where √2 exists, and reach 2.8 with rational settings from the 3-4-5 triangle (`chsh_345`). |

[Theories/SpecialRelativity.lean](Theories/SpecialRelativity.lean), [Theories/Newton.lean](Theories/Newton.lean)
and [Theories/QuantumMechanics.lean](Theories/QuantumMechanics.lean) build their own pieces on the sheet and prove
the goals for those, citing the Lorentz, Collision, Complex and Bell kits for the algebra.

## What it can't do yet

- **It can't check that a theory's pieces are its real ones.** A goal is proved about what the theory hands over,
  and a toy piece can pass one goal ([examples/ToyTheory.lean](examples/ToyTheory.lean) passes T4 with a one-bit
  system). What limits that is that every goal is about one model, and that the pieces are there for readers to
  judge, as with any formal statement of a physical theory.
- **It can't tell a derived number from one written in.** A number goal checks the prediction lands in the range,
  and any theory can write a number into `predict`. So a proved answer to a number goal shows as Adapted and doesn't
  count, until the check can see the number come out of the theory's own pieces.
- **Some goals are easy to pass with thin pieces.** L4 and L5 hold almost by how the special relativity sheet
  defines time, distance and clock rate; the collision sheet leaves positions out; T3 passes for a theory that
  writes ln 2 into its erasing heat. Each sheet says so, and readers judge the pieces. What a goal does rule out
  is a model with nothing in it: [examples/Degenerate.lean](examples/Degenerate.lean) proves an empty-handed
  model meets no statement goal, and [CHANGELOG.md](CHANGELOG.md) lists the loopholes closed so far.
- **Some goals are only as strong as the piece they're about.** Gravitational waves (G6) are now stated through how a
  turn acts on the wave's modes, mergers (G7) through the horizon area that a merger can't shrink, generations
  (M9) through the particle kinds themselves, and conservation (C1 to C4) as an amount passing between two parts
  while the total stays, so a free particle that exchanges nothing can't meet it. One weak goal is left: which steps
  hold a record of which (T1) is still a piece the theory declares. A record is a coarse-grained thing, and under exactly reversible laws the present fixes
  the future as fully as the past, so a theory-neutral definition of "a record" is an open problem, not a missing
  piece of Lean. Mergers still rest on which solutions the theory says merge. A richer shared language for fields,
  states and time evolution would let these be stated from more basic pieces.
  [PhysLean](https://github.com/HEPLean/PhysLean) (now Physlib) formalizes much of that language for standard physics
  and is the natural place to take sharper statements from; it is not a dependency yet, so this stays a one-minute
  build.
- **The list is not finished.** Propose a target with its measurement and source; ids are permanent and a
  retired target keeps its id.

## Theories run against it

- [Root Composition](https://github.com/BrennanRPope/root-composition), where the list started. Its answers
  live in its own repo, it runs this repo's reusable workflow, and its live score is
  [here](https://github.com/BrennanRPope/root-composition/blob/reality-check-results/REALITY-CHECK.md).
- [Every sample theory, side by side](theory-pages/README.md), each with its own page: theories from the past
  (Newton's mechanics and gravity, Maxwell's electromagnetism, special relativity, Bohr's atom) and leading
  theories today (general relativity, quantum mechanics, the Standard Model, ΛCDM cosmology, the Standard Model
  with general relativity, string theory, loop quantum gravity). The answer sheets are in [Theories/](Theories),
  a first pass with sources named in each, scored by the same rule as any theory. Quantum mechanics meets six
  targets, special relativity four and Newton two, each with a small model built on its own sheet from the
  theory's starting rules; the rest meet none, because their results need differential geometry or quantum field
  theory, which core Lean without Mathlib can't state yet. The pages show how much each gets right without that.
  Corrections from people who work on these theories are welcome.

## Licence

Apache-2.0 ([LICENSE](LICENSE)). Started by Brennan Pope, December 2026.
