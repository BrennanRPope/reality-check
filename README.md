# Reality Check

**What any theory of everything has to match, written as Lean goals you can run.**

A theory of everything has to give back the world we already measure: particles that last, charge in whole
steps, spin one half, light bending round the Sun, entanglement that beats Bell's limit, an expanding universe.
Reality Check lists those facts in one place, states each one about **observations**, never about a theory,
and gives any theory a way to plug in and see how far it gets. The run fails until every target is met.
Passing is a consistency check on a model someone built: it shows that the pieces a sheet hands over meet every
goal in Lean, not that the pieces are the theory's own. Where a goal can be passed by typing the answer into a
piece, the run says so, and that goal counts only when the answer says where its pieces are built
([the rule](#the-rule)).

The full list is [TARGETS.md](TARGETS.md): the targets in nine areas (matter and particles, forces, gravity,
light and moving frames, quantum behaviour, time and information, what is conserved, the universe as a
whole, and the numbers nature picked). The same list, for a program or an agent to load, is
[data/targets.json](data/targets.json); [docs/CURATION.md](docs/CURATION.md) says why each observation is on it and what
was left out. When a goal's statement changes, [CHANGELOG.md](CHANGELOG.md) says what
changed and why; ids never change. Releases are listed in [RELEASES.md](RELEASES.md); v0.2.0 has the DOI [10.5281/zenodo.25535753](https://doi.org/10.5281/zenodo.25535753) and v0.1.0 has [10.5281/zenodo.24965709](https://doi.org/10.5281/zenodo.24965709). The targets were audited against their sources in December 2026:
[docs/TARGET-AUDIT.md](docs/TARGET-AUDIT.md) says what was kept, restated and merged, what is still provisional, and how the Dec 17 additions were checked.
[docs/PREDICTIONS.md](docs/PREDICTIONS.md) records, for each target, whether a theory predicted the result before it was measured, and which theory.
[docs/REGIMES.md](docs/REGIMES.md) places every target on a grid of regimes of nature (slow or fast, classical or quantum, with or without gravity) and shows the gaps.
[docs/DESIGN.md](docs/DESIGN.md) is the plan for where Reality Check is going: version tags on every claim, forks of a theory as folders, and a default fork per theory.

**A theory is graded on what it claims to cover.** Every target is tagged with one or more of seven domains
(gravity, light and electromagnetism, quantum and atomic, particles and nuclei, heat and information, cosmology,
spacetime and motion). A theory declares its domains and is scored on the targets in them; a theory that claims to
unify everything is scored on all of them, and is also asked for a separate **overlap tier** of consistency
requirements for where domains meet. [docs/DOMAINS.md](docs/DOMAINS.md) has the rule, and
[the scores are below](#theories-run-against-it).

## Start here: bringing your own theory

You don't need to answer all the targets, or any of them, to start. A first run scores 0 and that is fine.

1. **Read [TARGETS.md](TARGETS.md)** and pick the targets your theory actually speaks to. Each says what is observed,
   how the number was got (raw, or fitted through another theory) and the Lean goal.
2. **Hand over only what your theory builds.** The goals are about a `model`: your constants, your rule for composing
   velocities, your particle kinds, your states, your entropy ([RealityCheck/Model.lean](RealityCheck/Model.lean)).
   Leave a kit as `none` until you have it; its goals are then false, not trivially true. If you hand over part of a
   kit, make the rest empty (`Empty`, `False`) so nothing passes by accident.
3. **Prove a goal for that model.** `Statement .L1 model` is the exact claim; put the proof in `met`. Lean checks it.
4. **Label every other answer honestly**: partly derived, adapted, unproven, not yet. These cost nothing and tell
   readers where the theory stands; only Derived counts toward the score.
5. **Declare what your theory claims to cover**: `domains := [.gravity, .motion]`, or `unifies := true` for a theory
   of everything ([docs/DOMAINS.md](docs/DOMAINS.md)). You are graded on the targets in those domains. Leave it out
   and you are graded on the whole list.
6. **Add the workflow** below, so the score, picture and badge update on every push.

A worked example: [Theories/SpecialRelativity.lean](Theories/SpecialRelativity.lean) hands over c and a velocity
kit (a velocity named by its Doppler factor, composed by multiplying) built from its own postulates, and proves
light's speed limit (L1), boosts (L2), causes (L4) and moving clocks (L5) for it, using the Lorentz kit's algebra.
[examples/ToyTheory.lean](examples/ToyTheory.lean) is a smaller complete sheet. End the sheet with
`#reality_check_audit`: it fails if any proof rests on `sorry`, `native_decide` or an axiom of your own, and the
workflow runs it on every sheet either way. A theory that wants the stricter bar adds `logic := .constructive`
([proofs without choice](#proofs-without-choice)). If a goal says something your theory denies, mark it ruled out; a theory that is wrong
about the world should say where.

## The rule

Every target has a goal a theory can prove in Lean ([RealityCheck/Goals.lean](RealityCheck/Goals.lean)), about
the pieces the theory hands over (its numbers, its rule for adding speeds, its particle kinds, its states and
probabilities, its evolution, its expansion: [RealityCheck/Model.lean](RealityCheck/Model.lean)). Every goal is
about the same model, but that ties the goals together less than it sounds. Of the 93 pieces a model hands over,
51 are read by one goal only and 24 by two; ten (the speed of light, mass, charge, spin, probability, distance,
time, boosts, speed and which kinds are free) are read by four or more (counted Dec 8, 2026). A piece read by one
goal can be chosen for that goal alone. A goal takes one of three forms:

- a **structure** goal: an exact statement about the theory's pieces;
- a **window** goal: a statement that holds a measured tolerance or bound (the published value ± 2 standard
  deviations, rounded outward, or the published bound);
- a **derived number**: the theory declares the measured constants it takes as given (`inputs`), writes the number
  as a formula in them, and proves in Lean that the formula's value lies in the measured range
  ([RealityCheck/Derive.lean](RealityCheck/Derive.lean)). The target's own measurement can't be one of the inputs,
  a formula with no input in it doesn't count, and a number only written into `predict` doesn't count
  ([examples/DerivedNumber.lean](examples/DerivedNumber.lean) tests all three).

A target is **met** only when a theory:

1. marks its answer **proved**, meaning derived from the theory's own starting points and proved in Lean; and
2. gives a proof of that target's goal for its own model, in its `met` list. Lean checks the proof's type when the
   sheet compiles, so a theorem about anything else is rejected ([examples/WrongProof.lean](examples/WrongProof.lean));
   and
3. on a goal that can be passed by writing the answer in, says where its pieces are built (`built` in the answer).
   These are the 19 targets marked **weak** in [TARGETS.md](TARGETS.md), each with the reason, and every derived
   number, whose formula is typed in (Lean then checks only the arithmetic on that formula, not where it came from). Without `built`, the goal is "met in Lean, pieces written in": shown as
   Partly derived (Adapted for a number) and not counted. Lean can't check the `built` sentence, so the score page
   prints it for readers to judge. [examples/Cheater.lean](examples/Cheater.lean), a lookup table with no physics in
   it, meets nine goals in Lean and scores 0, and CI checks that every goal it meets is marked weak (added after the
   review of Dec 8, 2026).

Anything less is reported honestly but doesn't count. Every answer carries one coloured **label** for how much of it
is the theory's own, and the score page shows a progress bar split by these labels next to the score:

| Label | Colour | Means | Evidence it covers |
|---|---|---|---|
| **Derived** | blue | fully proved in Lean from the theory's own starting points; the only label that counts | `.proved`, with a typed proof in `met`, and on a weak target or a derived number a `built` sentence |
| **Not yet in Lean** | green | true of the theory: derived in the published literature (the answer's `origin` says where), not formalized here. This is a statement about the formalizing, not about the theory | `.established` with an `origin` |
| **Partly derived** | sky blue | some steps are the theory's own (in Lean, or checked by a script); the rest is open | `.checked`, `.partly` (and `.proved` without its typed proof, or met in Lean with its pieces written in) |
| **Input** | pink | a measured constant the theory takes as given and does not claim to predict; not a failure and not a prediction | `.input` |
| **Adapted** | yellow | made to fit: a parameter or form chosen to match this target's own measurement, or a number written in | `.adapted`, `.forcedFit` |
| **Unproven** | orange | leaned on without proof here: another theory's result, data already processed through another theory, or the theory's own unproved guess | `.unproven` (or the older `.borrowed`) |
| **Does not apply (refit)** | dark grey | the theory has no such quantity because the target's number is inferred through another theory's model; the answer names the raw data it would refit. Allowed only on targets whose source line starts "inferred" | `.notApplicable` |
| **Ruled out** | vermillion | the theory gets it wrong: it predicts something outside what was measured | `.ruledOut` |
| **Not yet** | grey | nothing yet | `.notYet` |

A score page opens with these figures: `Met m of N in its own domains, of which c choice-free · true but not yet in
Lean t · inputs needed k · ruled out r`. Only **m** is the score; **c** says how much of it is proved
[without choice](#proofs-without-choice). **N** is how many targets sit in the domains the theory declares (the whole list for
a theory that claims to unify, or that declares none). **t** keeps "nobody has formalized it" apart from "the
theory fails"; **k** counts the measured constants a theory needs handed to it, which is its own honest measure.
Under it the page gives the same figures for the whole list, labelled as such.

## Proofs without choice

Every score is shown twice: how many targets are met, and how many of those are **choice-free**, proved without the
axiom of choice (Lean's `Classical.choice`, which also brings in excluded middle: "this holds or it doesn't", with no
way to tell which). A proof without it is a construction. When it says that something exists, it can in principle be
run to produce it, and it doesn't lean on an assumption no experiment could check.

- **Choice doesn't cost a theory its score.** A target proved with choice is met, as before, and its line on the score
  page says so. Most published mathematics uses choice, Mathlib and its real numbers included, and those proofs are
  welcome here.
- **The library holds itself to the bar.** The goals, the runner and the core kits use no choice, and CI fails if one
  starts to. So does the default number system: core Lean's `Rat` comes with proofs that use choice, so the library has
  its own fractions ([Fraction](RealityCheck/Fraction.lean)), the same numbers with every fact about them proved
  without it.
- **A theory can ask for the bar.** With `logic := .constructive` on its sheet, the audit turns the sheet down if
  anything in it reaches choice ([examples/ChoiceProof.lean](examples/ChoiceProof.lean) is one that gets turned down).
- **Lean does the counting.** A target is choice-free when Lean's own list of the axioms behind its proof and behind
  the goal (`#print axioms`) has no `Classical.choice` in it. A sheet can't set the figure by hand
  ([RealityCheck/ChoiceFree.lean](RealityCheck/ChoiceFree.lean)). Theorems an answer only points readers to are not part
  of the count, such as the wave calculation on Mathlib's reals that quantum mechanics cites beside its choice-free
  uncertainty principle (Q9).
- **A model on Mathlib's reals uses choice in every proof**, because the reals themselves do. If its exact part also
  lives on the fractions or on the constructive reals, the sheet can hand that over beside it (`exactModel`, `exactMet`,
  `exactDerived`): a target met by the model, and proved again there without choice, counts as choice-free.
  [Theories/QuantumMechanics.lean](Theories/QuantumMechanics.lean) does this for every goal it meets.
- **Real numbers built without choice fit too.** Two such numbers can't always be told apart by a finite check, so the
  goals ask for numbers to be *apart* (one above the other) instead of *not equal*, and never divide by a number that
  hasn't been shown to be above zero. One interface covers these reals, the fractions and Mathlib's reals, and each
  reworded goal is proved to say what it said before ([docs/NUMBERS.md](docs/NUMBERS.md)). The library brings its own:
  `constructiveRealScalars`. [Theories/LambdaCDM.lean](Theories/LambdaCDM.lean) uses it for the expansion of the universe, and
  [Theories/QuantumMechanics.lean](Theories/QuantumMechanics.lean) for a decaying atom and two turning spins. A kit on the
  fractions carries over to it as it is ([Lift](RealityCheck/Lift.lean)).

## Domains, and the overlap tier

Why grade by domain (since Dec 5, 2026): most theories don't claim to cover everything. Each covers its own ground, and
where two of them meet they don't always agree.

- **Every target carries one or more domains**, written on the target in Lean
  ([RealityCheck/Targets.lean](RealityCheck/Targets.lean)) and shown as a column in [TARGETS.md](TARGETS.md). Lean
  proves every target has one and every domain has a target.
- **A sheet declares its domains** and is graded on the targets in them. The rest are shown as "outside its
  domain": they count neither for nor against the theory, and its own answer to each is still printed. Newton is
  no longer marked wrong about quanta he never spoke of; he is still marked wrong about light bending, Mercury,
  clocks and the speed limit, which are in his domains.
- **It can't be gamed by declaring little.** A sheet that declares no domain is graded on the whole list. The number of
  targets is in the score itself (`0 of 5` reads as a small test), the page and the comparison table say how many
  of the seven domains are declared, a made-up domain does not compile, and CI checks every sample sheet's
  declaration. The whole-list figure is always shown beside the score.
- **The overlap tier is separate.** Three consistency requirements for where domains meet and data is scarce or
  absent: black hole interiors (O1), the very early universe (O2) and black hole entropy (O3, the Bekenstein–Hawking
  area formula, which is a theoretical result and not a measurement). They are **not experimental targets and are
  never counted in the experimental score**. Each says what it is grounded in
  ([RealityCheck/Overlap.lean](RealityCheck/Overlap.lean), and the end of [TARGETS.md](TARGETS.md)). None has a
  Lean goal yet, so none can be shown as met.
- **A theory that claims to unify everything** sets `unifies := true`. It is graded on every domain, its headline
  is the full experimental score, and the overlap tier is shown beside it, apart.
- **Nothing about what counts as met has changed.** Met still needs a typed Lean proof, and the axiom audit still
  allows only propext, Classical.choice and Quot.sound. No target's wording, window or goal moved. (Since Dec 22, 2026
  the page also says which proofs do without choice.)

The colours are the Okabe–Ito palette, chosen to stay distinct with colour blindness, and the words are always shown
beside them. Blues are the theory's own work; warm colours come from outside. An idea that came from another theory
counts as Derived once it is proved in Lean from the theory's own starting points; credit where it came from with
`origin := "Einstein, 1915"`, shown as "Originally from …" on the score page. It stays Unproven while it is put in by
hand or rests on outside results. Sheets written before the labels existed work unchanged: each evidence word maps
to its label as in the table.

## Raw and fitted numbers

Many famous numbers were already passed through a theory before anyone wrote them down: light bending is
reported as general relativity's PPN parameter γ, the matter–antimatter ratio comes through the standard
cosmological model, the fine-structure constant through QED. Each target says how its number was got, and states only what was observed, never a theory's prediction
or a comparison with one ([CONTRIBUTING.md](CONTRIBUTING.md) has the rule and an example).
Each target's source line opens with `raw:` (read off the experiment), `bound:` (a limit; nothing was seen) or
`inferred through …:` (it went through another theory's model, so a theory that isn't that one may refit the raw
data, and may answer "does not apply"). A note marked **Provisional** on a target says which part still waits on a
source being re-opened; no unconfirmed number sets a window that scores a target.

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
  domains := [.motion, .light],   -- what the theory claims to cover; or `unifies := true` for a theory of everything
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

Reality Check comes in layers, so nobody is locked out:

| Layer | Needs | What is in it |
|---|---|---|
| `RealityCheck` (core) | core Lean only | the targets, the goals, the runner, the audit and the core kits, all without the axiom of choice. The workflow above compiles this layer with plain `lean`, in about a minute, next to any library on any recent Lean 4. A core-only sheet never touches the package below |
| `RealityCheckCalculus` | [Mathlib](https://github.com/leanprover-community/mathlib4) | the real numbers as a theory's numbers, and kits about derivatives, exponentials and square roots. Mathlib's reals use choice, so proofs on this layer do |

**A theory on Mathlib needs no extra layer.** Mathlib's real numbers come in with one line, `{ S := ℝ }`, and the workflow
compiles the core beside your own Mathlib. [examples/on-mathlib](examples/on-mathlib) is such a sheet, in a package of
its own, and CI sends it through the public workflow on every pull request.

This repo pins Mathlib to one release (`v4.36.0`, on Lean 4.36.0). CI fetches its prebuilt files with
`lake exe cache get` and never builds it from source. To use the calculus layer's kits from your own repo, pass
`layers: calculus` to the workflow and have your `setup` build Mathlib. The goals are the same for every layer: a sheet
on the calculus layer sets its model's numbers to the reals (`RealityCheck.realScalars`) and proves the same statements.

Lean can't compile the reals' arithmetic, so the run reads only such a model's predicted numbers: write that part out as
a model of its own, and mark the real model `@[implemented_by]` it. The audit fails a sheet whose pair disagrees
(`Model.runPart`; [Theories/LambdaCDM.lean](Theories/LambdaCDM.lean) does this). That check catches honest slips; it
isn't a guard against someone set on getting round it.

The core layer is
also a Lake package (`require RealityCheck from git "https://github.com/BrennanRPope/reality-check" @ "main"`), if you
would rather run it locally with `lake env lean --run RealityCheckAnswers.lean`; the workflow above doesn't need that.

## Run it here

**Actions** tab, **Reality Check**, **Run workflow** runs the workflow above on this repo as if it were a new theory
(blank sheet, 0 of every target, graded on the whole list because a blank sheet declares no domain). Locally, with [elan](https://github.com/leanprover/elan):

```
lake build
lake exe reality-check
```

## Shared kits

Theory-neutral Lean facts any theory can cite or copy, so it only has to supply its own step. Each is known
mathematics in core Lean, and **none hands over a model**: citing a kit meets no target, because the theory still
has to build its own pieces and prove the goal for them. CI audits the kits too (`#reality_check_audit_kits`), so
a kit can't lean on `sorry`, `native_decide` or an added axiom, and a core kit can't lean on choice. The kits work over
any ordered field, so a theory can cite them on the fractions, on `Rat` or on the reals, unless the table says otherwise.

| Kit | For | What it proves |
|---|---|---|
| [Fraction](RealityCheck/Fraction.lean) | every target | The library's own fractions, the default numbers: whole-number pairs with a positive bottom, equal when they cross-multiply. An ordered field with equality and order decided by a finite check, so closed facts go by `decide`; `cast` carries a fraction to any other ordered field and keeps sums, products and order. |
| [OrderedField](RealityCheck/OrderedField.lean) | every target | The everyday facts about any ordered field (signs, squares, dividing), each proved without choice. |
| [Numbers](RealityCheck/Numbers.lean) | every target | The one interface for a theory's numbers (`ConstructiveOrderedField`), what it means for two numbers to be apart, and the order facts that need nothing more. Every ordered field with a decided order is one. |
| [Agreement](RealityCheck/Agreement.lean) | the goals worded for every number system | Each reworded goal says exactly what its old wording said, on any ordered field with a decided order ([docs/NUMBERS.md](docs/NUMBERS.md)). |
| [ConstructiveReal](RealityCheck/ConstructiveReal.lean) | every target | Real numbers built without choice, as runs of fractions that settle down (Cauchy), with order, products and reciprocals of positive numbers: `constructiveRealScalars`. |
| [WholeRoot](RealityCheck/WholeRoot.lean) | roots | The largest number of n-ths whose power is at most a given fraction, found by whole numbers alone. |
| [ConstructiveFunctions](RealityCheck/ConstructiveFunctions.lean) | exponentials and roots | A rule on fractions that settles down evenly gives a function on the constructive reals (`ofFamily`); series like the exponential's, with weights up to 1 (`ofSeries`), with their first-order bound at zero; the exponential itself; and n-th roots. |
| [SeriesProduct](RealityCheck/SeriesProduct.lean) | exponentials | On the constructive reals, growing for a time a and then for a time b multiplies the two factors: eᵃ⁺ᵇ = eᵃ·eᵇ (`exp_add`), known mathematics. The two series fill a square; its diagonals are the terms of eᵃ⁺ᵇ (`diagonal_term`), and the corner past them shrinks away (`gap`). So eᵃ is above zero, is at least 1 + a for a not below zero, and rises. Carried over from Root Composition's library. |
| [Logarithm](RealityCheck/Logarithm.lean) | logarithms | On the constructive reals, a number not below 1 has a logarithm (`log`, `exp_log`), found by counting the parts of a unit that fit before the exponential's first terms pass it. Known mathematics. |
| [Slope](RealityCheck/Slope.lean) | G1, G2, G6, K5 | How steep a curve is at a point (its derivative), said in squares on any numbers a theory brings: shown by a miss of at most a multiple of the step's square (`hasSlope_of_close`), only one at each point (`HasSlope.unique`), read along a straight line (`HasSlope.along_line`), and worked out for every hyperbola (`hasSlope_hyperbola`). Where it is above zero the curve keeps that rate for a while, so it is rising there (`HasSlope.near_rate`, `HasSlope.rises`). How much a curve bends is the slope of its slope (`Bends`). |
| [Area](RealityCheck/Area.lean) | areas, for Q9 | The area under a curve as a property of a number: every row of thin enough boxes comes as near to it as you like (`HasArea`). Areas add and stretch, and shrink when the curve is squeezed along the line (`HasArea.squeezed`); on numbers with a whole number above each, as the fractions and the constructive reals have, there is only one and areas keep their order. A curve's rise is the area under its slope, when the slope is measured evenly over the stretch (`area_of_rise`), and a curve whose slope rises bends up (`EvenSlope.bends_up`). Over the whole line, the areas from −L to L settle on one number (`LineArea`), and for a curve whose ups and downs are bounded in all, so does one row of boxes that widens as it gets finer (`LineArea.wide`), always on the same number (`LineArea.eq_wide`). Known mathematics. |
| [WaveUncertainty](RealityCheck/WaveUncertainty.lean) | Q9, for every smooth wave | The uncertainty bound on the line, N² ≤ 4·U·W, for every smooth wave that dies away (`SmoothWave`), with a value at each place in any space with an inner product, and about any two centres, on numbers with a whole number above each. The wave's three areas (its size and its two spreads) are handed over with it. Mix the wave's part off p in place with i times its part off q in momentum: no mix has a size below 0, and the cross term's area is −N because what dies away has no area under its slope. It hands over no wave; BumpWave is one. Known mathematics. |
| [QuarterTurn](RealityCheck/QuarterTurn.lean) | half and full turns, for quantum mechanics | A constructive real where cosine is 0 and sine is 1 (`quarterTurn`, familiar name π/2), found by walking to it: each step goes on by the cosine of where it stands, and the bound on what is left halves every time. So i, −1 and 1 are one, two and four quarter turns (`turn_quarter`, `turn_half`, `turn_full`). Known mathematics. |
| [RingPhase](RealityCheck/RingPhase.lean) | Q9 | On the constructive reals: the ring's own root of 1, a full turn cut into as many equal ticks as the ring has points (`omega_pow`). With the same spacing in place and momentum, its square one tick, the ring's phase is the line's at the grid points, exactly (`phase_grid`, `ring_phase`), and as points are added the ring's phases near any two places close in on the line's (`phase_limit`). Known mathematics (Weyl). |
| [StraightSteps](RealityCheck/StraightSteps.lean) | C1 to C3 | On the constructive reals: a turn as the limit of small straight steps: (1 + iT/n)ⁿ closes in on e^(iT) (`turn_limit`), which is how an energy state's phase builds up from Schrödinger's first-order step, and growth or decay likewise: (1 + x/n)ⁿ closes in on e^x for any x (`exp_limit`). Known mathematics (Euler). |
| [TameCurve](RealityCheck/TameCurve.lean) | M2, Q9 | The rules for even slopes: sums, multiples and products of curves with an even slope and a bound have them too (`TameOn.mul` is the product rule), a curve that keeps a steady rate evenly has a bound, with none asked for (`tame_of_rate`), and two curves with the same rate keep their ratio (`ratio_of_same_rate`, on numbers with a whole number above each). Known mathematics. |
| [DecayCurve](RealityCheck/DecayCurve.lean) | M2 | The rate alone fixes the decay curve: on the constructive reals, any curve S that changes evenly at the rate −Γ times itself is S(0)·e^(−Γt), for Γ of either sign and on both sides of time 0 (`decay_only`), because one curve run forwards times the other run backwards is level. On any numbers with a whole number above each, two curves that start together and fall at the same rate, not below 0, stay together (`same_fall`). The slope is asked evenly over a stretch, not only at each point. Known mathematics. |
| [BumpWave](RealityCheck/BumpWave.lean) | Q9, a wave with its areas | A smooth wave with all three of its areas worked out, for the bound on every smooth wave: the square of what is left of 1 − x² above 0. Its square has no corner (`IsPart.square_even`), each power's area is a fixed share of the one before (`area_power`), and the wave's size and two spreads come out as fractions (`wave_areas`), so the bound holds on it (`wave_bound`), and it comes within twelve elevenths of the limit, in squares (`near_bound`). On any numbers with a rule for what is left above 0, and the areas in fractions on the constructive reals. Known mathematics. |
| [WaveRules](RealityCheck/WaveRules.lean) | Q9, for every smooth wave | What can be done to a smooth wave, on values that add and scale by the usual rules (`InnerProduct.VectorRules`). Two mix to a smooth wave (`SmoothWave.mix`). Squeezed by m it is smooth again, and at one size its two squared spreads trade m⁻² for m² (`squeezed_areas`). Momentum may act on either side of an overlap (`SmoothWave.momentum_symmetric`), and place and momentum differ by i in their order (`canonical`). Known mathematics. |
| [NarrowWave](RealityCheck/NarrowWave.lean) | Q9, as sharp as you like | On the constructive reals, a smooth wave of size 1 whose squared spread in place, about its own average, is below any margin you name, along any one value whose size is above 0 (`narrow`): the bump wave, squeezed and made higher. And every wave with nothing farther than r from a place has a squared spread about it of at most r² times its size (`short_spread`). Known mathematics. |
| [GridLimit](RealityCheck/GridLimit.lean) | Q9, grid and line | The squared spread in momentum read on a grid, from each place's two neighbours, settles on the wave's own as the grid gets finer (`grid_momentum`), for every smooth wave, over any stretch and about any centre, and so does the average momentum (`grid_average`). On each stretch the places next to the two ends read the wave just outside it, where `GridWaves.momentum` reads 0; passing the grid's bound to the whole line takes grids that widen as they get finer (`WideGrid`). Known mathematics. |
| [WideGrid](RealityCheck/WideGrid.lean) | Q9, grid and line | A grid that gets wider as it gets finer, with nothing read past its two ends: the wave's size, its squared spreads in place and in momentum, its averages and the spreads about the grid's own averages all settle on the line's (`wide_size`, `wide_place`, `wide_momentum`, `place_average`, `momentum_average`, `place_own_centre`, `momentum_own_centre`), and so does the left side of the grid's bound (`wide_up`). So the grid's exact bound reaches the line's (`bound_from_grids`). On the constructive reals there are such grids as fine as you like (`fine_rows`). The wave is handed over with one bound for all places and with areas that one step length serves (`Area.WideArea`); the bump wave has both (`wave_even`, `wave_means`). Known mathematics and physics. |
| [SpinWaves](RealityCheck/SpinWaves.lean) | M5, Q1 to Q3, Q6, on waves | Asking a wave, with the chances handed over as areas: after a yes to e, a yes to e′ has \|⟨e′\|e⟩\|² times the chance, whatever the wave was (`asked_next`), so the same question gets the same answer once the wave is scaled back to size 1 (`asks_agree`, `exists_rescaled`) and a question askew disturbs it. Three paths interfere only in pairs (`three_paths`). A full turn multiplies every spin by −1 (`full_turn`), and a step that mixes up and down is undone exactly (`mixed_back`). Known physics. |
| [PlaneArea](RealityCheck/PlaneArea.lean) | areas, for M7 | The area over the plane, as what square grids of boxes settle on: the two places may trade (`PlaneArea.swap`), since a square of boxes adds up the same by rows and by columns, and a product's area is the product of the areas (`LineArea.times`). Known mathematics. |
| [PairWaves](RealityCheck/PairWaves.lean) | M7, on waves | Two particles with spin: swapping them changes no average of the total spin, for any pair wave (`average_swapped`), and for two waves side by side the average is worked out from the two (`average_both`). Two tied to be opposite average 0 along every direction (`average_tied`). Known physics. |
| [RoundMass](RealityCheck/RoundMass.lean) | G1, G2, G5 | One curve outside a round mass, f = 1 − r_s/r. Half its steepness is the fall: from g_tt = −f, g_rr = 1/f and the geodesic equation, −r_s/(2r²) whatever the body and however fast it moves (`fall_is_half_the_slope`, `fall`). Its height is a clock's rate squared (`height_eq`, `rate_unique`). The metric and the geodesic equation are taken as given. |
| [WaveEquation](RealityCheck/WaveEquation.lean) | G6 | A plane wave F(t − z/v) of any shape that has a second slope everywhere, and bends somewhere, solves the wave equation with speed c exactly when v² = c² (`plane_solves_iff`): watched in one place it bends by F″, and walked along at one moment by F″/v². |
| [MatterEra](RealityCheck/MatterEra.lean) | K5 | In a universe of matter alone one parabola carries both the size, a = η² in conformal time, and a small ripple in step with it, δ = c·a: the size solves Friedmann's equation for matter (`friedmann`), and the ripple, at every time but 0, the growth equation δ'' + ℋδ' = (3/2)ℋ²δ (`growing_mode`). |
| [Expansion](RealityCheck/Expansion.lean) | K1, K5 | The scale factor of a flat universe of matter and a cosmological constant on the constructive reals, read from now, and its rate now by squeezing it between cubes (`near_rate`). It starts at 0, half a logarithm before now (`start`, `scale_start`), and grows at every later time (`scale_rises_from_start`); counted from the start it is the textbook sinh curve (`growth_from_start`), and the matter era's two ends, redshift 99 and 3, are placed on it exactly (`timeAt`, `scale_at_start`, `scale_at_end`). |
| [Turning](RealityCheck/Turning.lean) | turns and waves | Cosine and sine on the constructive reals, as the exponential's series weighted by 1, i, −1, −i. A hand of length 1 that turns for a time a and then for a time b multiplies the two places (`turn_add`), keeps its length (`normSq_turn`), and over a short tick t moves from 1 to 1 + it, to within t² (`turn_tick`). Known mathematics. |
| [HeatRadiation](RealityCheck/HeatRadiation.lean) | K3 | Planck's photons per mode, 1/(e^(ν/T) − 1), on the constructive reals. Multiply by e^(ν/T) and there is one photon more (`occupancy_add_one`); so it is above zero, falls with frequency, depends on ν/T alone, and (n + 1)/n multiplies when frequencies add (`photons_steps`). The formula is put in, not derived. |
| [Uncertainty](RealityCheck/Uncertainty.lean) | Q9 | Cauchy and Schwarz's and Robertson's inequalities from the four rules of an inner product alone, on any numbers a theory can bring, about any two centres (`about_bound`) and about ⟨s\|xs⟩ and ⟨s\|ps⟩, the means when s has length 1 (`robertson`); spreads stay squared, so no root is needed; where the squared spreads have roots, `lengths_bound` takes them. A symmetric observable with a step up and a step down that mirror each other (stepping one state up overlaps with another as stepping the other down) and move its readings by one even spacing is a ladder (`Ladder`); the steps alone, with no symmetry asked, are `EvenSteps`. A ladder has the bound too, with the real part of how much the state looks like itself one step on, Re ⟨s\|Us⟩, in place of ħ (`Ladder.uncertainty`). |
| [GridWaves](RealityCheck/GridWaves.lean) | Q9 | Waves on a row of points, with values in any inner product space. The uncertainty bound holds exactly for any number of points, any even spacing and any two centres, with how much the wave looks like itself one step on in place of 1 (`grid_uncertainty`); a wave on one point shows that this is needed (`one_point_no_spread`). No finite table keeps xp − px = c (`no_finite_rule`); on a ring a clock and a shift differ by the factor ζⁿ, exactly, for any ζ with ζᴺ = 1 and one amplitude at each place (`ring_rule`), and on the line turning and moving differ by e^(ist), for a spinor at each place as for one amplitude (`line_rule`). Position and momentum are symmetric between any two waves (`place_symmetric`, `momentum_symmetric`). Known mathematics. |
| [Oscillator](RealityCheck/Oscillator.lean) | Q9 | A spin ½ on a line on exact fractions: finite mixes of oscillator levels, where position and momentum step up and down; both are symmetric, and the uncertainty bound holds in every unit state. |
| [SharpPosition](RealityCheck/SharpPosition.lean) | Q9 | On the same states, position alone can be made as sharp as you like in a state of length exactly 1: averaged cut-offs of a squeezed mix, and a rational point of the circle for the length. |
| [Provers](RealityCheck/Provers.lean) | every target | Tactics that do without choice what `grind` and Mathlib's `linarith` do with it, for the arithmetic a sheet needs: `constructive_ring` (identities), `constructive_field` (identities with division) and `constructive_arith` (inequalities). |
| [Lorentz](RealityCheck/Lorentz.lean) | L1, L2, L4, L5, L6 | A velocity named by its Doppler factor (Bondi's k-calculus): its speed, its clock rate, when it is below or at light, that speeds add up (`speed_lt_speed`) by Einstein's rule w·(1 + u·v) = u + v (`vel_add`); and boosts in light-cone coordinates: they keep the interval and the forward cone, compose by multiplying factors, and are undone by the inverse factor. |
| [FourMomentum](RealityCheck/FourMomentum.lean) | L7, C1, C2 | Energy and momentum on a line in light-cone form (E + p, E − p), boosted like a displacement: a body of mass m and Doppler factor D, flashes of light, mass squared E² − p² the same in every frame, a boost carrying a balance to a balance (`boost_sub`); and Einstein's 1905 emission: a body at rest that gives off light of energy E stays at rest and its mass falls by E (`emit_rest`, `emit_massSq`). |
| [Light](RealityCheck/Light.lean) | F1, T4, C1, C2 | Maxwell's electromagnetism on a line: Coulomb's and Ampère's force laws in any units (ke, km); a plane wave solving Faraday's and the Ampère–Maxwell equations moves at a speed s with s²·km = ke (`PlaneWave.speed_sq`); d'Alembert's step on whole field profiles, undone by stepping back (`step_back`); pulses, how much of each lies on either side of x = 0 (`Pulse.split`), and the energy density of crossing waves having no cross term (`density_split`). |
| [Cone](RealityCheck/Cone.lean) | L4 | In any grid written row by row by a local rule, a change spreads at most one cell per row (`cone`, `inside`). |
| [Collision](RealityCheck/Collision.lean) | C1, C2 | Two bodies bouncing elastically on a line (Newton): kinetic energy and momentum are the same after, for any masses that don't add to zero. |
| [Exchange](RealityCheck/Exchange.lean) | C1 to C4 | If every change is a trade, the total stays: one hand-over between two parts (`transfer_total`, `transfer_moves`), pairwise trades among n parts with f i j + f j i = 0 (`pairwise_total`, Newton's third law), so a double sum may be taken in either order (`sumTo_swap`), and a quantity one step keeps is kept by any number of steps and by the step's undoing (`iter_keeps`, `flow_keeps`). |
| [Undo](RealityCheck/Undo.lean) | T4 | A step with an undoing never merges states, reaches every state, has only one undoing, composes with other such steps, and fixes the past from the present (`past_from_present`). |
| [Reversible](RealityCheck/Reversible.lean) | T4, L4 | A two-step update next = cur + μ·(cur − prev) + F(cur) undoes exactly for any F when μ is invertible; undoing is the same kind of step with 1/μ; one step's determinant is μ. |
| [Mixing](RealityCheck/Mixing.lean) | T2, T4 | Mixing two cells keeps the total and lowers p² + q² by exactly 2λ(1 − λ)(p − q)², so spread (linear entropy) never falls and rises when there is something to even out (`spread_never_falls`); and an undoable step keeps the count of distinct states (`count_kept`), which is why rising entropy needs a coarser description. |
| [Decay](RealityCheck/Decay.lean) | M2, K3 | The memoryless curve read once per step: rⁿ⁺ᵐ = rⁿ·rᵐ, positive, never rising, below 1 after a step; `stepSurvival_m2` is M2's whole survival clause for the staircase r^⌊t⌋; `planck` and `planck_mul` give 1 + 1/n = xᵏ for n = 1/(xᵏ − 1), K3's blackbody rule per frequency step. |
| [TwoSpins](RealityCheck/TwoSpins.lean) | C1 to C3 | Two coupled spins in a field, on the constructive reals: each energy state only turns, so every total stays, while the first spin's z part swings as a cosine (`swing`) and is all the way down after a quarter turn of the exchange's phase (`z_flip`). The same pair read as two particles trades momentum in a box or angular momentum on a ring, by the same swing. The four states are proved to be the energy states (`energy_states`), with the total as the energy's average (`energy_is_average`). Put in: the energy with its two couplings, that a state turns at the rate of its energy, and which two waves the particles' levels are. Quantum mechanics' exact model uses it. |
| [ExponentialDecay](RealityCheck/ExponentialDecay.lean) | M2 | The survival chance e^(−Γt) on the constructive reals: every equal time costs the same factor (`survival_add`), and a short tick t costs the share Γt, to within its square (`survival_tick`). `survival_steps` is all that M2 asks of the curve, for any rate above zero. It is the limit of equal ticks (`survival_limit`), and the only curve with no memory at that rate (`survival_only`). That there is no memory, and the rate, are put in. Quantum mechanics' exact model uses it. |
| [SmoothCurves](RealityCheck/SmoothCurves.lean) | M2, C2, C3 | Slopes on the constructive reals: the exponential is as steep as it is high (`hasSlope_exp`), cosine and sine have the slopes −sin and cos (`hasSlope_cos`, `hasSlope_sin`), a decaying sample falls at the rate Γ times what is left (`survival_slope`), and a plane wave e^(ikx) carries momentum k (`wave_momentum`). Known mathematics. |
| [Complex](RealityCheck/Complex.lean) | Q1 to Q6 | Complex numbers with parts in any commutative ring (the fractions, or the constructive reals), usable as a theory's amplitudes: i² = −1, a squared size that multiplies (and, where the order can be decided, vanishes only at zero), the interference term (`normSq_add`), a dark fringe (`dark`), a two-state step that keeps total probability (`mix_unitary`), and probabilities of a unit pair adding to 1 (`born_total`). |
| [Lift](RealityCheck/Lift.lean) | every sheet with an exact core | Carrying a kit on the fractions to larger numbers, such as the constructive reals: the same states, every reading at the place of the same fraction, and one proof per goal for all such numbers (`Goals.q1_carry` and so on). It asks only for a copy of the fractions that keeps sums, products, 1 and order (`FractionEmbedding`). |
| [Derive](RealityCheck/Derive.lean) | every derived-number target | Formulas in declared inputs (`Formula`, with sums, products, quotients, powers and roots), what it means for one to take a value (`Eval`), and the proof a derived number needs (`Derived`): for input values within two standard deviations of the declared ones, the formula lands in the measured range; `within_override` lets one input with an uncertainty take a value inside its two standard deviations, where a formula needs an exact root. |
| [Contextual](RealityCheck/Contextual.lean) | Q10 | Nine yes-or-no results fixed in advance give the square's sum (three row products and two column products, less the third column's) a value within ±4 (`ksRow_bound`), and any weighted mix of fixed results stays within 4 (`ks_mix`), so no model with pre-existing values meets Q10 (`noncontextual_misses_q10`). |
| [Bell](RealityCheck/Bell.lean) | Q5 | Fixed answers give a CHSH sum of exactly ±2, and any weighted mix of them stays within 2 (`chsh_mix`), so no local model meets Q5 (`local_misses_q5`); correlations that are dot products of unit directions lie in [−1, 1], have S² ≤ 8 (Tsirelson, as a sum of squares and as an inequality), reach 2√2 where √2 exists, and reach 2.8 with rational settings from the 3-4-5 triangle (`chsh_345`). |
| [Hydrogen](RealityCheck/Hydrogen.lean) | Q7 | Hydrogen's levels −1/2n² (in atomic units): negative, rising, crowding toward 0, with the gaps in the ratios 1 − 1/n²; Bohr's orbit conditions give exactly these energies (`bohrBound_iff`), and so does Schrödinger's radial equation, through its series recurrence, which stops (a bound state) exactly when κ = 1/n (`schrodingerBound_iff`). That the series must stop for the state to be normalizable is not proved. |
| [MatterWaves](RealityCheck/MatterWaves.lean) | G13, G14, Q12 | A matter wave in the potential m·g·z: to first order its wave number falls by m²g·z/(ħ²k₀), so two paths around an area A differ in phase by 2π·λ·m²·g·A/h² (`cowPhase_eq`); with 2m²gℓ³ = ħ², a shifted, scaled solution of Airy's equation solves Schrödinger's equation with energy m·g·ℓ·a, slopes included (`airy_solves`), and turns back at a·ℓ (`bounce_turning`); a single-valued wave of charge q round a ring allows exactly the fluxes n·h/q (`fluxAllowed_iff`). |

The calculus layer's kits (Mathlib; `import RealityCheckCalculus`):

| Kit | For | What it proves |
|---|---|---|
| [Reals](RealityCheckCalculus/Reals.lean) | every target | `realScalars`: the real numbers as a theory's numbers, so a goal can be proved with square roots, exponentials and limits. |
| [Growth](RealityCheckCalculus/Growth.lean) | K1, K2, K5 | A function with a positive derivative is growing there, and one with a positive second derivative bends upward (it speeds up), stated the way the goals ask. |
| [Decay](RealityCheckCalculus/Decay.lean) | M2 | The exponential survival curve over the reals: starts at 1, falls, is memoryless, and has the derivative −λ·S. |
| [Planck](RealityCheckCalculus/Planck.lean) | K3 | On Mathlib's reals, beside the core kit HeatRadiation: the blackbody occupancy 1/(e^x − 1) and its rule 1 + 1/n = e^x. |
| [Airy](RealityCheckCalculus/Airy.lean) | G14 | If f solves Airy's equation f'' = x·f, then f(z/ℓ − a) has the derivatives that make it solve Schrödinger's equation in the potential m·g·z with energy m·g·ℓ·a, when 2m²gℓ³ = ħ². Which solution (Ai) and where its zeros lie are not proved. |
| [Uncertainty](RealityCheckCalculus/Uncertainty.lean) | Q9, Q3 | Waves as Schwartz functions from the line to any complex inner product space. Position (`xOp`, multiply by x) and momentum (`pOp`, −i d/dx) acting on waves, both symmetric and obeying x p − p x = i (`canonical`); the spreads Q9 asks for worked out from them, and their product at least ħ/2 for every unit wave, by integration by parts and Cauchy–Schwarz (`weyl`, `heisenberg`, Weyl's proof); a unit wave as narrow as you like (`narrow`); no three-way term in the size of a sum (`sorkin`). The bound is also the limit of finite steps: see FiniteUncertainty. |
| [FiniteWeyl](RealityCheckCalculus/FiniteWeyl.lean) | Q9 | Weyl's finite model: a wave on a ring of N points, a clock (position as a phase) and a shift (momentum). Shifting after clocking picks up the phase ω^(mn), exactly, over any commutative ring (`weyl_finite_pow`); with ω = e^{2πi/N} and spacing √(2π/N) that phase is the line's e^{ist} at the grid points (`weyl_ring`), and it tends to e^{ist} for every s and t as N grows (`phase_limit`), so the line's rule (`weyl_line`) is the limit of the ring's. Bounding result: no N × N matrices have X P − P X = c with c ≠ 0 (`no_canonical`, by traces). The uncertainty bound is in FiniteUncertainty. |
| [FiniteUncertainty](RealityCheckCalculus/FiniteUncertainty.lean) | Q9 | The uncertainty bound as a limit of finite steps. Robertson's inequality for any symmetric pair (`robertson`). A segment of N points with position (multiply by x_k) and momentum (the central difference): both symmetric, and X P − P X = (i/2)(S + S†) exactly, ends included. An exact bound for every N: \|Re⟨ψ, Sψ⟩\| ≤ 2 σ_X σ_P (`finite_heisenberg`). A Schwartz wave sampled with spacing √(2π/N): Riemann sums converge (`riemann_limit`), the finite spreads tend to the wave's and Re⟨ψ, Sψ⟩ to its size (`spreads_tendsto`), so 1 ≤ 2 σ_X σ_P is their limit (`heisenberg_limit`). The segment's own averages tend to the wave's (`means_tendsto`), so the same holds with every spread taken about the segment's own averages (`own_spreads_tendsto`, `heisenberg_limit_own`). Bounding result: a wave on one point has no position spread, so the plain bound fails at every N (`spike_no_spread`). |
| [Ripples](RealityCheckCalculus/Ripples.lean) | none now | Kept for now; the core kit MatterEra has taken its place. The same two facts on Mathlib's reals. |

**Credit: PhysLean.** [PhysLean](https://github.com/leanprover-community/physlib) (the `Physlib` package, Apache 2.0)
proves two results that sit next to these goals: position and momentum don't commute, x·(pψ) − p(xψ) = iℏψ, on smooth
fast-falling wavefunctions in any number of directions (`position_commutation_momentum_apply`; Q1, Q9), and the
exponentially expanding universe has a constant Hubble rate σ·√(Λ/3)·c (`hubbleConstant_deSitterScaleFactor`; K1, K2).
Reality Check doesn't depend on it.

No kit scores anything, and CI audits both layers.

[Theories/SpecialRelativity.lean](Theories/SpecialRelativity.lean), [Theories/Newton.lean](Theories/Newton.lean)
and [Theories/QuantumMechanics.lean](Theories/QuantumMechanics.lean) build their own pieces on the sheet and prove
the goals for those, citing the Lorentz, Complex and Bell kits for the algebra.
[Theories/GeneralRelativity.lean](Theories/GeneralRelativity.lean) meets two derived numbers (light bending and the radar delay past the Sun), and [Theories/LambdaCDM.lean](Theories/LambdaCDM.lean) meets one (the afterglow's temperature at an earlier time).

## What it can't do yet

- **It can't check that a theory's pieces are its real ones.** A goal is proved about what the theory hands over,
  and a toy piece can pass one goal ([examples/ToyTheory.lean](examples/ToyTheory.lean) passes T4 with a two-bit
  system). What limits that is that every goal is about one model, and that the pieces are there for readers to
  judge, as with any formal statement of a physical theory.
- **It can't check a derived number's formula.** A derived number must come from declared inputs by a formula
  proved to land in the range, the target's own measurement is barred, and a bare literal doesn't count. But the
  formula itself, and the whole numbers inside it, are the theory's word: general relativity's sheet writes
  4GM/(c²R) for light bending and 2GM/c³ for the radar delay, and derives neither in Lean from the field equations. Readers judge the formula.
  The thinnest case is K7 (added Dec 6, 2026): the afterglow's temperature at redshift 0.89 is today's temperature
  times 1.89, so ΛCDM's sheet meets it with one multiplication, and any theory that writes T₀·(1 + z) passes. Q12
  is as thin (h/2e from two defined constants); no sample sheet claims it, because the 2 rests on the pairing
  theory of superconductors, which no sheet's model holds.
- **Some goals are easy to pass with thin pieces.** Since the review of Dec 8, 2026 these are marked **weak** in
  [TARGETS.md](TARGETS.md), 19 of them, and a proof of one counts only with a `built` sentence (see
  [the rule](#the-rule)). Among them: F3 (the strong coupling over a window of scales: `1/μ` passes); T3 and F5
  (a declared function or coupling can be written to fit); Q5 (a table of chances passes; what carries the content is the proved classical
  bound in the Bell kit); Q10 (the same for the square, with the proved bound for fixed results in the Contextual
  kit); L7 (the masses and the energy given off are declared, so they can be written to fit); Q7, K5 and K6 (a
  piece only that goal reads). [examples/Cheater.lean](examples/Cheater.lean) passes nine of them with a lookup
  table. What a goal does rule out is
  a model with nothing in it: [examples/Degenerate.lean](examples/Degenerate.lean) proves an empty-handed model
  meets none of the structure and window goals, and [CHANGELOG.md](CHANGELOG.md) lists the loopholes closed.
- **Some targets are provisional.** Where a tolerance or a source has not been re-opened, the target carries a
  note saying which part, and no unconfirmed number sets a window that scores a target. [TARGETS.md](TARGETS.md) marks
  each one. Seven of the first 69 stayed provisional
  after the Dec 7, 2026 pass back to the sources: M2, F1, G2, L1, T5, K3 and K5 (G7, G4, Q12 and Q7 were
  confirmed, Q7's window tightened to 2 parts in 10⁶, and G7, the shadow of the black hole at our galaxy's centre, now has a goal anyone can meet). T5, one
  of the targets added on Dec 6, is provisional in its width only (the window is the spread of samples in a data
  table, not a quoted uncertainty). G13's window
  covers two analyses that differ by more than their errors, and the best runs sit up to 1% below the formula;
  the target says so. One planned clause was
  left out for that reason: L1 does not yet hold the Fizeau window for how speeds compose.
- **Few sheets use the calculus layer yet.** The layer and its kits are there; most of the sample sheets' proofs
  are over the library's fractions, which also keeps them choice-free. A richer shared language for fields, states and time evolution is in
  [PhysLean](https://github.com/leanprover-community/physlib).
- **The overlap tier is words, not Lean goals.** Its three requirements are stated precisely with sources, but
  none has a Lean goal yet, so a theory's answer there is a label and never a score. The domain tags are a first
  pass by one rule ([docs/DOMAINS.md](docs/DOMAINS.md)); a corrected tag changes scores and goes through the
  changelog.
- **The list is not finished.** Propose a target with its measurement and source; ids are permanent and a
  retired target keeps its id.

## Theories run against it

Each theory is graded on the domains it declares. **Met in its own domains** is the score. **Whole list** is the
same sheet against every target, so nothing is hidden. The overlap tier is shown apart and never counted.

The scores of the sample theories, Newton's mechanics to string theory and loop quantum gravity, are on
[theory-pages/README.md](theory-pages/README.md). That page and each theory's own page are written from the answer
sheets by the Theory pages workflow on every change to the theories or the targets, so they are always current; this
page doesn't copy them.

Read the gaps with care: the distance between string theory or loop quantum gravity (0) and the Standard Model is
mostly formalization effort, not physics. String theory has 38 answers established in the literature and not yet
proved here, and nobody has built either sheet's results in Lean; the score measures what has been formalized under
one rule, not which theory is right. The scores dropped on Dec 8, 2026, when a proof of a weak goal or a derived
number began to count only with a sentence saying where its pieces are built ([the rule](#the-rule)): general
relativity's five derived numbers, the Standard Model's fitted pieces and every sheet's typed-in force laws for F1
no longer count. The history below gives the scores as they stood on each date.

Reading it: only a target proved in Lean counts. On Dec 6, 2026 most of the results the theories are known to give
were proved here: the Standard Model now
meets twenty-five of its forty-nine, general relativity and quantum mechanics thirteen each, special relativity ten
of fourteen, Newton six of twenty-four and ΛCDM two of ten, each with a model or a derived number built on its own
sheet. Where a formula is written in rather than derived, or a sheet's model is thin, its note says so. Later
that day six loose targets were tightened: conservation (C1 to C3) now needs two parts
that each move as if alone until they meet, and trade what the total keeps; T4 needs an echo, a coarse state that
changes and then comes back undone; M1 needs every decaying kind to decay; M10 asks only for what is seen. The
scores held: Newton and special relativity now pass C1 to C3 with a real collision, and Maxwell's two conservation
passes, which used the halves of space as parts, became "Not yet in Lean" (outside his domain, so his score is the
same). Where a theory's result is established in the literature
and not formalized here, its page says "Not yet in Lean", kept apart from "Ruled out". Newton's sixteen ruled-out
answers are all inside his own domains (light bending, Mercury, clocks, gravitational waves, the radar delay, the
speed limit, mass lost against energy given off, and since Dec 6, 2026 the two neutron results in Earth's gravity, which carry the gravity tag); his six on quantum targets are now outside his domain and count neither way. Maxwell's domain is small (five
targets), and the table says so. String theory and loop quantum gravity claim to cover everything, so they are
graded on every target and asked for the overlap tier. The Standard Model with general relativity declares all seven
domains and is graded on every target, but it is two theories side by side that are known not to agree where gravity and
quanta meet, so it does not claim to unify and is not asked for the overlap tier
([docs/DOMAINS.md](docs/DOMAINS.md) says why for each sheet). Since Dec 7, 2026 it hands over the Standard Model,
general relativity and ΛCDM sheets' pieces side by side and meets what each of them meets (36 of the 69 targets listed then), with their
proofs; nothing couples quanta to gravity, so the two targets where they meet (G13, G14) stay open. Also on Dec 7, 2026 the run began taking models built on
Mathlib's reals: Lean can't compile the reals, so the run reads only such a model's predicted
numbers, and every proof is checked as usual. ΛCDM moved to the reals and met four of the ten targets then listed for it: its own scale factor
for matter and the cosmological constant grows now at the rate galaxies recede (K1), Planck's spectrum (K3), the
ripples (K5, now with ΛCDM's own expansion and the matter era's growing mode, the cosmological constant's small
correction to the ripple left out), and the afterglow's earlier temperature (K7). K1 and K3 are thin in places:
recession at H·d and the slowing by a(now)/a(t) hold in any expanding universe, and the afterglow's unevenness is
handed over at the size of the fitted ripples, not worked out. Quantum mechanics moved to the reals the same way, on top
of an exact rational core: every rational reading is carried over unchanged (RealityCheck/Lift.lean), and
the two pieces that need the reals are each proved to be the limit of finite steps. An excited atom's decay (M2)
is the limit of equal ticks, each losing the same small fraction, and two coupled spins pass energy between them
(C1) with an evolution that is the limit of first-order steps. The same pair, read as two particles in plane waves,
trades momentum in a box with its ends joined (C2) and angular momentum on a ring (C3); a sheet may now hand over
more than one conservation model for this. M2, C2 and C3 are thin: the decay rate and the swapping force are
written in. Then its states became spin and wave together, a spin ½ at each place: the rational core sits inside
exactly, so its results are proved again on the waves, and the uncertainty principle (Q9) is proved with both spreads
worked out from the wave. The rule behind it, in Weyl's form, is proved as a limit of finite steps (a clock and a
shift on a ring of N points, FiniteWeyl), and so is the bound: on a segment of N places an exact bound holds for
every N, and for a sampled wave the finite spreads tend to the wave's (FiniteUncertainty). In its plain form the
bound fails at every N, so the finite form carries a factor that tends to 1.

- [Root Composition](https://github.com/BrennanRPope/root-composition), where the list started. It claims to
  unify, so it is graded on every target and asked for the overlap tier. Its answers live in its own repo, it runs this
  repo's reusable workflow, and its live score is
  [here](https://github.com/BrennanRPope/root-composition/blob/reality-check-results/REALITY-CHECK.md).
- [Every sample theory, side by side](theory-pages/README.md), each with its own page: theories from the past
  (Newton's mechanics and gravity, Maxwell's electromagnetism, special relativity, Bohr's atom) and leading
  theories today (general relativity, quantum mechanics, the Standard Model, ΛCDM cosmology, the Standard Model
  with general relativity, string theory, loop quantum gravity). The answer sheets are in [Theories/](Theories),
  a first pass with sources named in each, scored by the same rule as any theory.

## Licence

Apache-2.0 ([LICENSE](LICENSE)). Started by Brennan Pope, December 2026.
