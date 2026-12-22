# Releases

[CHANGELOG.md](CHANGELOG.md) records every change to a target's statement. This page records releases. A release is made by itself (`.github/workflows/release.yml`) when VERSION names a version with no tag yet; its notes are that version's section here.

## v0.2.0 (Dec 22, 2026)

DOI: [10.5281/zenodo.25535753](https://doi.org/10.5281/zenodo.25535753).

**In one line:** a theory can now bring real numbers built without the axiom of choice, every score says how much of it
is proved without choice, and the list has grown from 69 targets to 122.

**What's new**

- **Constructive real numbers.** The goals no longer need numbers that can always be told apart from zero, so real
  numbers built without choice can meet them. One interface covers those, the fractions and Mathlib's reals, and the
  library brings its own constructive reals, with an exponential and roots ([docs/NUMBERS.md](https://github.com/BrennanRPope/reality-check/blob/v0.2.0/docs/NUMBERS.md)). 28 goals
  were reworded for this. Each keeps its physics and its window, and Lean proves that the new wording agrees with the old one on any
  ordered field whose order can be decided (F3 is the exception: its only change is that the coupling is handed proofs that its
  arguments are above zero).
- **A second figure on every score.** Each score page says how many met targets are proved without the axiom of choice,
  counted by Lean ([README](https://github.com/BrennanRPope/reality-check/blob/v0.2.0/README.md#proofs-without-choice)). Using choice never lowers a score. A theory that
  wants the stricter bar can ask for it with `logic := .constructive`. The core library holds itself to it, and CI fails
  if a proof there starts to use choice.
- **122 targets, up from 69.** The 53 new ones are measured results that physicists test theories against, from the
  neutron's lifetime to black hole ringdowns ([TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/v0.2.0/TARGETS.md)). Each is a number to derive from declared
  inputs, with a window from its source. [docs/CURATION.md](https://github.com/BrennanRPope/reality-check/blob/v0.2.0/docs/CURATION.md) says why each is there and what was left out.
- **Targets state observations only.** The wording of 25 targets no longer says what a theory predicts, and nine goals
  now ask only for what was measured.
- **Written-in answers no longer count.** 19 targets are marked weak, because their goal can be passed by typing the
  answer into a piece. A proof of one of those, or of a derived number, counts only when the sheet says where its pieces
  are built. Lean can't check that sentence, so the score page prints it.

**Scores are not comparable with v0.1.0.** They fell, because the counting got stricter and the list got longer. In its
own domains general relativity went from 13 of 24 to 8 of 44, quantum mechanics from 15 of 20 to 12 of 41, and ΛCDM from 4 of 10 to 1 of 14. The Standard Model with general relativity went from 36 of 69 to
22 of 122. Every target a sample theory meets inside its own domains now has a proof without choice
([theory-pages/](https://github.com/BrennanRPope/reality-check/blob/v0.2.0/theory-pages/README.md)).

**What a sheet may have to change**

- A model that left out its number system and used `Rat` adds `sc := ratScalars`, or writes `Fraction` for `Rat` to
  have its proofs counted as choice-free.
- Pieces that blow up somewhere, such as a pull at distance zero, take a proof that their argument is above zero.
- A sheet's own number system needs an order that can be decided, or its own `ConstructiveOrderedField`.
- [CHANGELOG.md](https://github.com/BrennanRPope/reality-check/blob/v0.2.0/CHANGELOG.md) has every change, and [docs/NUMBERS.md](https://github.com/BrennanRPope/reality-check/blob/v0.2.0/docs/NUMBERS.md) shows each reworded goal before and after. A
  sheet that isn't ready can stay on the old list: use `run.yml@v0.1.0` and set `targets-ref: v0.1.0` under `with:`.

**Limits**

- **A met target is a consistency check.** It shows that the pieces a sheet hands over meet the goal, not that the theory
  is right or that the pieces are its own.
- **24 of the 122 targets are provisional:** a source, tolerance or window named on the target still waits on a check. The 53
  new targets were each read in the source named on them, but have not been through the full audit the older ones had.
- **Only the core layer is free of choice.** The calculus layer on Mathlib and the PhysLean layer use it, as those
  libraries do.
- **The overlap tier is still words.** Its three requirements have no Lean goals yet and are never counted.
- **Future work:** the design plan ([docs/DESIGN.md](https://github.com/BrennanRPope/reality-check/blob/v0.2.0/docs/DESIGN.md)) is not built. No theory meets every target, so the
  strict run fails, as it should.

## v0.1.0 (Dec 8, 2026)

The first release, out alongside Root Composition v0.9.0. DOI: [10.5281/zenodo.24965709](https://doi.org/10.5281/zenodo.24965709).

**What's in it**

- **69 targets** in nine areas, each stated about observations, not about a theory ([TARGETS.md](TARGETS.md)).
  Every target was audited against its sources in December 2026 ([docs/TARGET-AUDIT.md](docs/TARGET-AUDIT.md)).
  Target ids are permanent; statement changes are in [CHANGELOG.md](CHANGELOG.md).
- **Grading by domain.** Seven domains; a theory is scored on the targets in the domains it claims, and a theory
  that claims to unify everything is also asked for an overlap tier ([docs/DOMAINS.md](docs/DOMAINS.md)).
- **Labels.** Each answer is derived, partly derived, adapted (forced fits included) or unproven; only derived
  answers count toward the score.
- **Eleven sample answer sheets** with theory pages ([theory-pages/](theory-pages/)): Newton, Maxwell, special
  relativity, Bohr's atom, general relativity, quantum mechanics, the Standard Model, ΛCDM, the Standard Model with
  general relativity, string theory and loop quantum gravity. At this release quantum mechanics meets 15 of the 20
  targets in its domain, general relativity 13 of 24, and the Standard Model with general relativity 36 of 69.
- **Three Lean layers.** Core Lean (targets, goals, runner, audit and kits, no Mathlib), a calculus layer on
  Mathlib (real numbers, derivatives, integrals; for example the uncertainty bound proved as the limit of exact
  finite bounds), and kits that restate PhysLean results with credit. The kit audit checks that every kit rests
  only on Lean's standard axioms (2084 declarations at this release).
- **Plug in your own theory** with the reusable workflow ([README](README.md#start-here-bringing-your-own-theory)).
  From this release a sheet can pin `run.yml@v0.1.0` instead of `@main`.
- **Maps of the list.** Which targets a theory predicted before they were measured
  ([docs/PREDICTIONS.md](docs/PREDICTIONS.md)) and a grid of regimes of nature with its gaps
  ([docs/REGIMES.md](docs/REGIMES.md)).
- **The design plan** ([docs/DESIGN.md](docs/DESIGN.md)), still a plan: version tags on every claim, forks of a
  theory as folders, and a default fork per theory.

**Limits.** Seven targets are still provisional and six can be passed with thin pieces ([docs/TARGET-AUDIT.md](docs/TARGET-AUDIT.md)). The design plan is not built yet. No
theory meets every target, so the run fails, as it should.
