# Releases

[CHANGELOG.md](CHANGELOG.md) records every change to a target's statement. This page records releases. A release is made by itself (`.github/workflows/release.yml`) when VERSION names a version with no tag yet; its notes are that version's section here.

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
