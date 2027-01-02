# A sheet on Mathlib, from outside

**What this is.** A small theory in its own package that plays a stranger: it is proved on Mathlib's real numbers and uses nothing of
Reality Check's but the core. CI sends it through the public workflow ([outside-sheet.yml](../../.github/workflows/outside-sheet.yml)),
so every pull request tests that a theory written on Mathlib can plug in. Other libraries aren't tested here.
Part of [Reality Check](../../README.md). No score rests on it.

To write a sheet on the reals of your own, copy [RealityCheckAnswers.lean](RealityCheckAnswers.lean): the reals come in
with one line, and the audit checks that the stand-in the run computes with agrees with the model. That check catches
honest slips; it isn't a guard against someone set on getting round it.

Pieces you already have on Reality Check's fractions carry over in one step: `realEmbedding` in the same file is the copy of the fractions
inside Mathlib's reals that `Quanta.carry` and `Derived.carry` ask for, and two lines under it show both.

**Keeping it in step.** The workflow runs from the top of this repo, where the main [lean-toolchain](../../lean-toolchain) decides the Lean
version, so the example's must be the same. Raising Reality Check's Lean version means raising the example's too, with
the Mathlib release made for it (`lean-toolchain`, `lakefile.toml` and `lake-manifest.json` here). The run also needs
Mathlib's download server, for the prebuilt files.
