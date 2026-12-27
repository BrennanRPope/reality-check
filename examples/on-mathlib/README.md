# A sheet on Mathlib, from outside

**What this is.** A small theory in its own package that plays a stranger: it is proved on Mathlib's real numbers and uses nothing of
Reality Check's but the core. CI sends it through the public workflow with no `layers:` ([outside-sheet.yml](../../.github/workflows/outside-sheet.yml)),
so the claim that any theory can plug in, whatever library it was written on, is tested on every pull request.
Part of [Reality Check](../../README.md). No score rests on it.

To write a sheet on the reals of your own, copy [RealityCheckAnswers.lean](RealityCheckAnswers.lean): the reals come in
with one line, and the audit checks that the stand-in the run computes with agrees with the model.
