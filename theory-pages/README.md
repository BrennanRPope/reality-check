# Theories run against Reality Check

How far each theory gets on the targets in [TARGETS.md](../TARGETS.md), under one rule for all: a target counts as met only when the theory proves its goal in Lean from its own starting points (Derived). Every answer also carries a label. **Not yet in Lean** means the theory is known to give this, derived in the published literature the answer names, and nobody has formalized it here: that is different from **Ruled out**, where the theory gets it wrong. **Input** is a measured constant the theory takes as given. The others are Partly derived, Adapted (made to fit), Unproven (leaned on without proof), Does not apply (the number is inferred through another theory's model) and Not yet.

**Each theory is graded on what it claims to cover** ([docs/DOMAINS.md](../docs/DOMAINS.md)). Every target is tagged with one or more of seven domains, each sheet declares its domains, and its score is the targets met out of the targets in those domains. Targets outside them are shown as "outside its domain": they count neither for nor against the theory, so Newton is not marked wrong about quanta it never spoke of. Its wrong answers inside its own domains still count. The table shows how many domains each theory declares, so a small test reads as a small test, and the **Whole list** column gives the same sheet against all the targets. A theory that claims to unify everything is graded on every domain, and is also asked for the **overlap tier**: three consistency requirements for where domains meet (black hole interiors, the very early universe, black hole entropy). Those are not measurements, none has a Lean goal yet, and they are never counted in a score.

**Choice-free** counts the met targets whose proofs do without the axiom of choice, so each could in principle be run to produce what it says exists. It never lowers a score: a target proved with choice is met just the same ([why both are shown](../README.md#proofs-without-choice)).

**Read the gaps with care.** The distance between string theory or loop quantum gravity (0) and the Standard Model is mostly formalization effort, not physics: their results are established in the literature ("Not yet in Lean") and nobody has built them in Lean here. The score measures what has been formalized under one rule, not which theory is right. Since the review of Dec 8, 2026, a goal that can be passed by typing the answer into a piece (marked weak in TARGETS.md, and every derived number) counts only when the answer says where its pieces are built; the sample scores dropped when that rule came in.

These answer sheets are a first pass with sources named in each, written Dec 3 to 5, 2026, and re-scored on Dec 5 against the audited targets ([docs/TARGET-AUDIT.md](../docs/TARGET-AUDIT.md)) and again by domain, and on Dec 6 with seven targets added and the results each theory is known to give proved in Lean where the runner allows. Corrections from people who know these theories are welcome. Only a target proved in Lean counts. Some passes are thin, and each sheet says so: a few formulas are written in rather than derived, and some conservation targets pass on a single free body. String theory, loop quantum gravity and the combined Standard Model + general relativity sheet meet none yet. Where a result is established in the literature but not proved here, the page says "Not yet in Lean", which is a statement about the formalizing, not about the theory; most of what is left needs real-number models, which the runner does not take yet.

![Progress by label for each theory](compare.svg)

## Theories from the past

| Theory | Domains it declares | Met in its own domains | Of those, choice-free | Whole list | Inputs needed | Derived | Not yet in Lean | Partly derived | Input | Adapted | Unproven | Ruled out | Not yet | no answer | Outside its domain | Overlap tier (not counted) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| [Newton's mechanics and gravity (1687)](newton/) | 2 of 7: gravity; spacetime and motion | **6 of 44** | 6 | 6 of 122 | 0 | 6 | 0 | 0 | 0 | 1 | 0 | 16 | 1 | 20 | 78 | not asked |
| [Maxwell's electromagnetism (1865)](maxwell/) | 1 of 7: light and electromagnetism | **0 of 10** | 0 | 1 of 122 | 0 | 0 | 1 | 2 | 0 | 1 | 0 | 1 | 0 | 5 | 112 | not asked |
| [Special relativity with Maxwell's electromagnetism (1905)](special-relativity/) | 2 of 7: light and electromagnetism; spacetime and motion | **9 of 20** | 9 | 9 of 122 | 0 | 9 | 1 | 1 | 0 | 2 | 0 | 1 | 0 | 6 | 102 | not asked |
| [Bohr's atom (1913)](bohr-atom/) | 1 of 7: quantum and atomic | **1 of 41** | 1 | 1 of 122 | 0 | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 17 | 21 | 81 | not asked |

## Leading theories today

| Theory | Domains it declares | Met in its own domains | Of those, choice-free | Whole list | Inputs needed | Derived | Not yet in Lean | Partly derived | Input | Adapted | Unproven | Ruled out | Not yet | no answer | Outside its domain | Overlap tier (not counted) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| [General relativity (1915)](general-relativity/) | 2 of 7: gravity; spacetime and motion | **8 of 44** | 8 | 8 of 122 | 18 | 8 | 0 | 6 | 1 | 6 | 0 | 1 | 2 | 20 | 78 | not asked |
| [Quantum mechanics (1925–1932)](quantum-mechanics/) | 1 of 7: quantum and atomic | **12 of 41** | 11 | 15 of 122 | 9 | 12 | 1 | 2 | 0 | 3 | 0 | 1 | 1 | 21 | 81 | not asked |
| [The Standard Model (quantum field theory)](standard-model/) | 4 of 7: light and electromagnetism; quantum and atomic; particles and nuclei; spacetime and motion | **17 of 79** | 17 | 17 of 122 | 18 | 17 | 7 | 9 | 6 | 5 | 0 | 1 | 4 | 30 | 43 | not asked |
| [ΛCDM, the standard model of cosmology](lambda-cdm/) | 1 of 7: cosmology | **1 of 14** | 0 | 1 of 122 | 5 | 1 | 1 | 2 | 3 | 3 | 0 | 0 | 0 | 4 | 108 | not asked |
| [Standard Model + general relativity](standard-model-gr/) | all 7 | **22 of 122** | 22 | 22 of 122 | 38 | 22 | 13 | 11 | 7 | 14 | 0 | 2 | 0 | 53 | 0 | not asked |
| [String theory](string-theory/) | all 7 (claims to unify) | **0 of 122** | 0 | 0 of 122 | 0 | 0 | 38 | 9 | 0 | 6 | 3 | 0 | 13 | 53 | 0 | O1 partly derived, O2 unproven, O3 partly derived |
| [Loop quantum gravity](loop-quantum-gravity/) | all 7 (claims to unify) | **0 of 122** | 0 | 0 of 122 | 0 | 0 | 8 | 23 | 0 | 4 | 30 | 0 | 4 | 53 | 0 | O1 partly derived, O2 partly derived, O3 adapted |

## Theories that run it themselves

- [Root Composition](https://github.com/BrennanRPope/root-composition/blob/reality-check-results/REALITY-CHECK.md): it claims to unify, so it is graded on every domain and asked for the overlap tier. Its answers live in its own repo, and it runs this repo's reusable workflow on every push.
