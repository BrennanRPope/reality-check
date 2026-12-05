# Theories run against Reality Check

How far each theory gets on the targets in [TARGETS.md](../TARGETS.md), under one rule for all: a target counts as met only when the theory proves its goal in Lean from its own starting points (Derived). Every answer also carries a label. **Not yet in Lean** means the theory is known to give this, derived in the published literature the answer names, and nobody has formalized it here: that is different from **Ruled out**, where the theory gets it wrong. **Input** is a measured constant the theory takes as given. The others are Partly derived, Adapted (made to fit), Unproven (leaned on without proof), Does not apply (the number is inferred through another theory's model) and Not yet.

These answer sheets are a first pass with sources named in each, written Dec 3 to 5, 2026, and re-scored on Dec 5 against the audited targets ([docs/TARGET-AUDIT.md](../docs/TARGET-AUDIT.md)). Corrections from people who know these theories are welcome. Only a target proved in Lean counts, so most meet few: quantum mechanics, special relativity and Newton meet some with small models built on their own sheets, and general relativity meets one derived number (light bending, from declared inputs). The Standard Model, ΛCDM, string theory and loop quantum gravity meet none yet; where their results are established in the literature the page says "Not yet in Lean", which is a statement about the formalizing, not about the theory.

![Progress by label for each theory](compare.svg)

## Theories from the past

| Theory | Met (derived) | Inputs needed | Derived | Not yet in Lean | Partly derived | Input | Adapted | Unproven | Ruled out | Not yet |
|---|---|---|---|---|---|---|---|---|---|---|
| [Newton's mechanics and gravity (1687)](newton/) | **2 of 56** | 0 | 2 | 4 | 1 | 0 | 1 | 0 | 16 | 32 |
| [Maxwell's electromagnetism (1865)](maxwell/) | **0 of 56** | 0 | 0 | 7 | 3 | 0 | 2 | 0 | 1 | 43 |
| [Special relativity with Maxwell's electromagnetism (1905)](special-relativity/) | **4 of 56** | 0 | 4 | 6 | 1 | 0 | 2 | 0 | 1 | 42 |
| [Bohr's atom (1913)](bohr-atom/) | **0 of 56** | 0 | 0 | 1 | 0 | 0 | 1 | 6 | 1 | 47 |

## Leading theories today

| Theory | Met (derived) | Inputs needed | Derived | Not yet in Lean | Partly derived | Input | Adapted | Unproven | Ruled out | Not yet |
|---|---|---|---|---|---|---|---|---|---|---|
| [General relativity (1915)](general-relativity/) | **1 of 56** | 5 | 1 | 10 | 8 | 1 | 4 | 4 | 1 | 27 |
| [Quantum mechanics (1925–1932)](quantum-mechanics/) | **6 of 56** | 0 | 6 | 8 | 2 | 0 | 5 | 3 | 5 | 27 |
| [The Standard Model (quantum field theory)](standard-model/) | **0 of 56** | 3 | 0 | 28 | 3 | 3 | 4 | 1 | 1 | 16 |
| [ΛCDM, the standard model of cosmology](lambda-cdm/) | **0 of 56** | 3 | 0 | 4 | 2 | 3 | 3 | 18 | 0 | 26 |
| [Standard Model + general relativity](standard-model-gr/) | **0 of 56** | 4 | 0 | 37 | 5 | 4 | 7 | 1 | 2 | 0 |
| [String theory](string-theory/) | **0 of 56** | 0 | 0 | 30 | 9 | 0 | 4 | 2 | 0 | 11 |
| [Loop quantum gravity](loop-quantum-gravity/) | **0 of 56** | 0 | 0 | 7 | 18 | 0 | 4 | 23 | 0 | 4 |

## Theories that run it themselves

- [Root Composition](https://github.com/BrennanRPope/root-composition/blob/reality-check-results/REALITY-CHECK.md): its answers live in its own repo, and it runs this repo's reusable workflow on every push.
