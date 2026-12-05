# Theories run against Reality Check

How far each theory gets on the targets in [TARGETS.md](../TARGETS.md), under one rule for all: a target counts as met only when the theory proves it in Lean from its own starting points (Derived). Every answer also carries a coloured label for how much of it is the theory's own: Partly derived (some steps its own, in Lean or worked out by hand or script), Adapted (an outside idea reworked to fit, or a piece chosen to match), Unproven (leaned on without proof: another theory's result or data processed through it, or an unproved guess), Not yet, or Ruled out (it predicts something else).

These answer sheets are a first pass with sources named in each, written Dec 3 to 5, 2026. Corrections from people who know these theories are welcome. Only a target proved in Lean counts, so most meet none yet; quantum mechanics, special relativity and Newton meet a few with small models built on their own sheets, and the theories whose results need differential geometry or quantum field theory (general relativity, the Standard Model, ΛCDM, string theory, loop quantum gravity) meet none, because core Lean without Mathlib can't state those derivations yet. The bars show how much each gets right beyond that.

![Progress by label for each theory](compare.svg)

## Theories from the past

| Theory | Met (derived) | Derived | Partly derived | Adapted | Unproven | Ruled out | Not yet |
|---|---|---|---|---|---|---|---|
| [Newton's mechanics and gravity (1687)](newton/) | **2 of 60** | 2 | 8 | 1 | 0 | 15 | 34 |
| [Maxwell's electromagnetism (1865)](maxwell/) | **0 of 60** | 0 | 10 | 2 | 0 | 1 | 47 |
| [Special relativity with Maxwell's electromagnetism (1905)](special-relativity/) | **4 of 60** | 4 | 8 | 2 | 0 | 1 | 45 |
| [Bohr's atom (1913)](bohr-atom/) | **0 of 60** | 0 | 1 | 1 | 6 | 1 | 51 |

## Leading theories today

| Theory | Met (derived) | Derived | Partly derived | Adapted | Unproven | Ruled out | Not yet |
|---|---|---|---|---|---|---|---|
| [General relativity (1915)](general-relativity/) | **0 of 60** | 0 | 20 | 5 | 4 | 1 | 30 |
| [Quantum mechanics (1925–1932)](quantum-mechanics/) | **6 of 60** | 6 | 11 | 6 | 3 | 6 | 28 |
| [The Standard Model (quantum field theory)](standard-model/) | **0 of 60** | 0 | 35 | 7 | 1 | 1 | 16 |
| [ΛCDM, the standard model of cosmology](lambda-cdm/) | **0 of 60** | 0 | 6 | 7 | 20 | 0 | 27 |
| [Standard Model + general relativity](standard-model-gr/) | **0 of 60** | 0 | 46 | 11 | 1 | 2 | 0 |
| [String theory](string-theory/) | **0 of 60** | 0 | 43 | 4 | 2 | 0 | 11 |
| [Loop quantum gravity](loop-quantum-gravity/) | **0 of 60** | 0 | 28 | 4 | 24 | 0 | 4 |

## Theories that run it themselves

- [Root Composition](https://github.com/BrennanRPope/root-composition/blob/reality-check-results/REALITY-CHECK.md): its answers live in its own repo, and it runs this repo's reusable workflow on every push.
