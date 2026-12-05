# Reality Check: Loop quantum gravity

**Met 0 of 56 · true but not yet in Lean 7 · inputs needed 0 · ruled out 0.** Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/LoopQuantumGravity.lean).

Loop quantum gravity: general relativity quantized without a background, giving discrete areas and volumes, with matter taken from the Standard Model. Recovering smooth general relativity at large scales is not fully shown. Sources: Rovelli and Vidotto, Covariant Loop Quantum Gravity (2014); Ashtekar and Lewandowski (2004).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 7 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here | 7 in the literature, not yet in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 18 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 18 partly shown |
| ![](fit-input.svg) | **Input** | 0 | a measured constant the theory takes as given, not claimed as a prediction |  |
| ![](fit-adapted.svg) | **Adapted** | 4 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 4 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 23 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 23 unproven |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 0 | the theory gets it wrong: it predicts something outside what was measured |  |
| ![](fit-notYet.svg) | **Not yet** | 4 | nothing yet | 4 not yet |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M2 | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. *Provisional target: The tolerance 1/20 is looser than every limit read from Norman et al. 1988, whose table has not been re-opened.* |
| M4 | Every particle that exists alone carries a whole number of electron charges. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M7 | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M9 | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M10 | Quarks are never seen alone: everything that exists alone is colourless, and quarks carry thirds of the electron's charge. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M11 | The proton has a size: its charge radius is 0.841 fm. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M12 | The universe holds far more matter than antimatter. | ![](fit-notYet.svg) Not yet | Nothing specific. |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is the wave of the same field: its speed is fixed by the electric and magnetic force constants. | ![](fit-unproven.svg) Unproven | Forces other than gravity are taken from the Standard Model. *Provisional target: The 3 × 10⁻¹⁵ and the 10⁻⁴ come from sources not re-opened (Williams, Faller and Hill 1971; Rosa and Dorsey 1907).* |
| F2 | The charged weak force tells left from right: it acts on left-handed particles and right-handed antiparticles only. | ![](fit-unproven.svg) Unproven | Forces other than gravity are taken from the Standard Model. |
| F3 | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-unproven.svg) Unproven | Forces other than gravity are taken from the Standard Model. |
| F4 | Forces are carried by whole-spin particles. Seen: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-unproven.svg) Unproven | Forces other than gravity are taken from the Standard Model. |
| F5 | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-unproven.svg) Unproven | Forces other than gravity are taken from the Standard Model. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Built from general relativity; recovering it at large scales is not fully shown. |
| G2 | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. *Provisional target: The 1 part in 100 across the band is deliberately loose; the band tolerances (Adelberger et al. 2003) have not been re-opened.* |
| G3 | Light passing the Sun bends, by twice what Newton's gravity would give a particle. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. *Provisional target: The window 42.90 to 43.06 is an inherited round figure with no traced source for its width.* |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G6 | Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of a spin-2 wave. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Gravitons on a flat background in spin-foam calculations; not fully shown. |
| G7 | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy casts a shadow of the predicted size. | ![](fit-adapted.svg) Adapted (forced fit) | Black-hole entropy matches Bekenstein–Hawking once the Barbero–Immirzi parameter is chosen to match. *Provisional target: No window is set: Sgr A*'s mass and distance (GRAVITY) have not been re-opened. Until they are, this target has no Lean goal and can't be met by anyone.* |
| G8 | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G9 | The outer parts of galaxies turn faster than the pull of their visible matter gives under Newton's law. Whether unseen matter or a different law is the cause is open. | ![](fit-notYet.svg) Not yet | Nothing specific. |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Whether discrete space keeps exact Lorentz invariance is debated. *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet: its source has not been re-opened, and a number that is not confirmed may not decide a score.* |
| L2 | No experiment can tell a moving laboratory from one at rest. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Whether discrete space keeps exact Lorentz invariance is debated. |
| L3 | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-adapted.svg) Adapted (forced fit) | Starts from three space dimensions and one time. |
| L4 | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Causal structure in spin foams is studied, not settled. |
| L5 | Moving clocks run slow. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit. |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory: inherits quantum mechanics' rules. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| Q2 | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| Q3 | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory: the Born rule is a starting postulate. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| Q5 | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| Q6 | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Inherits the measurement problem. |
| Q7 | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory; areas and volumes come in discrete steps too. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). *Provisional target: The 1 part in 10⁴ is looser than the data; a tight window on the 1S–3S to 1S–2S ratio waits on a confirmed 1S–3S figure.* |
| Q8 | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-unproven.svg) Unproven | From QED, taken from the Standard Model. |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T2 | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | From statistical mechanics with a low-entropy start. |
| T3 | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-unproven.svg) Unproven | From statistical mechanics, not from the theory. |
| T4 | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Unitarity is expected; black-hole evaporation in the theory is not settled. |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | With no background time, energy is tied to a constraint; global energy is subtle (the problem of time). |
| C2 | Momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Recovered only in the large-scale limit. |
| C3 | Angular momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Recovered only in the large-scale limit. |
| C4 | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-unproven.svg) Unproven | From the Standard Model's gauge symmetry. |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Loop quantum cosmology expands, after a bounce in place of the Big Bang. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| K2 | Over the last few billion years the expansion has been speeding up. | ![](fit-adapted.svg) Adapted (forced fit) | Needs a cosmological constant chosen to match. |
| K3 | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-unproven.svg) Unproven | Needs the hot Big Bang with Standard Model matter. *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-unproven.svg) Unproven | Needs Standard Model nuclear physics. |
| K5 | Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Loop quantum cosmology computes early ripples; not settled against data. *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Space is flat on the largest scales, to within 1%. | ![](fit-notYet.svg) Not yet | Nothing specific. |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | The fine-structure constant at low energy: 1/α. | ![](fit-unproven.svg) Unproven | Taken from the Standard Model, which fits it. |
| N2 | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-unproven.svg) Unproven | Taken from the Standard Model, which fits it. |
| N3 | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-unproven.svg) Unproven | Taken from the Standard Model, which fits it. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Not explained. |
| N5 | The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation. | ![](fit-adapted.svg) Adapted (forced fit) | A parameter chosen to match. |

## Merged targets (not counted)

| Id | What was observed | What happened |
|---|---|---|
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Merged into M7: its main clause was true by definition. "A state's rest mass is its kind's mass" is now part of M7, and the measured masses are N2 and N3. |
| L6 | Two boosts in different directions leave a rotation behind (Thomas precession). | Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3. |
| Q4 | Quantum amplitudes need complex numbers; real ones are not enough. | Merged into Q5: the reading "amplitudes need complex numbers" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here. |
| T1 | Time has a direction: we remember the past and not the future. | Merged into T2: no measurement and no neutral definition of a record (it passed with "record := earlier"), and its explanation is T2's. |
