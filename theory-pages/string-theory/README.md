# Reality Check: String theory

**Met 0 of 56 · true but not yet in Lean 30 · inputs needed 0 · ruled out 0.** Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/StringTheory.lean).

Superstring theory and its low-energy limits. It gives general relativity and gauge forces at low energy and is a quantum theory throughout; which particles and numbers come out depends on how six extra dimensions are folded, and no folding is known that gives exactly the Standard Model. Sources: Polchinski, String Theory (1998); Ibáñez and Uranga, String Theory and Particle Physics (2012).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 30 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here | 30 in the literature, not yet in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 9 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 9 partly shown |
| ![](fit-input.svg) | **Input** | 0 | a measured constant the theory takes as given, not claimed as a prediction |  |
| ![](fit-adapted.svg) | **Adapted** | 4 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 4 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 2 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 2 unproven |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 0 | the theory gets it wrong: it predicts something outside what was measured |  |
| ![](fit-notYet.svg) | **Not yet** | 11 | nothing yet | 11 not yet |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Proton stability depends on the folding chosen. |
| M2 | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Decay follows once a particle content is fixed; none matches the Standard Model exactly. *Provisional target: The tolerance 1/20 is looser than every limit read from Norman et al. 1988, whose table has not been re-opened.* |
| M4 | Every particle that exists alone carries a whole number of electron charges. | ![](fit-adapted.svg) Adapted (forced fit) | Whole and fractional charges arise in some foldings, chosen to match. |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Spinors are in the superstring's spectrum. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Inherits spin-statistics from its quantum field theory limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| M7 | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | String states of one kind are identical. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Inherits antiparticles and annihilation from its quantum field theory limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| M9 | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-adapted.svg) Adapted (forced fit) | Generations count half the folding's Euler number; a folding giving three is chosen. |
| M10 | Quarks are never seen alone: everything that exists alone is colourless, and quarks carry thirds of the electron's charge. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Gauge theories confine in some setups (gauge–gravity duality); not shown for the Standard Model's QCD. |
| M11 | The proton has a size: its charge radius is 0.841 fm. | ![](fit-notYet.svg) Not yet | Nothing specific. |
| M12 | The universe holds far more matter than antimatter. | ![](fit-notYet.svg) Not yet | Nothing specific. |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is the wave of the same field: its speed is fixed by the electric and magnetic force constants. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Gauge fields such as electromagnetism are in the spectrum. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). *Provisional target: The 3 × 10⁻¹⁵ and the 10⁻⁴ come from sources not re-opened (Williams, Faller and Hill 1971; Rosa and Dorsey 1907).* |
| F2 | The charged weak force tells left from right: it acts on left-handed particles and right-handed antiparticles only. | ![](fit-adapted.svg) Adapted (forced fit) | Chiral matter arises in some foldings, chosen to match. |
| F3 | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Strong-force-like gauge theories arise; not the Standard Model's exactly. |
| F4 | Forces are carried by whole-spin particles. Seen: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Gauge bosons are spin-1 string states. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| F5 | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Higgs-like fields arise in some foldings. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The graviton is a string state; general relativity is the low-energy limit (beta functions). Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| G2 | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | General relativity's limit gives Newton's pull. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). *Provisional target: The 1 part in 100 across the band is deliberately loose; the band tolerances (Adelberger et al. 2003) have not been re-opened.* |
| G3 | Light passing the Sun bends, by twice what Newton's gravity would give a particle. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). Predicts 1751200 microarcseconds (measured range 1750750 to 1751450). |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). Predicts 4298 hundredths of an arcsecond per century (measured range 4290 to 4306). *Provisional target: The window 42.90 to 43.06 is an inherited round figure with no traced source for its width.* |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| G6 | Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of a spin-2 wave. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| G7 | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy casts a shadow of the predicted size. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Through general relativity's limit; black-hole entropy counted for some black holes (Strominger and Vafa). The target can't be met yet: no window is set until the mass and distance of the black hole at our galaxy's centre are confirmed. *Provisional target: No window is set: Sgr A*'s mass and distance (GRAVITY) have not been re-opened. Until they are, this target has no Lean goal and can't be met by anyone.* |
| G8 | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| G9 | The outer parts of galaxies turn faster than the pull of their visible matter gives under Newton's law. Whether unseen matter or a different law is the cause is open. | ![](fit-notYet.svg) Not yet | Offers dark matter candidates; nothing derived. |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Lorentz invariant by construction. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet: its source has not been re-opened, and a number that is not confirmed may not decide a score.* |
| L2 | No experiment can tell a moving laboratory from one at rest. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Lorentz invariant by construction. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| L3 | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-adapted.svg) Adapted (forced fit) | Needs ten dimensions; six are folded away, by choice, to leave three and one. |
| L4 | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Causal in the limits studied. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| L5 | Moving clocks run slow. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Lorentz invariant by construction. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory: inherits quantum mechanics' rules. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| Q2 | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| Q3 | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory: the Born rule is a starting postulate. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| Q5 | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| Q6 | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Inherits the measurement problem. |
| Q7 | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). *Provisional target: The 1 part in 10⁴ is looser than the data; a tight window on the 1S–3S to 1S–2S ratio waits on a confirmed 1S–3S figure.* |
| Q8 | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-notYet.svg) Not yet | No Standard Model is recovered to compute it from. |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T2 | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | From statistical mechanics with a low-entropy start. |
| T3 | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Landauer's bound from statistical mechanics. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| T4 | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Gauge–gravity duality keeps evolution unitary, including black holes. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From symmetry (Noether), as in its limits. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| C2 | Momentum is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From symmetry (Noether). Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| C3 | Angular momentum is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From symmetry (Noether). Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| C4 | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From gauge symmetry. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's expanding solutions. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| K2 | Over the last few billion years the expansion has been speeding up. | ![](fit-notYet.svg) Not yet | Whether string theory has stable accelerating (de Sitter) solutions is disputed. |
| K3 | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-unproven.svg) Unproven | Needs the hot Big Bang with Standard Model matter. *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-unproven.svg) Unproven | Needs Standard Model nuclear physics. |
| K5 | Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Inflation models exist in string theory; none settled. *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Space is flat on the largest scales, to within 1%. | ![](fit-notYet.svg) Not yet | Nothing specific. |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | The fine-structure constant at low energy: 1/α. | ![](fit-notYet.svg) Not yet | Depends on the folding; no unique value. |
| N2 | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Depends on the folding; no unique value. |
| N3 | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-notYet.svg) Not yet | Depends on the folding; no unique value. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Not explained. |
| N5 | The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation. | ![](fit-notYet.svg) Not yet | The landscape of foldings allows many values; no prediction. |

## Merged targets (not counted)

| Id | What was observed | What happened |
|---|---|---|
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Merged into M7: its main clause was true by definition. "A state's rest mass is its kind's mass" is now part of M7, and the measured masses are N2 and N3. |
| L6 | Two boosts in different directions leave a rotation behind (Thomas precession). | Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3. |
| Q4 | Quantum amplitudes need complex numbers; real ones are not enough. | Merged into Q5: the reading "amplitudes need complex numbers" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here. |
| T1 | Time has a direction: we remember the past and not the future. | Merged into T2: no measurement and no neutral definition of a record (it passed with "record := earlier"), and its explanation is T2's. |
