# Reality Check: ΛCDM, the standard model of cosmology

**Met 0 of 56 · true but not yet in Lean 4 · inputs needed 3 · ruled out 0.** Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/LambdaCDM.lean).

General relativity applied to an even, expanding universe of ordinary matter, light, cold dark matter and a cosmological constant, with six numbers fitted to the sky. It builds on general relativity and the Standard Model, so most of what it leans on is unproven here; its own results on the universe as a whole are derived in the literature, not in Lean. Sources: Planck 2018 results VI; Peebles, Principles of Physical Cosmology (1993); Dodelson, Modern Cosmology (2003); Weinberg, Cosmology (2008).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 4 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here | 4 in the literature, not yet in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 2 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 2 partly shown |
| ![](fit-input.svg) | **Input** | 3 | a measured constant the theory takes as given, not claimed as a prediction | 3 a measured input |
| ![](fit-adapted.svg) | **Adapted** | 3 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 1 adapted, 2 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 18 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 18 unproven |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 0 | the theory gets it wrong: it predicts something outside what was measured |  |
| ![](fit-notYet.svg) | **Not yet** | 26 | nothing yet | 26 not yet |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-unproven.svg) Unproven | Takes the Standard Model's particle physics as given. |
| M2 | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-unproven.svg) Unproven | Takes the Standard Model's particle physics as given. *Provisional target: The tolerance 1/20 is looser than every limit read from Norman et al. 1988, whose table has not been re-opened.* |
| M4 | Every particle that exists alone carries a whole number of electron charges. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M7 | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-unproven.svg) Unproven | Takes the Standard Model's particle physics as given. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M9 | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M10 | Quarks are never seen alone: everything that exists alone is colourless, and quarks carry thirds of the electron's charge. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M11 | The proton has a size: its charge radius is 0.841 fm. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M12 | The universe holds far more matter than antimatter. | ![](fit-input.svg) Input (a measured input) | The baryon-to-photon ratio is one of its six fitted numbers: about 612 per 10¹² photons. Originally from Planck Collaboration, 2018 results VI: cosmological parameters (2020). Predicts 612 baryons per 10¹² photons (measured range 580 to 628). |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is the wave of the same field: its speed is fixed by the electric and magnetic force constants. | ![](fit-unproven.svg) Unproven | Takes the Standard Model's particle physics as given. *Provisional target: The 3 × 10⁻¹⁵ and the 10⁻⁴ come from sources not re-opened (Williams, Faller and Hill 1971; Rosa and Dorsey 1907).* |
| F2 | The charged weak force tells left from right: it acts on left-handed particles and right-handed antiparticles only. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F3 | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F4 | Forces are carried by whole-spin particles. Seen: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F5 | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-unproven.svg) Unproven | Takes general relativity as given. Originally from Einstein (1915). |
| G2 | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-unproven.svg) Unproven | Takes general relativity as given. Originally from Einstein (1915). *Provisional target: The 1 part in 100 across the band is deliberately loose; the band tolerances (Adelberger et al. 2003) have not been re-opened.* |
| G3 | Light passing the Sun bends, by twice what Newton's gravity would give a particle. | ![](fit-unproven.svg) Unproven | Takes general relativity as given. Originally from Einstein (1915). |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-unproven.svg) Unproven | Takes general relativity as given. Originally from Einstein (1915). *Provisional target: The window 42.90 to 43.06 is an inherited round figure with no traced source for its width.* |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-unproven.svg) Unproven | Takes general relativity as given. Originally from Einstein (1915). |
| G6 | Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of a spin-2 wave. | ![](fit-unproven.svg) Unproven | Takes general relativity as given. Originally from Einstein (1915). |
| G7 | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy casts a shadow of the predicted size. | ![](fit-unproven.svg) Unproven | Takes general relativity as given. Originally from Einstein (1915). *Provisional target: No window is set: Sgr A*'s mass and distance (GRAVITY) have not been re-opened. Until they are, this target has no Lean goal and can't be met by anyone.* |
| G8 | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-unproven.svg) Unproven | Takes general relativity as given. Originally from Einstein (1915). |
| G9 | The outer parts of galaxies turn faster than the pull of their visible matter gives under Newton's law. Whether unseen matter or a different law is the cause is open. | ![](fit-adapted.svg) Adapted | Each galaxy sits in a cold dark matter halo; simulations give the halo's shape, and its mass is fitted to the curve. Originally from Navarro, Frenk and White (1996); Begeman (1989). |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-unproven.svg) Unproven | Takes general relativity as given. Originally from Einstein (1915). *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet: its source has not been re-opened, and a number that is not confirmed may not decide a score.* |
| L2 | No experiment can tell a moving laboratory from one at rest. | ![](fit-unproven.svg) Unproven | Takes general relativity as given. Originally from Einstein (1915). |
| L3 | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-adapted.svg) Adapted (forced fit) | Three space directions and one time are assumed. |
| L4 | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-unproven.svg) Unproven | Takes general relativity as given. Originally from Einstein (1915). |
| L5 | Moving clocks run slow. | ![](fit-unproven.svg) Unproven | Takes general relativity as given. Originally from Einstein (1915). |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q2 | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q3 | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q5 | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q6 | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q7 | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-unproven.svg) Unproven | Takes the Standard Model's particle physics as given. *Provisional target: The 1 part in 10⁴ is looser than the data; a tight window on the 1S–3S to 1S–2S ratio waits on a confirmed 1S–3S figure.* |
| Q8 | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T2 | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Entropy rises from the assumed smooth start as structure forms. Originally from Penrose (1979). |
| T3 | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| T4 | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Energy is conserved locally; no total energy is defined for the expanding universe. Originally from Peebles, Principles of Physical Cosmology (1993). |
| C2 | Momentum is conserved. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| C3 | Angular momentum is conserved. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| C4 | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-unproven.svg) Unproven | Takes the Standard Model's particle physics as given. |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Friedmann's equations with its contents give the expansion; the rate today is fitted, and the two ways of measuring it disagree. Originally from Friedmann (1922); Planck Collaboration, 2018 results VI: cosmological parameters (2020); Riess et al. (2022). |
| K2 | Over the last few billion years the expansion has been speeding up. | ![](fit-input.svg) Input (a measured input) | The cosmological constant is fitted to make it so. Originally from Riess et al. (1998); Perlmutter et al. (1999). |
| K3 | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A hot early universe leaves blackbody light, even to a part in 10⁵; its temperature today is measured, not predicted. Originally from Alpher and Herman (1948); Fixsen (2009). *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Given the baryon density, standard nucleosynthesis gives 24.7% helium by mass. Originally from Cyburt, Fields, Olive and Yeh (2016). Predicts 2470 parts in 10⁴ by mass (measured range 2390 to 2510). |
| K5 | Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | In the matter era ripples grow in step with the scale factor (linear theory, then simulations); the starting ripples' size and tilt are fitted. Originally from Peebles (1980); Dodelson, Modern Cosmology (2003). *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Space is flat on the largest scales, to within 1%. | ![](fit-adapted.svg) Adapted (forced fit) | Flat space is assumed in the six-parameter model; inflation, outside it, is the usual reason given. Originally from Guth (1981); Planck Collaboration, 2018 results VI: cosmological parameters (2020). |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | The fine-structure constant at low energy: 1/α. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N2 | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N3 | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N5 | The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation. | ![](fit-input.svg) Input (a measured input) | The cosmological constant is fitted: about 2.9 × 10⁻¹²² in Planck units. Originally from Planck Collaboration, 2018 results VI: cosmological parameters (2020). Predicts 290 units of 10⁻¹²⁴ (measured range 200 to 400). |

## Merged targets (not counted)

| Id | What was observed | What happened |
|---|---|---|
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Merged into M7: its main clause was true by definition. "A state's rest mass is its kind's mass" is now part of M7, and the measured masses are N2 and N3. |
| L6 | Two boosts in different directions leave a rotation behind (Thomas precession). | Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3. |
| Q4 | Quantum amplitudes need complex numbers; real ones are not enough. | Merged into Q5: the reading "amplitudes need complex numbers" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here. |
| T1 | Time has a direction: we remember the past and not the future. | Merged into T2: no measurement and no neutral definition of a record (it passed with "record := earlier"), and its explanation is T2's. |
