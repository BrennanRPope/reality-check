# Reality Check: General relativity (1915)

**Met 1 of 56 · true but not yet in Lean 10 · inputs needed 5 · ruled out 1.** Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/GeneralRelativity.lean).

Einstein's theory of gravity on its own: curved spacetime, with matter put in by hand and no quanta. Its classic predictions are derived in the literature but need differential geometry, which core Lean lacks, so nothing is proved in Lean here. Sources: Einstein (1915, 1916); Misner, Thorne and Wheeler, Gravitation (1973); Wald, General Relativity (1984); Will, Living Reviews in Relativity (2014).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 1 | fully proved in Lean from the theory's own starting points; the only label that counts | 1 proved in Lean |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 10 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here | 10 in the literature, not yet in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 8 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 8 partly shown |
| ![](fit-input.svg) | **Input** | 1 | a measured constant the theory takes as given, not claimed as a prediction | 1 a measured input |
| ![](fit-adapted.svg) | **Adapted** | 4 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 4 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 4 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 4 unproven |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 1 | the theory gets it wrong: it predicts something outside what was measured | 1 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 27 | nothing yet | 27 not yet |

## Declared inputs

Measured constants this theory takes as given. A derived number may use them; it may not use the target's own measurement.

| Name | Value | Source | Used by |
|---|---|---|---|
| `GM_sun` | 132712440018 10⁹ m³/s² | Solar mass parameter from planetary ephemerides (IAU 2015 nominal value) | G3 |
| `c` | 299792458 m/s | Exact by definition of the metre (SI, 1983) | G3 |
| `R_sun` | 695700000 m | Solar radius from helioseismology (IAU 2015 nominal value; Haberreiter et al. 2008) | G3 |
| `pi` | 314159265358979/100000000000000 | mathematics | G3 |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M2 | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. *Provisional target: The tolerance 1/20 is looser than every limit read from Norman et al. 1988, whose table has not been re-opened.* |
| M4 | Every particle that exists alone carries a whole number of electron charges. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M7 | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M9 | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M10 | Quarks are never seen alone: everything that exists alone is colourless, and quarks carry thirds of the electron's charge. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M11 | The proton has a size: its charge radius is 0.841 fm. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M12 | The universe holds far more matter than antimatter. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is the wave of the same field: its speed is fixed by the electric and magnetic force constants. | ![](fit-unproven.svg) Unproven | Maxwell's field is added as matter (the Einstein–Maxwell equations); the force itself is not explained. Originally from Reissner (1916); Wald, General Relativity (1984). *Provisional target: The 3 × 10⁻¹⁵ and the 10⁻⁴ come from sources not re-opened (Williams, Faller and Hill 1971; Rosa and Dorsey 1907).* |
| F2 | The charged weak force tells left from right: it acts on left-handed particles and right-handed antiparticles only. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| F3 | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| F4 | Forces are carried by whole-spin particles. Seen: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| F5 | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The equivalence principle is the starting postulate, and free bodies follow geodesics whatever they are made of. Originally from Einstein (1907, 1915); Will, Living Reviews in Relativity (2014). |
| G2 | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Newton's 1/r² pull is the weak-field, slow-motion limit; G is a measured input. Originally from Einstein (1915); Misner, Thorne and Wheeler, Gravitation (1973), ch. 18. *Provisional target: The 1 part in 100 across the band is deliberately loose; the band tolerances (Adelberger et al. 2003) have not been re-opened.* |
| G3 | Light passing the Sun bends, by twice what Newton's gravity would give a particle. | ![](fit-derived.svg) **Derived** (met) | 1.7512 arcseconds at the limb, twice Newton's value: 4GM/(c²R) worked out in Lean from the Sun's GM and radius, c and π, and proved to lie in the measured window. The formula is the theory's weak-field result, written in, not yet derived in Lean from the field equations. Originally from Einstein (1915); Dyson, Eddington and Davidson (1920). Lean: `Theories.GR.g3_value`. Predicts 1751170 microarcseconds (measured range 1750750 to 1751450). Formula: `(4·GM_sun·1000000000·648000·1000000 / c^2·R_sun·pi)` (4GM/(c²R), in microarcseconds). |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | 42.98 arcseconds a century. Originally from Einstein (1915). Predicts 4298 hundredths of an arcsecond per century (measured range 4290 to 4306). *Provisional target: The window 42.90 to 43.06 is an inherited round figure with no traced source for its width.* |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Gravitational redshift, from the equivalence principle. Originally from Einstein (1911); Pound and Rebka (1960). |
| G6 | Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of a spin-2 wave. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Linearized waves travel at c with two polarizations, and the quadrupole formula gives the binary pulsar's decay. Originally from Einstein (1916, 1918); Peters and Mathews (1963); Weisberg and Huang (2016). |
| G7 | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy casts a shadow of the predicted size. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | The Schwarzschild and Kerr solutions; Hawking's area theorem; numerical relativity matches merger signals. The target can't be met yet: no window is set until the mass and distance of the black hole at our galaxy's centre are confirmed. Originally from Schwarzschild (1916); Kerr (1963); Hawking (1971). *Provisional target: No window is set: Sgr A*'s mass and distance (GRAVITY) have not been re-opened. Until they are, this target has no Lean goal and can't be met by anyone.* |
| G8 | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | 39.2 milliarcseconds a year for Gravity Probe B's orbit. Originally from Lense and Thirring (1918); Schiff (1960); Everitt et al. (2011). Predicts 392 tenths of a milliarcsecond per year (measured range 228 to 516). |
| G9 | The outer parts of galaxies turn faster than the pull of their visible matter gives under Newton's law. Whether unseen matter or a different law is the cause is open. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | With only the visible mass, it predicts speeds that fall off far out; matching the curve needs unseen matter put in. Originally from Begeman (1989). |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Locally, yes. In a small enough region spacetime is flat and special relativity holds, which is where the special relativity sheet's Lean proofs apply; this sheet builds no curved-spacetime pieces in Lean (that needs differential geometry, not in core Lean), so it claims none of them. Originally from Einstein (1905, 1915). *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet: its source has not been re-opened, and a number that is not confirmed may not decide a score.* |
| L2 | No experiment can tell a moving laboratory from one at rest. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Local Lorentz invariance is built in; in a small enough region spacetime is flat and special relativity holds, which is where the special relativity sheet's Lean proofs apply; this sheet builds no curved-spacetime pieces in Lean (that needs differential geometry, not in core Lean), so it claims none of them. Originally from Misner, Thorne and Wheeler, Gravitation (1973). |
| L3 | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-adapted.svg) Adapted (forced fit) | A four-dimensional spacetime of signature (3, 1) is assumed. |
| L4 | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Signals stay inside light cones, but some exact solutions have closed timelike curves, and only an added condition (chronology protection) rules them out. Originally from Gödel (1949); Hawking (1992). |
| L5 | Moving clocks run slow. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Holds in every local frame, as in special relativity; not proved on this sheet. Originally from Misner, Thorne and Wheeler, Gravitation (1973). |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q2 | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q3 | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q5 | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q6 | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q7 | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. *Provisional target: The 1 part in 10⁴ is looser than the data; a tight window on the 1S–3S to 1S–2S ratio waits on a confirmed 1S–3S figure.* |
| Q8 | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T2 | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | A black hole's horizon area never shrinks, which behaves like an entropy; ordinary entropy is outside the theory. Originally from Hawking (1971); Bekenstein (1973). |
| T3 | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| T4 | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Initial data fix the evolution both ways where the solution stays regular, but singularities cut it off. Originally from Choquet-Bruhat (1952); Penrose (1965). |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Energy is conserved locally (the stress tensor has no divergence), and in total for an isolated system; in an expanding universe no total energy is defined. Originally from Arnowitt, Deser and Misner (1962); Noether (1918). |
| C2 | Momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Conserved locally, and in total for an isolated system. Originally from Arnowitt, Deser and Misner (1962). |
| C3 | Angular momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Conserved locally, and in total for an isolated system. Originally from Arnowitt, Deser and Misner (1962). |
| C4 | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-unproven.svg) Unproven | Comes from Maxwell's equations, added as matter. |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Friedmann's and Lemaître's expanding solutions; the rate is measured, not predicted. Originally from Friedmann (1922); Lemaître (1927). |
| K2 | Over the last few billion years the expansion has been speeding up. | ![](fit-adapted.svg) Adapted (forced fit) | Possible with a cosmological constant chosen to match. Originally from Einstein (1917); Riess et al. (1998). |
| K3 | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-unproven.svg) Unproven | The expansion is its own; the hot gas and its blackbody light need thermal and atomic physics from outside. Originally from Alpher and Herman (1948). *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-unproven.svg) Unproven | Sets the expansion rate; the nuclear reactions come from outside. Originally from Alpher, Bethe and Gamow (1948). |
| K5 | Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Small ripples in pressureless matter grow in step with the scale factor; the starting ripples and the dark matter are put in. Originally from Lifshitz (1946). *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Space is flat on the largest scales, to within 1%. | ![](fit-adapted.svg) Adapted (forced fit) | Flatness is a choice of starting conditions. |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | The fine-structure constant at low energy: 1/α. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| N2 | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| N3 | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-input.svg) Input (a measured input) | G is a measured input. |
| N5 | The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation. | ![](fit-adapted.svg) Adapted (forced fit) | The cosmological constant is a free number in the field equations. Originally from Einstein (1917). |

## Merged targets (not counted)

| Id | What was observed | What happened |
|---|---|---|
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Merged into M7: its main clause was true by definition. "A state's rest mass is its kind's mass" is now part of M7, and the measured masses are N2 and N3. |
| L6 | Two boosts in different directions leave a rotation behind (Thomas precession). | Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3. |
| Q4 | Quantum amplitudes need complex numbers; real ones are not enough. | Merged into Q5: the reading "amplitudes need complex numbers" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here. |
| T1 | Time has a direction: we remember the past and not the future. | Merged into T2: no measurement and no neutral definition of a record (it passed with "record := earlier"), and its explanation is T2's. |
