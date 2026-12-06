# Reality Check: General relativity (1915)

**Met 2 of 24 in its own domains · true but not yet in Lean 11 · inputs needed 5 · ruled out 1.**

- **Its domains:** Gravity; spacetime and motion (2 of 7 domains). 24 of the 69 targets are in them; the other 45 are shown as "outside its domain" and count neither for nor against it.
- **Whole list: met 2 of 69 · true but not yet in Lean 12 · inputs needed 5 · ruled out 1.** This is the same sheet against every target, whatever it declares, so nothing is hidden.
- **Overlap tier: not asked (it does not claim to unify everything).**

Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. A theory is graded on the domains it claims to cover ([how domains work](https://github.com/BrennanRPope/reality-check/blob/main/docs/DOMAINS.md)). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/GeneralRelativity.lean).

Einstein's theory of gravity on its own: curved spacetime, with matter put in by hand and no quanta. Its classic predictions are derived in the literature but need differential geometry, which core Lean lacks; two numbers (light bending and the radar delay past the Sun) are worked out in Lean from declared inputs by its weak-field formulas. Sources: Einstein (1915, 1916); Misner, Thorne and Wheeler, Gravitation (1973); Wald, General Relativity (1984); Will, Living Reviews in Relativity (2014).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label, in its own domains.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 2 | fully proved in Lean from the theory's own starting points; the only label that counts | 2 proved in Lean |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 11 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here | 11 in the literature, not yet in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 6 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 6 partly shown |
| ![](fit-input.svg) | **Input** | 1 | a measured constant the theory takes as given, not claimed as a prediction | 1 a measured input |
| ![](fit-adapted.svg) | **Adapted** | 1 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 1 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 0 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess |  |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 1 | the theory gets it wrong: it predicts something outside what was measured | 1 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 2 | nothing yet | 2 not yet |
| ![](fit-outside.svg) | Outside its domain | 45 | not in a domain the theory claims to cover: not counted for or against it | |

## Domains

A theory is graded on the targets in the domains it declares. The count beside each domain is how many targets it holds (a target can sit in more than one), so a small declared domain shows as a small test.

| Domain | Targets in it | Declared by this theory | Met | Not yet in Lean | Ruled out |
|---|---|---|---|---|---|
| Gravity | 14 | **yes** | 2 | 7 | 1 |
| Light and electromagnetism | 5 | no | outside | outside | outside |
| Quantum and atomic | 20 | no | outside | outside | outside |
| Particles and nuclei | 25 | no | outside | outside | outside |
| Heat and information | 5 | no | outside | outside | outside |
| Cosmology | 10 | no | outside | outside | outside |
| Spacetime and motion | 10 | **yes** | 0 | 4 | 0 |

## Declared inputs

Measured constants this theory takes as given. A derived number may use them; it may not use the target's own measurement.

| Name | Value | Source | Used by |
|---|---|---|---|
| `GM_sun` | 132712440018 10⁹ m³/s² | Solar mass parameter from planetary ephemerides (IAU 2015 nominal value) | G3, G11 |
| `c` | 299792458 m/s | Exact by definition of the metre (SI, 1983) | G3, G11 |
| `R_sun` | 695700000 m | Solar radius from helioseismology (IAU 2015 nominal value; Haberreiter et al. 2008) | G3 |
| `pi` | 314159265358979/100000000000000 | mathematics | G3 |

## Matter and particles

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| M1 | Particles and nuclei | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| M2 | Particles and nuclei, Quantum and atomic | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. *Provisional target: The tolerance 1/20 is looser than every limit read from Norman et al. 1988, whose table has not been re-opened.* |
| M4 | Particles and nuclei | Every particle that exists alone carries a whole number of electron charges. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| M5 | Quantum and atomic, Particles and nuclei | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| M6 | Quantum and atomic, Particles and nuclei | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| M7 | Quantum and atomic, Particles and nuclei | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| M8 | Particles and nuclei | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| M9 | Particles and nuclei | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| M10 | Particles and nuclei | Quarks are never seen alone: everything that exists alone is colourless, and quarks carry thirds of the electron's charge. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| M11 | Particles and nuclei, Quantum and atomic | The proton has a size: its charge radius is 0.841 fm. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| M12 | Particles and nuclei, Cosmology | The universe holds far more matter than antimatter. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| M14 | Particles and nuclei | Neutrinos change kind in flight: only about a third of the neutrinos reaching us from the Sun are still the electron kind they were made as. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |

## Forces

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| F1 | Light and electromagnetism | Charges pull or push as 1/r², and light is the wave of the same field: its speed is fixed by the electric and magnetic force constants. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Unproven. Maxwell's field is added as matter (the Einstein–Maxwell equations); the force itself is not explained. Originally from Reissner (1916); Wald, General Relativity (1984). *Provisional target: The 3 × 10⁻¹⁵ and the 10⁻⁴ come from sources not re-opened (Williams, Faller and Hill 1971; Rosa and Dorsey 1907).* |
| F2 | Particles and nuclei | The charged weak force tells left from right: it acts on left-handed particles and right-handed antiparticles only. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| F3 | Particles and nuclei | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| F4 | Particles and nuclei | Forces are carried by whole-spin particles. Seen: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| F5 | Particles and nuclei | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| F6 | Particles and nuclei | The weak force tells matter from antimatter: the long-lived neutral kaon decays to two pions, which an exact mirror symmetry between matter and antimatter forbids. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |

## Gravity

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| G1 | Gravity | Everything falls the same way, whatever it is made of. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The equivalence principle is the starting postulate, and free bodies follow geodesics whatever they are made of. Originally from Einstein (1907, 1915); Will, Living Reviews in Relativity (2014). |
| G2 | Gravity | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Newton's 1/r² pull is the weak-field, slow-motion limit; G is a measured input. Originally from Einstein (1915); Misner, Thorne and Wheeler, Gravitation (1973), ch. 18. *Provisional target: The 1 part in 100 across the band is deliberately loose; the band tolerances (Adelberger et al. 2003) have not been re-opened.* |
| G3 | Gravity | Light passing the Sun bends, by twice what Newton's gravity would give a particle. | ![](fit-derived.svg) **Derived** (met) | 1.7512 arcseconds at the limb, twice Newton's value: 4GM/(c²R) worked out in Lean from the Sun's GM and radius, c and π, and proved to lie in the measured window. The formula is the theory's weak-field result, written in, not yet derived in Lean from the field equations. Originally from Einstein (1915); Dyson, Eddington and Davidson (1920). Lean: `Theories.GR.g3_value`. Predicts 1751170 microarcseconds (measured range 1750750 to 1751450). Formula: `(4·GM_sun·1000000000·648000·1000000 / c^2·R_sun·pi)` (4GM/(c²R), in microarcseconds). |
| G4 | Gravity | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | 42.98 arcseconds a century. Originally from Einstein (1915). Predicts 4298 hundredths of an arcsecond per century (measured range 4290 to 4306). *Provisional target: The window 42.90 to 43.06 is an inherited round figure with no traced source for its width.* |
| G5 | Gravity | Clocks run slower lower down in a gravitational field. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Gravitational redshift, from the equivalence principle. Originally from Einstein (1911); Pound and Rebka (1960). |
| G6 | Gravity | Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of a spin-2 wave. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Linearized waves travel at c with two polarizations. Originally from Einstein (1916, 1918). |
| G7 | Gravity | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy casts a shadow of the predicted size. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | The Schwarzschild and Kerr solutions; Hawking's area theorem; numerical relativity matches merger signals. The target can't be met yet: no window is set until the mass and distance of the black hole at our galaxy's centre are confirmed. Originally from Schwarzschild (1916); Kerr (1963); Hawking (1971). *Provisional target: No window is set: Sgr A*'s mass and distance (GRAVITY) have not been re-opened. Until they are, this target has no Lean goal and can't be met by anyone.* |
| G8 | Gravity | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | 39.2 milliarcseconds a year for Gravity Probe B's orbit. Originally from Lense and Thirring (1918); Schiff (1960); Everitt et al. (2011). Predicts 392 tenths of a milliarcsecond per year (measured range 228 to 516). |
| G9 | Gravity, Cosmology | The outer parts of galaxies turn faster than the pull of their visible matter gives under Newton's law. Whether unseen matter or a different law is the cause is open. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | With only the visible mass, it predicts speeds that fall off far out; matching the curve needs unseen matter put in. Originally from Begeman (1989). |
| G10 | Gravity | The orbit of the Hulse–Taylor pulsar shrinks, at the rate at which gravitational waves would carry its energy away. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The quadrupole formula gives a period change of −2.40263 × 10⁻¹² from the pulsar's measured period, eccentricity, periastron advance and γ. Not in Lean here: the formula has 5/3 powers, whose roots the rationals lack, and deriving it needs differential geometry. Originally from Einstein (1918); Peters and Mathews (1963); Weisberg and Huang (2016). Predicts -2403 units of 10⁻¹⁵ s/s (measured range -2406 to -2390). |
| G11 | Gravity | A radio signal passing the Sun is delayed, by twice what the slowing of clocks near the Sun alone would give. | ![](fit-derived.svg) **Derived** (met) | 9.851 microseconds: the delay coefficient 2GM/c³, worked out in Lean from the Sun's GM and c and proved to lie in the measured window. The 2 is the theory's weak-field result (γ = 1: curved space adds as much delay as slowed clocks), written in, not yet derived in Lean from the field equations. Originally from Shapiro (1964); Bertotti, Iess and Tortora (2003). Lean: `Theories.GR.g11_value`. Predicts 9850982 picoseconds (measured range 9850858 to 9851312). Formula: `(2·GM_sun·1000000000·1000000000000 / c^3)` (2GM/c³, in picoseconds). |
| G13 | Gravity, Quantum and atomic | Earth's gravity shifts the phase of a neutron's wave: two paths at different heights arrive out of step, by an amount that holds both g and Planck's constant. | ![](fit-notYet.svg) Not yet | No quanta in the theory, so it gives a neutron no wave and no phase. The g in the measured shift is its weak-field limit. |
| G14 | Gravity, Quantum and atomic | A neutron held above a mirror by Earth's gravity has discrete states: none get through a slit lower than the lowest state, though a classical ball would. | ![](fit-notYet.svg) Not yet | No quanta in the theory: a body on a geodesic can bounce to any height. |

## Light, the speed limit and moving frames

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| L1 | Spacetime and motion, Light and electromagnetism | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Locally, yes. In a small enough region spacetime is flat and special relativity holds, which is where the special relativity sheet's Lean proofs apply; this sheet builds no curved-spacetime pieces in Lean (that needs differential geometry, not in core Lean), so it claims none of them. Originally from Einstein (1905, 1915). *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet: its source has not been re-opened, and a number that is not confirmed may not decide a score.* |
| L2 | Spacetime and motion | No experiment can tell a moving laboratory from one at rest. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Local Lorentz invariance is built in; in a small enough region spacetime is flat and special relativity holds, which is where the special relativity sheet's Lean proofs apply; this sheet builds no curved-spacetime pieces in Lean (that needs differential geometry, not in core Lean), so it claims none of them. Originally from Misner, Thorne and Wheeler, Gravitation (1973). |
| L3 | Spacetime and motion | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-adapted.svg) Adapted (forced fit) | A four-dimensional spacetime of signature (3, 1) is assumed. |
| L4 | Spacetime and motion | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Signals stay inside light cones, but some exact solutions have closed timelike curves, and only an added condition (chronology protection) rules them out. Originally from Gödel (1949); Hawking (1992). |
| L5 | Spacetime and motion | Moving clocks run slow. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Holds in every local frame, as in special relativity; not proved on this sheet. Originally from Misner, Thorne and Wheeler, Gravitation (1973). |
| L7 | Spacetime and motion, Particles and nuclei | Mass lost against energy given off: when a silicon or sulfur nucleus gives off gamma rays after taking in a neutron, the mass it loses (weighed in a Penning trap) times c² matches the gamma rays' energy (measured by crystal diffraction). | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Holds in every local frame, as in special relativity; not proved on this sheet. Originally from Einstein (1905). |

## Quantum behaviour

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| Q1 | Quantum and atomic | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| Q2 | Quantum and atomic | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| Q3 | Quantum and atomic | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| Q5 | Quantum and atomic | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| Q6 | Quantum and atomic | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| Q7 | Quantum and atomic | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. *Provisional target: The 1 part in 10⁴ is looser than the data; a tight window on the 1S–3S to 1S–2S ratio waits on a confirmed 1S–3S figure.* |
| Q8 | Quantum and atomic, Particles and nuclei | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| Q9 | Quantum and atomic | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| Q10 | Quantum and atomic | The results of nine yes-or-no measurements in a square can't all have been fixed in advance: their row and column products beat the limit of 4 that fixed values must keep (contextuality). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| Q11 | Particles and nuclei | The muon's magnetic anomaly, (g − 2)/2, is 0.001 165 920 715 (145). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| Q12 | Quantum and atomic | Magnetic flux through a superconducting ring comes in steps, and the step is h/2e: the current is carried by pairs of electrons. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. *Provisional target: The window is h/2e ± 40%: the paper's ± 20% taken as one standard deviation, which the paper does not say. It keeps London's h/e out. Later Josephson measurements are far tighter and have not been opened.* |

## Time, heat and information

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| T2 | Heat and information | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Partly derived (partly shown). A black hole's horizon area never shrinks, which behaves like an entropy; ordinary entropy is outside the theory. Originally from Hawking (1971); Bekenstein (1973). |
| T3 | Heat and information | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| T4 | Heat and information, Quantum and atomic, Spacetime and motion | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Initial data fix the evolution both ways where the solution stays regular, but singularities cut it off. Originally from Choquet-Bruhat (1952); Penrose (1965). |
| T5 | Heat and information, Quantum and atomic | A solid's heat capacity falls below the classical value as it cools, and for diamond it is far below already at room temperature: the atoms' vibrations freeze out. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. *Provisional target: The window is the spread of the samples the NIST Chemistry WebBook lists near room temperature, rounded outward. The original papers and their uncertainties have not been opened.* |

## What is conserved

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| C1 | Spacetime and motion | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Energy is conserved locally (the stress tensor has no divergence), and in total for an isolated system; in an expanding universe no total energy is defined. Originally from Arnowitt, Deser and Misner (1962); Noether (1918). |
| C2 | Spacetime and motion | Momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Conserved locally, and in total for an isolated system. Originally from Arnowitt, Deser and Misner (1962). |
| C3 | Spacetime and motion | Angular momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Conserved locally, and in total for an isolated system. Originally from Arnowitt, Deser and Misner (1962). |
| C4 | Particles and nuclei, Light and electromagnetism | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Unproven. Comes from Maxwell's equations, added as matter. |

## The universe as a whole

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| K1 | Cosmology | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet in Lean (in the literature, not yet in Lean). Friedmann's and Lemaître's expanding solutions; the rate is measured, not predicted. Originally from Friedmann (1922); Lemaître (1927). |
| K2 | Cosmology | Over the last few billion years the expansion has been speeding up. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Adapted (forced fit). Possible with a cosmological constant chosen to match. Originally from Einstein (1917); Riess et al. (1998). |
| K3 | Cosmology, Heat and information, Light and electromagnetism | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Unproven. The expansion is its own; the hot gas and its blackbody light need thermal and atomic physics from outside. Originally from Alpher and Herman (1948). *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | Cosmology | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Unproven. Sets the expansion rate; the nuclear reactions come from outside. Originally from Alpher, Bethe and Gamow (1948). |
| K5 | Cosmology | Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Partly derived (partly shown). Small ripples in pressureless matter grow in step with the scale factor; the starting ripples and the dark matter are put in. Originally from Lifshitz (1946). *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Cosmology | Space is flat on the largest scales, to within 1%. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Adapted (forced fit). Flatness is a choice of starting conditions. |
| K7 | Cosmology | The afterglow was hotter in the past: gas in a galaxy seen at redshift 0.89 sits in radiation at about 5.1 K, not today's 2.7 K. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Unproven. Radiation in an expanding universe cools as 1 + z, which is this theory's redshift; the afterglow itself and its temperature today come from outside. Worked out in Lean on the ΛCDM sheet, not here. Originally from Tolman (1934). |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| N1 | Light and electromagnetism, Quantum and atomic | The fine-structure constant at low energy: 1/α. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| N2 | Particles and nuclei | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| N3 | Particles and nuclei | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |
| N4 | Gravity, Particles and nuclei | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-input.svg) Input (a measured input) | G is a measured input. |
| N5 | Cosmology | The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Adapted (forced fit). The cosmological constant is a free number in the field equations. Originally from Einstein (1917). |
| N6 | Particles and nuclei | The Higgs boson is 1.373 times as heavy as the Z boson. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: matter and quanta are outside the theory. |

## Overlap tier

This theory does not claim to unify everything, so it is not asked for the overlap tier: the consistency requirements for where domains meet (O1 black hole interiors, O2 the very early universe, O3 black hole entropy). They are not measurements and are never counted in a score. They are listed in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md#overlap-tier-consistency-requirements-not-measurements).

## Merged targets (not counted)

| Id | What was observed | What happened |
|---|---|---|
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Merged into M7: its main clause was true by definition. "A state's rest mass is its kind's mass" is now part of M7, and the measured masses are N2 and N3. |
| L6 | Two boosts in different directions leave a rotation behind (Thomas precession). | Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3. |
| Q4 | Quantum amplitudes need complex numbers; real ones are not enough. | Merged into Q5: the reading "amplitudes need complex numbers" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here. |
| T1 | Time has a direction: we remember the past and not the future. | Merged into T2: no measurement and no neutral definition of a record (it passed with "record := earlier"), and its explanation is T2's. |
