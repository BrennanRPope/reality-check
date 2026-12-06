# Reality Check: The Standard Model (quantum field theory)

**Met 0 of 49 in its own domains · true but not yet in Lean 32 · inputs needed 6 · ruled out 1.**

- **Its domains:** Light and electromagnetism; quantum and atomic; particles and nuclei; spacetime and motion (4 of 7 domains). 49 of the 69 targets are in them; the other 20 are shown as "outside its domain" and count neither for nor against it.
- **Whole list: met 0 of 69 · true but not yet in Lean 33 · inputs needed 6 · ruled out 1.** This is the same sheet against every target, whatever it declares, so nothing is hidden.
- **Overlap tier: not asked (it does not claim to unify everything).**

Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. A theory is graded on the domains it claims to cover ([how domains work](https://github.com/BrennanRPope/reality-check/blob/main/docs/DOMAINS.md)). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/StandardModel.lean).

The Standard Model of particle physics on its own: a relativistic quantum field theory in flat spacetime, with no gravity. Derived and computed, often to many digits, on most particle and quantum targets, but not proved in Lean; a rigorous interacting field theory in four dimensions is itself an open problem. Its inputs (masses, couplings, three generations) are forced fits. Sources: Weinberg, The Quantum Theory of Fields; Peskin and Schroeder (1995); the Particle Data Group's Review of Particle Physics (2024).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label, in its own domains.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 32 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here | 32 in the literature, not yet in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 2 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 2 partly shown |
| ![](fit-input.svg) | **Input** | 6 | a measured constant the theory takes as given, not claimed as a prediction | 6 a measured input |
| ![](fit-adapted.svg) | **Adapted** | 4 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 4 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 0 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess |  |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 1 | the theory gets it wrong: it predicts something outside what was measured | 1 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 4 | nothing yet | 4 not yet |
| ![](fit-outside.svg) | Outside its domain | 20 | not in a domain the theory claims to cover: not counted for or against it | |

## Domains

A theory is graded on the targets in the domains it declares. The count beside each domain is how many targets it holds (a target can sit in more than one), so a small declared domain shows as a small test.

| Domain | Targets in it | Declared by this theory | Met | Not yet in Lean | Ruled out |
|---|---|---|---|---|---|
| Gravity | 14 | no | outside | outside | outside |
| Light and electromagnetism | 5 | **yes** | 0 | 3 | 0 |
| Quantum and atomic | 20 | **yes** | 0 | 15 | 0 |
| Particles and nuclei | 25 | **yes** | 0 | 14 | 1 |
| Heat and information | 5 | no | outside | outside | outside |
| Cosmology | 10 | no | outside | outside | outside |
| Spacetime and motion | 10 | **yes** | 0 | 9 | 0 |

## Matter and particles

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| M1 | Particles and nuclei | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The electron is the lightest charged particle, so charge conservation keeps it; the proton is kept by baryon number, an accidental symmetry of the allowed terms. Originally from Weinberg, The Quantum Theory of Fields (1995–96). |
| M2 | Particles and nuclei, Quantum and atomic | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Decay rates are computed from the couplings (the muon's from the Fermi constant, a fitted input); exponential decay is the standard approximation. Originally from Weisskopf and Wigner (1930); Particle Data Group, Review of Particle Physics (2024). *Provisional target: The tolerance 1/20 is looser than every limit read from Norman et al. 1988, whose table has not been re-opened.* |
| M4 | Particles and nuclei | Every particle that exists alone carries a whole number of electron charges. | ![](fit-adapted.svg) Adapted (forced fit) | Hypercharges are chosen to match; anomaly cancellation ties them together (formalized in Physlib, on Mathlib, not used here). Originally from Bouchiat, Iliopoulos and Meyer (1972). |
| M5 | Quantum and atomic, Particles and nuclei | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Spin ½ comes from the Lorentz group's spinor representation. Originally from Dirac (1928). |
| M6 | Quantum and atomic, Particles and nuclei | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The spin–statistics theorem, proved in axiomatic field theory, not in Lean. Originally from Pauli (1940); Streater and Wightman, PCT, Spin and Statistics, and All That (1964). |
| M7 | Quantum and atomic, Particles and nuclei | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Particles are quanta of one field, so they are exactly identical. Originally from Weinberg, The Quantum Theory of Fields (1995–96). |
| M8 | Particles and nuclei | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The CPT theorem gives every particle an antiparticle of equal mass; QED gives annihilation into light. Originally from Dirac (1931); Lüders (1954); Pauli (1955). |
| M9 | Particles and nuclei | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-adapted.svg) Adapted (forced fit) | Three generations are put in by hand. Originally from Kobayashi and Maskawa (1973). |
| M10 | Particles and nuclei | Quarks are never seen alone: everything that exists alone is colourless, and quarks carry thirds of the electron's charge. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Lattice QCD shows confinement numerically; a proof is the open Yang–Mills mass-gap problem. Originally from Wilson (1974); Jaffe and Witten, Clay problem statement (2000). |
| M11 | Particles and nuclei, Quantum and atomic | The proton has a size: its charge radius is 0.841 fm. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | The electron is pointlike; lattice QCD gives the proton's radius to a few per cent, not to the measured precision. Originally from Djukanovic et al. (2024). |
| M12 | Particles and nuclei, Cosmology | The universe holds far more matter than antimatter. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Its CP violation and electroweak transition give far too little matter excess. Originally from Sakharov (1967); Gavela et al. (1994). |
| M14 | Particles and nuclei | Neutrinos change kind in flight: only about a third of the neutrinos reaching us from the Sun are still the electron kind they were made as. | ![](fit-input.svg) Input (a measured input) | As first written the theory has massless neutrinos that never change kind, which this result rules out. With neutrino masses and mixing added, as is now usual, the mixing angles and mass gaps are measured inputs and the theory does not predict them. Originally from Pontecorvo (1957); SNO Collaboration (2005). |

## Forces

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| F1 | Light and electromagnetism | Charges pull or push as 1/r², and light is the wave of the same field: its speed is fixed by the electric and magnetic force constants. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | QED gives the Coulomb force at long range and light as the same field's wave. Originally from Feynman (1949); Weinberg, The Quantum Theory of Fields (1995–96). *Provisional target: The 3 × 10⁻¹⁵ and the 10⁻⁴ come from sources not re-opened (Williams, Faller and Hill 1971; Rosa and Dorsey 1907).* |
| F2 | Particles and nuclei | The charged weak force tells left from right: it acts on left-handed particles and right-handed antiparticles only. | ![](fit-adapted.svg) Adapted (forced fit) | Only left-handed fields are given weak charge: chosen to match Wu's experiment. Originally from Lee and Yang (1956); Weinberg (1967). |
| F3 | Particles and nuclei | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Asymptotic freedom is computed; binding at long range comes from lattice QCD. Originally from Gross and Wilczek (1973); Politzer (1973). |
| F4 | Particles and nuclei | Forces are carried by whole-spin particles. Seen: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Gauge fields have spin 1 by construction; the W and Z get mass from the Higgs field. Originally from Yang and Mills (1954); Weinberg (1967). |
| F5 | Particles and nuclei | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The Higgs mechanism predicted the boson and that couplings grow with mass; its mass is an input. Originally from Englert and Brout (1964); Higgs (1964); ATLAS and CMS (2012). |
| F6 | Particles and nuclei | The weak force tells matter from antimatter: the long-lived neutral kaon decays to two pions, which an exact mirror symmetry between matter and antimatter forbids. | ![](fit-input.svg) Input (a measured input) | One complex phase in the quark mixing matrix breaks the symmetry. The theory holds the effect, and the phase's size is a measured input, so the number is not predicted. Originally from Kobayashi and Maskawa (1973). |

## Gravity

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| G1 | Gravity | Everything falls the same way, whatever it is made of. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G2 | Gravity | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. *Provisional target: The 1 part in 100 across the band is deliberately loose; the band tolerances (Adelberger et al. 2003) have not been re-opened.* |
| G3 | Gravity | Light passing the Sun bends, by twice what Newton's gravity would give a particle. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G4 | Gravity | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. *Provisional target: The window 42.90 to 43.06 is an inherited round figure with no traced source for its width.* |
| G5 | Gravity | Clocks run slower lower down in a gravitational field. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G6 | Gravity | Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of a spin-2 wave. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G7 | Gravity | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy casts a shadow of the predicted size. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. *Provisional target: No window is set: Sgr A*'s mass and distance (GRAVITY) have not been re-opened. Until they are, this target has no Lean goal and can't be met by anyone.* |
| G8 | Gravity | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G9 | Gravity, Cosmology | The outer parts of galaxies turn faster than the pull of their visible matter gives under Newton's law. Whether unseen matter or a different law is the cause is open. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G10 | Gravity | The orbit of the Hulse–Taylor pulsar shrinks, at the rate at which gravitational waves would carry its energy away. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G11 | Gravity | A radio signal passing the Sun is delayed, by twice what the slowing of clocks near the Sun alone would give. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G13 | Gravity, Quantum and atomic | Earth's gravity shifts the phase of a neutron's wave: two paths at different heights arrive out of step, by an amount that holds both g and Planck's constant. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G14 | Gravity, Quantum and atomic | A neutron held above a mirror by Earth's gravity has discrete states: none get through a slit lower than the lowest state, though a classical ball would. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |

## Light, the speed limit and moving frames

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| L1 | Spacetime and motion, Light and electromagnetism | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Lorentz invariance is a starting postulate of relativistic field theory; the flat-spacetime proofs on the special relativity sheet are not repeated here. Originally from Weinberg, The Quantum Theory of Fields (1995–96). *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet: its source has not been re-opened, and a number that is not confirmed may not decide a score.* |
| L2 | Spacetime and motion | No experiment can tell a moving laboratory from one at rest. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A starting postulate: the fields carry representations of the Poincaré group. Originally from Wigner (1939). |
| L3 | Spacetime and motion | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-adapted.svg) Adapted (forced fit) | Three space directions and one time are put in. |
| L4 | Spacetime and motion | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Microcausality: fields commute outside the light cone. Originally from Streater and Wightman (1964). |
| L5 | Spacetime and motion | Moving clocks run slow. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Follows from Lorentz transformations; unstable particles' lifetimes stretch as computed. Originally from Bailey et al. (1977). |
| L7 | Spacetime and motion, Particles and nuclei | Mass lost against energy given off: when a silicon or sulfur nucleus gives off gamma rays after taking in a neutron, the mass it loses (weighed in a Penning trap) times c² matches the gamma rays' energy (measured by crystal diffraction). | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Built on special relativity: a bound system's mass is its total energy over c², so a nucleus that gives off gamma rays of energy E loses mass E/c². Originally from Einstein (1905). |

## Quantum behaviour

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| Q1 | Quantum and atomic | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Canonical commutation relations, a starting rule. Originally from Weinberg, The Quantum Theory of Fields (1995–96). |
| Q2 | Quantum and atomic | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Superposition of amplitudes, a starting rule; proved for a two-level system on the quantum mechanics sheet, not repeated here. Originally from Dirac (1930). |
| Q3 | Quantum and atomic | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The Born rule, a starting postulate. Originally from Born (1926). |
| Q5 | Quantum and atomic | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Quantum theory gives Tsirelson's 2√2, and microcausality gives no signalling; proved for a spin pair on the quantum mechanics sheet. Originally from Tsirelson (1980). |
| Q6 | Quantum and atomic | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | The projection rule is assumed; how one result comes about is open. Originally from von Neumann (1932). |
| Q7 | Quantum and atomic | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Hydrogen's levels from the Dirac equation with QED corrections agree with the measured ionization energy, given α and the masses. Originally from Dirac (1928); Lamb and Retherford (1947); CODATA 2022. *Provisional target: The 1 part in 10⁴ is looser than the data; a tight window on the 1S–3S to 1S–2S ratio waits on a confirmed 1S–3S figure.* |
| Q8 | Quantum and atomic, Particles and nuclei | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | QED gives g/2 to about a part in 10¹² given α, taken from another measurement. Originally from Schwinger (1948); Aoyama, Kinoshita and Nio (2019). |
| Q9 | Quantum and atomic | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Follows from the commutator. Originally from Kennard (1927); Robertson (1929). |
| Q10 | Quantum and atomic | The results of nine yes-or-no measurements in a square can't all have been fixed in advance: their row and column products beat the limit of 4 that fixed values must keep (contextuality). | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Quantum theory gives 6 for any state of two two-level systems; shown for trapped ions' spins. Not proved on this sheet. Originally from Kochen and Specker (1967); Cabello (2008). |
| Q11 | Particles and nuclei | The muon's magnetic anomaly, (g − 2)/2, is 0.001 165 920 715 (145). | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | True given inputs. QED, the weak force and the strong force each add a part; the strong part can't be computed from first principles on paper and depends on which hadronic input is used. With lattice QCD the total agrees with the measurement (the 2025 White Paper); with the older electron–positron cross-section data it sat lower. Originally from Aoyama et al., Physics Reports 887 (2020); Aliberti et al., the 2025 White Paper update. |
| Q12 | Quantum and atomic | Magnetic flux through a superconducting ring comes in steps, and the step is h/2e: the current is carried by pairs of electrons. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through quantum mechanics with electrons paired as in the theory of superconductors: steps of h/2e = 2067.83 × 10⁻¹⁸ Wb. Not in Lean. Originally from Bardeen, Cooper and Schrieffer (1957). Predicts 2068 units of 10⁻¹⁸ Wb (measured range 1240 to 2895). *Provisional target: The window is h/2e ± 40%: the paper's ± 20% taken as one standard deviation, which the paper does not say. It keeps London's h/e out. Later Josephson measurements are far tighter and have not been opened.* |

## Time, heat and information

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| T2 | Heat and information | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Partly derived (partly shown). Statistical mechanics of the fields gives it from a low-entropy start it doesn't explain. |
| T3 | Heat and information | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet in Lean (in the literature, not yet in Lean). Landauer's bound from quantum statistical mechanics. Originally from Landauer (1961). |
| T4 | Heat and information, Quantum and atomic, Spacetime and motion | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Evolution is unitary (the S-matrix is unitary by construction). Originally from Weinberg, The Quantum Theory of Fields (1995–96). |
| T5 | Heat and information, Quantum and atomic | A solid's heat capacity falls below the classical value as it cools, and for diamond it is far below already at room temperature: the atoms' vibrations freeze out. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through quantum mechanics: lattice vibrations come in quanta (Einstein, Debye). Not in Lean. Originally from Einstein (1907); Debye (1912). *Provisional target: The window is the spread of the samples the NIST Chemistry WebBook lists near room temperature, rounded outward. The original papers and their uncertainties have not been opened.* |

## What is conserved

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| C1 | Spacetime and motion | Energy is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From time-translation symmetry. Originally from Noether (1918). |
| C2 | Spacetime and motion | Momentum is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From space-translation symmetry. Originally from Noether (1918). |
| C3 | Spacetime and motion | Angular momentum is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From rotation symmetry. Originally from Noether (1918). |
| C4 | Particles and nuclei, Light and electromagnetism | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From the U(1) gauge symmetry. Originally from Noether (1918); Weyl (1929). |

## The universe as a whole

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| K1 | Cosmology | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. |
| K2 | Cosmology | Over the last few billion years the expansion has been speeding up. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. |
| K3 | Cosmology, Heat and information, Light and electromagnetism | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | Cosmology | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Unproven. Its nuclear rates give about 25% helium once the expansion history is supplied by general relativity. Originally from Cyburt, Fields, Olive and Yeh (2016). |
| K5 | Cosmology | Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Cosmology | Space is flat on the largest scales, to within 1%. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. |
| K7 | Cosmology | The afterglow was hotter in the past: gas in a galaxy seen at redshift 0.89 sits in radiation at about 5.1 K, not today's 2.7 K. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this: gravity and the universe as a whole are outside the theory. |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| N1 | Light and electromagnetism, Quantum and atomic | The fine-structure constant at low energy: 1/α. | ![](fit-input.svg) Input (a measured input) | α is a measured input. Originally from Particle Data Group, Review of Particle Physics (2024). |
| N2 | Particles and nuclei | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-input.svg) Input (a measured input) | The electron's mass is an input; lattice QCD gives the proton's to under a per cent from fitted inputs, far short of the measured precision. Originally from Dürr et al. (2008); Borsanyi et al. (2015). |
| N3 | Particles and nuclei | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-input.svg) Input (a measured input) | Both masses are inputs. Originally from Particle Data Group, Review of Particle Physics (2024). |
| N4 | Gravity, Particles and nuclei | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| N5 | Cosmology | The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Without gravity the vacuum's energy has no effect; estimates of it are about 10¹²⁰ too large once gravity is added. Originally from Weinberg (1989). |
| N6 | Particles and nuclei | The Higgs boson is 1.373 times as heavy as the Z boson. | ![](fit-input.svg) Input (a measured input) | The Higgs mass is a free parameter, fixed by measurement. Originally from Particle Data Group, Review of Particle Physics (2024). |

## Overlap tier

This theory does not claim to unify everything, so it is not asked for the overlap tier: the consistency requirements for where domains meet (O1 black hole interiors, O2 the very early universe, O3 black hole entropy). They are not measurements and are never counted in a score. They are listed in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md#overlap-tier-consistency-requirements-not-measurements).

## Merged targets (not counted)

| Id | What was observed | What happened |
|---|---|---|
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Merged into M7: its main clause was true by definition. "A state's rest mass is its kind's mass" is now part of M7, and the measured masses are N2 and N3. |
| L6 | Two boosts in different directions leave a rotation behind (Thomas precession). | Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3. |
| Q4 | Quantum amplitudes need complex numbers; real ones are not enough. | Merged into Q5: the reading "amplitudes need complex numbers" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here. |
| T1 | Time has a direction: we remember the past and not the future. | Merged into T2: no measurement and no neutral definition of a record (it passed with "record := earlier"), and its explanation is T2's. |
