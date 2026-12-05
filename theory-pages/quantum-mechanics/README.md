# Reality Check: Quantum mechanics (1925–1932)

**Met 6 of 56 · true but not yet in Lean 8 · inputs needed 0 · ruled out 5.** Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/QuantumMechanics.lean).

Non-relativistic quantum mechanics as Heisenberg, Schrödinger, Dirac and von Neumann left it: complex amplitudes, the Born rule, unitary evolution and the projection postulate, with no relativity, fields or gravity. The targets it meets are proved for one spin ½ and a pair of them, each from one of the theory's starting rules. Sources: Dirac, The Principles of Quantum Mechanics (1930); von Neumann (1932); Sakurai, Modern Quantum Mechanics; Bell (1964); Clauser, Horne, Shimony and Holt (1969); Tsirelson (1980).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 6 | fully proved in Lean from the theory's own starting points; the only label that counts | 6 proved in Lean |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 8 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here | 8 in the literature, not yet in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 2 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 2 partly shown |
| ![](fit-input.svg) | **Input** | 0 | a measured constant the theory takes as given, not claimed as a prediction |  |
| ![](fit-adapted.svg) | **Adapted** | 5 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 5 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 3 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 3 unproven |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 5 | the theory gets it wrong: it predicts something outside what was measured | 5 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 27 | nothing yet | 27 not yet |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M2 | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Tunnelling gives alpha decay (Gamow) and a state coupled to a continuum decays exponentially to a good approximation (Weisskopf and Wigner); not in Lean, which needs analysis core Lean lacks. Originally from Gamow (1928); Weisskopf and Wigner (1930). *Provisional target: The tolerance 1/20 is looser than every limit read from Norman et al. 1988, whose table has not been re-opened.* |
| M4 | Every particle that exists alone carries a whole number of electron charges. | ![](fit-adapted.svg) Adapted (forced fit) | Charges are put in by hand; nothing here makes them whole steps. Originally from Dirac, The Principles of Quantum Mechanics (1930). |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-derived.svg) **Derived** (met) | Proved for a spin-½ state of two complex amplitudes: a full turn about z, two half turns diag(−i, i), multiplies it by −1 and two full turns restore it. That a turn acts through half its angle is the theory's rule for spin ½ (Pauli), built into the turn used here. Originally from Pauli (1927); Sakurai, Modern Quantum Mechanics, ch. 3. Lean: `Theories.QM.m5`, `Theories.QM.fullTurn_eq`. |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-adapted.svg) Adapted (forced fit) | Antisymmetric states for electrons are a rule added to match the periodic table; why spin ½ goes with it needs relativistic field theory. Originally from Pauli (1925); Heisenberg (1926); Dirac (1926). |
| M7 | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Identical particles are handled by the symmetrization postulate: only symmetric or antisymmetric states are allowed. A starting rule, not proved here. Originally from Dirac (1926); Sakurai, ch. 7. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M9 | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M10 | Quarks are never seen alone: everything that exists alone is colourless, and quarks carry thirds of the electron's charge. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M11 | The proton has a size: its charge radius is 0.841 fm. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M12 | The universe holds far more matter than antimatter. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is the wave of the same field: its speed is fixed by the electric and magnetic force constants. | ![](fit-unproven.svg) Unproven | The Coulomb potential is taken over from classical electromagnetism and put into the Schrödinger equation. Originally from Schrödinger (1926). *Provisional target: The 3 × 10⁻¹⁵ and the 10⁻⁴ come from sources not re-opened (Williams, Faller and Hill 1971; Rosa and Dorsey 1907).* |
| F2 | The charged weak force tells left from right: it acts on left-handed particles and right-handed antiparticles only. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F3 | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F4 | Forces are carried by whole-spin particles. Seen: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F5 | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G2 | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-unproven.svg) Unproven | Newton's potential can be put into the Schrödinger equation, and neutron interference in Earth's field agrees, but gravity itself is not explained. Originally from Colella, Overhauser and Werner (1975). *Provisional target: The 1 part in 100 across the band is deliberately loose; the band tolerances (Adelberger et al. 2003) have not been re-opened.* |
| G3 | Light passing the Sun bends, by twice what Newton's gravity would give a particle. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-notYet.svg) Not yet | Says nothing about this. *Provisional target: The window 42.90 to 43.06 is an inherited round figure with no traced source for its width.* |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G6 | Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of a spin-2 wave. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G7 | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy casts a shadow of the predicted size. | ![](fit-notYet.svg) Not yet | Says nothing about this. *Provisional target: No window is set: Sgr A*'s mass and distance (GRAVITY) have not been re-opened. Until they are, this target has no Lean goal and can't be met by anyone.* |
| G8 | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G9 | The outer parts of galaxies turn faster than the pull of their visible matter gives under Newton's law. Whether unseen matter or a different law is the cause is open. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | The Schrödinger equation is Galilean: velocities add without limit. Originally from Schrödinger (1926). *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet: its source has not been re-opened, and a number that is not confirmed may not decide a score.* |
| L2 | No experiment can tell a moving laboratory from one at rest. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | It has no preferred frame, but its frame changes are Galileo's, not Lorentz's. Originally from Sakurai, ch. 2. |
| L3 | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-adapted.svg) Adapted (forced fit) | Three space directions and a separate time are assumed. |
| L4 | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | A wave packet spreads instantly over all space; nothing limits it to the speed of light. Originally from Hegerfeldt (1974). |
| L5 | Moving clocks run slow. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Time is absolute here: moving clocks don't run slow. |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The order of two measurements matters: spin along z, then along x, then along z again no longer gives the first result for sure. Not proved here yet: this sheet's model hands over one measurement axis only. The fact behind it for position and momentum, xp − px = iħ, is proved in PhysLean and restated in RealityCheckPhyslib/Commutator.lean. Originally from Born and Jordan (1925); Dirac (1930). |
| Q2 | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-derived.svg) **Derived** (met) | Proved for the two-level states: the paths (1, 1) and (−1, 1) each reach the "up" detector, together they give it a dark fringe, and the "down" detector still clicks. Superposition is the theory's starting rule. Originally from Dirac (1930), ch. 1. Lean: `Theories.QM.q2`, `Theories.QM.inner_add`. |
| Q3 | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-derived.svg) **Derived** (met) | The Born rule is a starting postulate, used here as the definition of the odds: a chance is the squared size of an amplitude, and amplitudes add. A squared size has no three-way term, so the three-path term is exactly zero, inside any window; pairs do interfere (Q2). Deriving the rule from less (Gleason) is not attempted. Originally from Born (1926); Gleason (1957). Lean: `Theories.QM.q3`, `Theories.QM.third_zero`. |
| Q5 | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-derived.svg) **Derived** (met) | Proved for two spin-½ particles in the singlet state: the correlation of spins along unit directions a and b is −a·b, so each joint chance is (1 ± a·b)/4: none is negative, the four add to 1, and each side's own odds are one half whatever the other measures. CHSH squared is at most 8 (Tsirelson), and rational settings from the 20-21-29 triangle reach 82/29 ≈ 2.8276, above the measured 2.8266. The joint chances use the expanded form of the projector average. Originally from Bell (1964); Clauser, Horne, Shimony and Holt (1969); Tsirelson (1980). Lean: `Theories.QM.q5`, `Theories.QM.corr_eq`. |
| Q6 | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-derived.svg) **Derived** (met) | Proved from the projection postulate: after a result the state is that result's own state, so repeating gives it again. How one result comes about (the measurement problem) is not explained; the postulate is assumed. Originally from von Neumann, Mathematical Foundations of Quantum Mechanics (1932). Lean: `Theories.QM.q6`. |
| Q7 | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The Schrödinger equation gives hydrogen's levels −13.6 eV/n²: 13.5983 eV to ionize with the reduced mass, inside the range at this precision; finer digits need relativistic and QED corrections. Needs differential equations, not in core Lean. Originally from Schrödinger (1926); Pauli (1926). *Provisional target: The 1 part in 10⁴ is looser than the data; a tight window on the 1S–3S to 1S–2S ratio waits on a confirmed 1S–3S figure.* |
| Q8 | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Pauli's spin theory puts g = 2 in by hand, so g/2 = 1 exactly; the measured excess needs QED. Originally from Pauli (1927); Schwinger (1948). Predicts 100000000000000 units of 10⁻¹⁴ (measured range 100115965218033 to 100115965218085). |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Follows from the commutator by the Cauchy–Schwarz inequality; needs the infinite-dimensional states of Q1, so not in Lean here. Originally from Kennard (1927); Robertson (1929). |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T2 | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Unitary evolution keeps von Neumann's entropy fixed; a rise needs coarse-graining and a low-entropy start, both added from outside. Originally from von Neumann (1932). |
| T3 | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-unproven.svg) Unproven | Landauer's bound comes from statistical mechanics with quantum states counted; not derived here. Originally from Landauer (1961). |
| T4 | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-derived.svg) **Derived** (met) | Proved for a one-step evolution of the two-level states: a rotation with p² + q² = 1 is undone exactly by its inverse and keeps total probability. Unitary evolution is the theory's starting rule; measurement (Q6) is the exception it doesn't explain. Originally from Schrödinger (1926); Wigner (1931). Lean: `Theories.QM.t4`, `Theories.QM.back_step`, `Theories.QM.step_keeps`. |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Evolution commutes with the Hamiltonian, so energy's average and spread stay fixed (a textbook step, not in Lean here). Originally from Ehrenfest (1927); Sakurai, ch. 2. |
| C2 | Momentum is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Follows from translation symmetry of the Hamiltonian; not in Lean here. Originally from Wigner (1931). |
| C3 | Angular momentum is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Follows from rotation symmetry of the Hamiltonian; not in Lean here. Originally from Wigner (1931). |
| C4 | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Particle number is fixed and probability obeys a continuity equation, so total charge can't change; but nothing here lets charge move between kinds. Originally from Schrödinger (1926). |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| K2 | Over the last few billion years the expansion has been speeding up. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| K3 | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-notYet.svg) Not yet | Says nothing about this. *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| K5 | Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion. | ![](fit-notYet.svg) Not yet | Says nothing about this. *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Space is flat on the largest scales, to within 1%. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | The fine-structure constant at low energy: 1/α. | ![](fit-adapted.svg) Adapted (forced fit) | α is a measured input. |
| N2 | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-adapted.svg) Adapted (forced fit) | Both masses are inputs. |
| N3 | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N5 | The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Merged targets (not counted)

| Id | What was observed | What happened |
|---|---|---|
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Merged into M7: its main clause was true by definition. "A state's rest mass is its kind's mass" is now part of M7, and the measured masses are N2 and N3. |
| L6 | Two boosts in different directions leave a rotation behind (Thomas precession). | Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3. |
| Q4 | Quantum amplitudes need complex numbers; real ones are not enough. | Merged into Q5: the reading "amplitudes need complex numbers" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here. |
| T1 | Time has a direction: we remember the past and not the future. | Merged into T2: no measurement and no neutral definition of a record (it passed with "record := earlier"), and its explanation is T2's. |
