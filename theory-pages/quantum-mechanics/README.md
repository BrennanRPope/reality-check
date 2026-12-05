# Reality Check: Quantum mechanics (1925–1932)

**6 of 60 targets met (derived).** A target counts only when the theory proves it in Lean from its own starting points (and any number it predicts lands in the measured range). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/QuantumMechanics.lean).

Non-relativistic quantum mechanics as Heisenberg, Schrödinger, Dirac and von Neumann left it: complex amplitudes, the Born rule, unitary evolution and the projection postulate, with no relativity, fields or gravity. The targets it meets are proved for one spin ½ and a pair of them, each from one of the theory's starting rules. Sources: Dirac, The Principles of Quantum Mechanics (1930); von Neumann (1932); Sakurai, Modern Quantum Mechanics; Bell (1964); Clauser, Horne, Shimony and Holt (1969); Tsirelson (1980).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 6 | fully proved in Lean from the theory's own starting points; the only label that counts | 6 proved in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 11 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 9 checked, not in Lean, 2 partly shown |
| ![](fit-adapted.svg) | **Adapted** | 6 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 6 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 3 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 3 borrowed from another theory |
| ![](fit-ruledOut.svg) | **Ruled out** | 6 | the theory as it stands predicts something else | 6 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 28 | nothing yet | 28 not yet |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Some particles last indefinitely: the electron and the proton have never been seen to decay. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M2 | Unstable particles decay at random, each kind with its own fixed half-life, so a sample falls off exponentially. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Tunnelling gives alpha decay (Gamow) and a state coupled to a continuum decays exponentially to a good approximation (Weisskopf and Wigner); not in Lean, which needs analysis core Lean lacks. Originally from Gamow (1928); Weisskopf and Wigner (1930). |
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | ![](fit-adapted.svg) Adapted (forced fit) | Each kind's mass is a number put into its Schrödinger equation. Originally from Schrödinger (1926). |
| M4 | Charge comes in whole steps of the electron's charge; quarks carry thirds and are never seen alone. | ![](fit-adapted.svg) Adapted (forced fit) | Charges are put in by hand; nothing here makes them whole steps. Originally from Dirac, The Principles of Quantum Mechanics (1930). |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-derived.svg) **Derived** (met) | Proved for a spin-½ state of two complex amplitudes: a full turn about z, two half turns diag(−i, i), multiplies it by −1 and two full turns restore it. That a turn acts through half its angle is the theory's rule for spin ½ (Pauli), built into the turn used here. Originally from Pauli (1927); Sakurai, Modern Quantum Mechanics, ch. 3. Lean: `Theories.QM.m5`, `Theories.QM.fullTurn_eq`. |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-adapted.svg) Adapted (forced fit) | Antisymmetric states for electrons are a rule added to match the periodic table; why spin ½ goes with it needs relativistic field theory. Originally from Pauli (1925); Heisenberg (1926); Dirac (1926). |
| M7 | Particles of one kind are exactly identical: swapping two changes nothing measurable. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Identical particles are handled by the symmetrization postulate: only symmetric or antisymmetric states are allowed. A starting rule, not proved here. Originally from Dirac (1926); Sakurai, ch. 7. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M9 | Matter comes in three copies (generations) that differ only in mass. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M10 | Quarks are confined: they come in colourless threes and pairs, and pulling them apart makes new particles, not free quarks. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M11 | Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the proton's charge radius is about 0.84 fm. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M12 | The universe holds far more matter than antimatter. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is a wave of the same field. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | The Coulomb potential is taken over from classical electromagnetism and put into the Schrödinger equation. Originally from Schrödinger (1926). |
| F2 | The weak force acts only on left-handed matter (parity is broken). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F3 | The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F4 | Forces are carried by whole-spin particles: the photon, the W and Z, and gluons. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F5 | Particles get their masses from a field whose quantum is a spin-0 boson. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G2 | Gravity pulls as 1/r² at long range, grows with mass and never cancels. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Newton's potential can be put into the Schrödinger equation, and neutron interference in Earth's field agrees, but gravity itself is not explained. Originally from Colella, Overhauser and Werner (1975). |
| G3 | Light grazing the Sun bends. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G6 | Orbiting pairs lose energy to gravitational waves, which travel at light speed with two polarizations. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G7 | Black holes exist: they merge, ring down and cast shadows, and a merger never shrinks the horizon. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G8 | A spinning mass drags the space round it. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G9 | Galaxies spin faster at their edges than their visible matter explains. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | There is one top speed, the same for every observer. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | The Schrödinger equation is Galilean: velocities add without limit. Originally from Schrödinger (1926). |
| L2 | The laws are the same in every moving frame: there is no preferred frame. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | It has no preferred frame, but its frame changes are Galileo's, not Lorentz's. Originally from Sakurai, ch. 2. |
| L3 | Space has three directions and time has one. | ![](fit-adapted.svg) Adapted (forced fit) | Three space directions and a separate time are assumed. |
| L4 | Nothing outruns light, and causes come before their effects. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | A wave packet spreads instantly over all space; nothing limits it to the speed of light. Originally from Hegerfeldt (1974). |
| L5 | Moving clocks run slow and moving rulers shorten. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Time is absolute here: moving clocks don't run slow. |
| L6 | Two boosts in different directions leave a rotation (Thomas precession). | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Galilean boosts commute up to a shift; no rotation is left over. The Thomas factor in fine structure has to be added by hand. Originally from Thomas (1926). |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Order matters: measuring position then momentum is not the same as measuring them the other way round. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Position and momentum obey xp − px = iħ, a starting rule. No finite matrices can satisfy it (the trace of a commutator is zero), so it needs infinite-dimensional states, which this sheet's two-level pieces and core Lean don't supply. Originally from Born and Jordan (1925); Dirac (1930). |
| Q2 | Single particles interfere with themselves, even sent one at a time. | ![](fit-derived.svg) **Derived** (met) | Proved for the two-level states: amplitudes add, and two paths that each reach a detector cancel to a dark fringe. Superposition is the theory's starting rule. Originally from Dirac (1930), ch. 1. Lean: `Theories.QM.q2`, `Theories.QM.inner_add`. |
| Q3 | Odds are the squared size of an amplitude (the Born rule). | ![](fit-derived.svg) **Derived** (met) | The Born rule is a starting postulate, used here as the definition of the odds; the state (3/5)·up + (4/5)·down gives up with chance 9/25. Deriving the rule from less (Gleason) is not attempted. Originally from Born (1926); Gleason (1957). Lean: `Theories.QM.q3`, `Theories.QM.prob_tilted`. |
| Q4 | Amplitudes need complex numbers; real ones are not enough. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Amplitudes are complex by construction, and the quantum score 6√2 in the network game is computed in the paper; the game is not modelled here. Originally from Renou et al., Nature 600 (2021). |
| Q5 | Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal. | ![](fit-derived.svg) **Derived** (met) | Proved for two spin-½ particles in the singlet state: the correlation of spins along unit directions a and b is −a·b, so CHSH squared is at most 8 (Tsirelson) and rational settings from the 3-4-5 triangle reach 2.8; Alice's odds are one half whatever Bob measures. Alice's odds use the expanded form of the projector average. Originally from Bell (1964); Clauser, Horne, Shimony and Holt (1969); Tsirelson (1980). Lean: `Theories.QM.q5`, `Theories.QM.corr_eq`, `Theories.QM.aliceProb_half`. |
| Q6 | A measurement gives one definite result. | ![](fit-derived.svg) **Derived** (met) | Proved from the projection postulate: after a result the state is that result's own state, so repeating gives it again. How one result comes about (the measurement problem) is not explained; the postulate is assumed. Originally from von Neumann, Mathematical Foundations of Quantum Mechanics (1932). Lean: `Theories.QM.q6`. |
| Q7 | Energy comes in quanta set by Planck's constant, and bound systems have discrete levels. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The Schrödinger equation gives hydrogen's levels −13.6 eV/n²: 13.5983 eV to ionize with the reduced mass, inside the range at this precision; finer digits need relativistic and QED corrections. Needs differential equations, not in core Lean. Originally from Schrödinger (1926); Pauli (1926). Predicts 13598 meV (measured range 13598 to 13599). |
| Q8 | The electron's magnetic moment is g/2 = 1.00115965218059(13). | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Pauli's spin theory puts g = 2 in by hand, so g/2 = 1 exactly; the measured excess needs QED. Originally from Pauli (1927); Schwinger (1948). Predicts 100000000000000 units of 10⁻¹⁴ (measured range 100115965218033 to 100115965218085). |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Follows from the commutator by the Cauchy–Schwarz inequality; needs the infinite-dimensional states of Q1, so not in Lean here. Originally from Kennard (1927); Robertson (1929). |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T1 | Time has a direction: we remember the past, not the future. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| T2 | The entropy of a closed system never falls (the second law). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Unitary evolution keeps von Neumann's entropy fixed; a rise needs coarse-graining and a low-entropy start, both added from outside. Originally from von Neumann (1932). |
| T3 | Erasing a bit of information costs at least kT ln 2 of heat. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Landauer's bound comes from statistical mechanics with quantum states counted; not derived here. Originally from Landauer (1961). |
| T4 | Closed quantum systems lose no information: their evolution can be undone. | ![](fit-derived.svg) **Derived** (met) | Proved for a one-step evolution of the two-level states: a rotation with p² + q² = 1 is undone exactly by its inverse and keeps total probability. Unitary evolution is the theory's starting rule; measurement (Q6) is the exception it doesn't explain. Originally from Schrödinger (1926); Wigner (1931). Lean: `Theories.QM.t4`, `Theories.QM.back_step`, `Theories.QM.step_keeps`. |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Evolution commutes with the Hamiltonian, so energy's average and spread stay fixed (a textbook step, not in Lean here). Originally from Ehrenfest (1927); Sakurai, ch. 2. |
| C2 | Momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Follows from translation symmetry of the Hamiltonian; not in Lean here. Originally from Wigner (1931). |
| C3 | Angular momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Follows from rotation symmetry of the Hamiltonian; not in Lean here. Originally from Wigner (1931). |
| C4 | Electric charge is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Particle number is fixed and probability obeys a continuity equation, so total charge can't change; but nothing here lets charge move between kinds. Originally from Schrödinger (1926). |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| K2 | The expansion is speeding up. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| K3 | Space is filled with light from a hot, even early universe, the same in every direction to 1 part in 10⁵. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| K5 | Galaxies and clusters grew from small early ripples. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| K6 | Space is close to flat on the largest scales. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## The numbers nature picked

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | Electromagnetism's strength, the fine-structure constant α. | ![](fit-adapted.svg) Adapted (forced fit) | α is a measured input. |
| N2 | The proton is 1836.15267343 times as heavy as the electron. | ![](fit-adapted.svg) Adapted (forced fit) | Both masses are inputs. |
| N3 | The muon is 206.7682830 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N5 | The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
