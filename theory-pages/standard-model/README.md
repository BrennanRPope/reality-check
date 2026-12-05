# Reality Check: The Standard Model (quantum field theory)

**0 of 60 targets met (derived).** A target counts only when the theory proves it in Lean from its own starting points (and any number it predicts lands in the measured range). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/StandardModel.lean).

The Standard Model of particle physics on its own: a relativistic quantum field theory in flat spacetime, with no gravity. Derived and computed, often to many digits, on most particle and quantum targets, but not proved in Lean; a rigorous interacting field theory in four dimensions is itself an open problem. Its inputs (masses, couplings, three generations) are forced fits. Sources: Weinberg, The Quantum Theory of Fields; Peskin and Schroeder (1995); the Particle Data Group's Review of Particle Physics (2024).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-partlyDerived.svg) | **Partly derived** | 35 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 32 checked, not in Lean, 3 partly shown |
| ![](fit-adapted.svg) | **Adapted** | 7 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 7 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 1 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 1 borrowed from another theory |
| ![](fit-ruledOut.svg) | **Ruled out** | 1 | the theory as it stands predicts something else | 1 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 16 | nothing yet | 16 not yet |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Some particles last indefinitely: the electron and the proton have never been seen to decay. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The electron is the lightest charged particle, so charge conservation keeps it; the proton is kept by baryon number, an accidental symmetry of the allowed terms. Originally from Weinberg, The Quantum Theory of Fields (1995–96). |
| M2 | Unstable particles decay at random, each kind with its own fixed half-life, so a sample falls off exponentially. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Decay rates are computed from the couplings (the muon's from the Fermi constant, a fitted input); exponential decay is the standard approximation. Originally from Weisskopf and Wigner (1930); Particle Data Group, Review of Particle Physics (2024). |
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Every quantum of one field is identical, so each kind has one mass; the masses themselves are inputs. Originally from Weinberg, The Quantum Theory of Fields (1995–96). |
| M4 | Charge comes in whole steps of the electron's charge; quarks carry thirds and are never seen alone. | ![](fit-adapted.svg) Adapted (forced fit) | Hypercharges are chosen to match; anomaly cancellation ties them together (formalized in Physlib, on Mathlib, not used here). Originally from Bouchiat, Iliopoulos and Meyer (1972). |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Spin ½ comes from the Lorentz group's spinor representation. Originally from Dirac (1928). |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The spin–statistics theorem, proved in axiomatic field theory, not in Lean. Originally from Pauli (1940); Streater and Wightman, PCT, Spin and Statistics, and All That (1964). |
| M7 | Particles of one kind are exactly identical: swapping two changes nothing measurable. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Particles are quanta of one field, so they are exactly identical. Originally from Weinberg, The Quantum Theory of Fields (1995–96). |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The CPT theorem gives every particle an antiparticle of equal mass; QED gives annihilation into light. Originally from Dirac (1931); Lüders (1954); Pauli (1955). |
| M9 | Matter comes in three copies (generations) that differ only in mass. | ![](fit-adapted.svg) Adapted (forced fit) | Three generations are put in by hand. Originally from Kobayashi and Maskawa (1973). |
| M10 | Quarks are confined: they come in colourless threes and pairs, and pulling them apart makes new particles, not free quarks. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Lattice QCD shows confinement numerically; a proof is the open Yang–Mills mass-gap problem. Originally from Wilson (1974); Jaffe and Witten, Clay problem statement (2000). |
| M11 | Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the proton's charge radius is about 0.84 fm. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The electron is pointlike; lattice QCD gives the proton's radius to a few per cent, not to the measured precision. Originally from Djukanovic et al. (2024). |
| M12 | The universe holds far more matter than antimatter. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Its CP violation and electroweak transition give far too little matter excess. Originally from Sakharov (1967); Gavela et al. (1994). |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is a wave of the same field. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | QED gives the Coulomb force at long range and light as the same field's wave. Originally from Feynman (1949); Weinberg, The Quantum Theory of Fields (1995–96). |
| F2 | The weak force acts only on left-handed matter (parity is broken). | ![](fit-adapted.svg) Adapted (forced fit) | Only left-handed fields are given weak charge: chosen to match Wu's experiment. Originally from Lee and Yang (1956); Weinberg (1967). |
| F3 | The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Asymptotic freedom is computed; binding at long range comes from lattice QCD. Originally from Gross and Wilczek (1973); Politzer (1973). |
| F4 | Forces are carried by whole-spin particles: the photon, the W and Z, and gluons. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Gauge fields have spin 1 by construction; the W and Z get mass from the Higgs field. Originally from Yang and Mills (1954); Weinberg (1967). |
| F5 | Particles get their masses from a field whose quantum is a spin-0 boson. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The Higgs mechanism predicted the boson and that couplings grow with mass; its mass is an input. Originally from Englert and Brout (1964); Higgs (1964); ATLAS and CMS (2012). |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G2 | Gravity pulls as 1/r² at long range, grows with mass and never cancels. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G3 | Light grazing the Sun bends. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G6 | Orbiting pairs lose energy to gravitational waves, which travel at light speed with two polarizations. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G7 | Black holes exist: they merge, ring down and cast shadows, and a merger never shrinks the horizon. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G8 | A spinning mass drags the space round it. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| G9 | Galaxies spin faster at their edges than their visible matter explains. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | There is one top speed, the same for every observer. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Lorentz invariance is a starting postulate of relativistic field theory; the flat-spacetime proofs on the special relativity sheet are not repeated here. Originally from Weinberg, The Quantum Theory of Fields (1995–96). |
| L2 | The laws are the same in every moving frame: there is no preferred frame. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A starting postulate: the fields carry representations of the Poincaré group. Originally from Wigner (1939). |
| L3 | Space has three directions and time has one. | ![](fit-adapted.svg) Adapted (forced fit) | Three space directions and one time are put in. |
| L4 | Nothing outruns light, and causes come before their effects. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Microcausality: fields commute outside the light cone. Originally from Streater and Wightman (1964). |
| L5 | Moving clocks run slow and moving rulers shorten. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Follows from Lorentz transformations; unstable particles' lifetimes stretch as computed. Originally from Bailey et al. (1977). |
| L6 | Two boosts in different directions leave a rotation (Thomas precession). | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Follows from composing Lorentz boosts; the Dirac equation gives the fine-structure factor ½ directly. Originally from Dirac (1928); Thomas (1926). |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Order matters: measuring position then momentum is not the same as measuring them the other way round. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Canonical commutation relations, a starting rule. Originally from Weinberg, The Quantum Theory of Fields (1995–96). |
| Q2 | Single particles interfere with themselves, even sent one at a time. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Superposition of amplitudes, a starting rule; proved for a two-level system on the quantum mechanics sheet, not repeated here. Originally from Dirac (1930). |
| Q3 | Odds are the squared size of an amplitude (the Born rule). | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The Born rule, a starting postulate. Originally from Born (1926). |
| Q4 | Amplitudes need complex numbers; real ones are not enough. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Amplitudes are complex by construction. Originally from Renou et al. (2021). |
| Q5 | Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Quantum theory gives Tsirelson's 2√2, and microcausality gives no signalling; proved for a spin pair on the quantum mechanics sheet. Originally from Tsirelson (1980). |
| Q6 | A measurement gives one definite result. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | The projection rule is assumed; how one result comes about is open. Originally from von Neumann (1932). |
| Q7 | Energy comes in quanta set by Planck's constant, and bound systems have discrete levels. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Hydrogen's levels from the Dirac equation with QED corrections agree with the measured ionization energy, given α and the masses. Originally from Dirac (1928); Lamb and Retherford (1947); CODATA 2022. |
| Q8 | The electron's magnetic moment is g/2 = 1.00115965218059(13). | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | QED gives g/2 to about a part in 10¹² given α, taken from another measurement. Originally from Schwinger (1948); Aoyama, Kinoshita and Nio (2019). |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Follows from the commutator. Originally from Kennard (1927); Robertson (1929). |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T1 | Time has a direction: we remember the past, not the future. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Its laws are symmetric under CPT; the arrow needs a low-entropy start from outside. Originally from Lüders (1954). |
| T2 | The entropy of a closed system never falls (the second law). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Statistical mechanics of the fields gives it from a low-entropy start it doesn't explain. |
| T3 | Erasing a bit of information costs at least kT ln 2 of heat. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Landauer's bound from quantum statistical mechanics. Originally from Landauer (1961). |
| T4 | Closed quantum systems lose no information: their evolution can be undone. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Evolution is unitary (the S-matrix is unitary by construction). Originally from Weinberg, The Quantum Theory of Fields (1995–96). |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From time-translation symmetry. Originally from Noether (1918). |
| C2 | Momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From space-translation symmetry. Originally from Noether (1918). |
| C3 | Angular momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From rotation symmetry. Originally from Noether (1918). |
| C4 | Electric charge is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From the U(1) gauge symmetry. Originally from Noether (1918); Weyl (1929). |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| K2 | The expansion is speeding up. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| K3 | Space is filled with light from a hot, even early universe, the same in every direction to 1 part in 10⁵. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Its nuclear rates give about 25% helium once the expansion history is supplied by general relativity. Originally from Cyburt, Fields, Olive and Yeh (2016). |
| K5 | Galaxies and clusters grew from small early ripples. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| K6 | Space is close to flat on the largest scales. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |

## The numbers nature picked

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | Electromagnetism's strength, the fine-structure constant α. | ![](fit-adapted.svg) Adapted (forced fit) | α is a measured input. Originally from Particle Data Group, Review of Particle Physics (2024). |
| N2 | The proton is 1836.15267343 times as heavy as the electron. | ![](fit-adapted.svg) Adapted (forced fit) | The electron's mass is an input; lattice QCD gives the proton's to under a per cent from fitted inputs, far short of the measured precision. Originally from Dürr et al. (2008); Borsanyi et al. (2015). |
| N3 | The muon is 206.7682830 times as heavy as the electron. | ![](fit-adapted.svg) Adapted (forced fit) | Both masses are inputs. Originally from Particle Data Group, Review of Particle Physics (2024). |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Says nothing about this: gravity and the universe as a whole are outside the theory. |
| N5 | The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units. | ![](fit-notYet.svg) Not yet | Without gravity the vacuum's energy has no effect; estimates of it are about 10¹²⁰ too large once gravity is added. Originally from Weinberg (1989). |
