# Reality Check: Standard Model + general relativity

**0 of 60 targets met (derived).** A target counts only when the theory proves it in Lean from its own starting points (and any number it predicts lands in the measured range). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/StandardModelGR.lean).

The Standard Model of particle physics with general relativity and Friedmann cosmology with a cosmological constant: today's mainstream physics. Derived and computed, often to many digits, on most targets, but nothing is proved in Lean. Inputs it does not explain (masses, α, three generations, the cosmological constant) are forced fits. Sources: the Particle Data Group's Review of Particle Physics; Weinberg, The Quantum Theory of Fields; Will, Living Reviews in Relativity (2014); Planck 2018.

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-partlyDerived.svg) | **Partly derived** | 46 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 42 checked, not in Lean, 4 partly shown |
| ![](fit-adapted.svg) | **Adapted** | 11 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 11 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 1 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 1 borrowed from another theory |
| ![](fit-ruledOut.svg) | **Ruled out** | 2 | the theory as it stands predicts something else | 2 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 0 | nothing yet |  |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Some particles last indefinitely: the electron and the proton have never been seen to decay. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The electron is the lightest charged particle, so charge conservation keeps it; the proton is kept by baryon number, an accidental symmetry. |
| M2 | Unstable particles decay at random, each kind with its own fixed half-life, so a sample falls off exponentially. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Decay rates are computed (the muon's from the Fermi constant, a fitted input); exponential decay is quantum mechanics' standard approximation. |
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Every quantum of a field is identical, so each kind has one mass; the masses themselves are fitted (N2, N3). |
| M4 | Charge comes in whole steps of the electron's charge; quarks carry thirds and are never seen alone. | ![](fit-adapted.svg) Adapted (forced fit) | Hypercharges are chosen to match; anomaly cancellation ties them together (formalized in Physlib). Quarks never alone: see M10. |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Spin ½ comes from the Lorentz group's spinor representation (Dirac). |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The spin-statistics theorem, proved in axiomatic quantum field theory (Pauli; Streater and Wightman), not in Lean. |
| M7 | Particles of one kind are exactly identical: swapping two changes nothing measurable. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Particles are quanta of one field, so they are exactly identical. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The CPT theorem gives every particle an antiparticle of equal mass; QED gives annihilation into light. |
| M9 | Matter comes in three copies (generations) that differ only in mass. | ![](fit-adapted.svg) Adapted (forced fit) | Three generations are put in by hand; nothing in the theory fixes the number. |
| M10 | Quarks are confined: they come in colourless threes and pairs, and pulling them apart makes new particles, not free quarks. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Lattice QCD computations show confinement; a proof in the continuum is the open Yang–Mills mass-gap problem. |
| M11 | Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the proton's charge radius is about 0.84 fm. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The electron is pointlike in the theory; lattice QCD gives the proton's radius to a few per cent. |
| M12 | The universe holds far more matter than antimatter. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | The Standard Model's CP violation and electroweak transition give far too little matter excess; something beyond it is needed. |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is a wave of the same field. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | QED gives the Coulomb force and light as the same field's wave. |
| F2 | The weak force acts only on left-handed matter (parity is broken). | ![](fit-adapted.svg) Adapted (forced fit) | Only left-handed fields feel SU(2): chosen to match Wu's experiment, not derived. |
| F3 | The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Asymptotic freedom is computed (Gross, Wilczek, Politzer 1973); strong binding at long range from lattice QCD. |
| F4 | Forces are carried by whole-spin particles: the photon, the W and Z, and gluons. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Gauge fields are spin 1 by construction of a gauge theory. |
| F5 | Particles get their masses from a field whose quantum is a spin-0 boson. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The Higgs mechanism predicted the boson; its mass is fitted. Physlib proves facts about the Higgs potential's minimum. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The equivalence principle, a starting postulate of general relativity. |
| G2 | Gravity pulls as 1/r² at long range, grows with mass and never cancels. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Newton's pull is general relativity's weak-field limit; G is a measured input. |
| G3 | Light grazing the Sun bends. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | 1.7512 arcseconds at the limb. Predicts 1751200 microarcseconds (measured range 1750800 to 1751500). |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | 42.98 arcseconds a century. Predicts 4298 hundredths of an arcsecond per century (measured range 4290 to 4306). |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Gravitational redshift. |
| G6 | Orbiting pairs lose energy to gravitational waves, which travel at light speed with two polarizations. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The quadrupole formula; waves at c with two polarizations. |
| G7 | Black holes exist: they merge, ring down and cast shadows, and a merger never shrinks the horizon. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Schwarzschild and Kerr solutions; numerical-relativity templates match LIGO and Virgo signals. |
| G8 | A spinning mass drags the space round it. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Frame dragging (Lense–Thirring), matched by Gravity Probe B. |
| G9 | Galaxies spin faster at their edges than their visible matter explains. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | With only Standard Model matter, general relativity predicts falling rotation curves; dark matter beyond the Standard Model is needed. |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | There is one top speed, the same for every observer. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A starting postulate of relativity. |
| L2 | The laws are the same in every moving frame: there is no preferred frame. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A starting postulate of relativity. |
| L3 | Space has three directions and time has one. | ![](fit-adapted.svg) Adapted (forced fit) | Three space dimensions and one time are put in, not derived. |
| L4 | Nothing outruns light, and causes come before their effects. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Microcausality: fields commute outside the light cone. |
| L5 | Moving clocks run slow and moving rulers shorten. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Time dilation and length contraction follow from Lorentz transformations. |
| L6 | Two boosts in different directions leave a rotation (Thomas precession). | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Thomas precession follows from composing Lorentz boosts. |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Order matters: measuring position then momentum is not the same as measuring them the other way round. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Non-commuting operators, a starting rule of quantum mechanics. |
| Q2 | Single particles interfere with themselves, even sent one at a time. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Superposition of amplitudes. |
| Q3 | Odds are the squared size of an amplitude (the Born rule). | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The Born rule, a starting postulate. |
| Q4 | Amplitudes need complex numbers; real ones are not enough. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Amplitudes are complex by construction. |
| Q5 | Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Quantum mechanics gives Tsirelson's 2√2 and the no-signalling theorem. |
| Q6 | A measurement gives one definite result. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Collapse is a postulate; how one result comes about (the measurement problem) is open. |
| Q7 | Energy comes in quanta set by Planck's constant, and bound systems have discrete levels. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Quantized energy and discrete bound levels (hydrogen, from QED). |
| Q8 | The electron's magnetic moment is g/2 = 1.00115965218059(13). | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | QED predicts g/2 to about one part in 10¹² given α (Aoyama, Kinoshita, Nio 2019); the comparison leans on α from another measurement. |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Heisenberg's bound follows from the commutator. |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T1 | Time has a direction: we remember the past, not the future. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | The laws are time-symmetric (CPT); the arrow comes from a low-entropy start put in by hand. |
| T2 | The entropy of a closed system never falls (the second law). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Statistical mechanics gives it from a low-entropy start, which the theory doesn't explain. |
| T3 | Erasing a bit of information costs at least kT ln 2 of heat. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Landauer's bound from statistical mechanics. |
| T4 | Closed quantum systems lose no information: their evolution can be undone. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Quantum evolution is unitary, but Hawking evaporation in general relativity seems to lose information (the information paradox). |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From time symmetry (Noether); in an expanding universe a global energy isn't generally defined. |
| C2 | Momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From space symmetry (Noether). |
| C3 | Angular momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From rotation symmetry (Noether). |
| C4 | Electric charge is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From the U(1) gauge symmetry. |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Friedmann's expanding solutions; the rate is measured. |
| K2 | The expansion is speeding up. | ![](fit-adapted.svg) Adapted (forced fit) | Needs a cosmological constant chosen to match. |
| K3 | Space is filled with light from a hot, even early universe, the same in every direction to 1 part in 10⁵. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The hot Big Bang gives a blackbody afterglow; its temperature is measured. |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Big Bang nucleosynthesis gives about 25% helium. |
| K5 | Galaxies and clusters grew from small early ripples. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Needs dark matter and an early ripple spectrum (from inflation), both beyond the theory. |
| K6 | Space is close to flat on the largest scales. | ![](fit-adapted.svg) Adapted (forced fit) | Flatness is set by the starting conditions (the flatness problem); inflation, beyond the theory, would explain it. |

## The numbers nature picked

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | Electromagnetism's strength, the fine-structure constant α. | ![](fit-adapted.svg) Adapted (forced fit) | α is a measured input. |
| N2 | The proton is 1836.15267343 times as heavy as the electron. | ![](fit-adapted.svg) Adapted (forced fit) | The electron's mass is an input; the proton's comes from lattice QCD to about a per cent, given fitted inputs. |
| N3 | The muon is 206.7682830 times as heavy as the electron. | ![](fit-adapted.svg) Adapted (forced fit) | Both masses are inputs. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-adapted.svg) Adapted (forced fit) | G and the masses are inputs; why gravity is so weak (the hierarchy problem) is unexplained. |
| N5 | The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units. | ![](fit-adapted.svg) Adapted (forced fit) | An input; quantum field theory's naive estimate of the vacuum's energy is off by about 10¹²⁰. |
