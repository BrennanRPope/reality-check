# Reality Check: String theory

**0 of 60 targets met (derived).** A target counts only when the theory proves it in Lean from its own starting points (and any number it predicts lands in the measured range). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/StringTheory.lean).

Superstring theory and its low-energy limits. It gives general relativity and gauge forces at low energy and is a quantum theory throughout; which particles and numbers come out depends on how six extra dimensions are folded, and no folding is known that gives exactly the Standard Model. Sources: Polchinski, String Theory (1998); Ibáñez and Uranga, String Theory and Particle Physics (2012).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-partlyDerived.svg) | **Partly derived** | 43 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 34 checked, not in Lean, 9 partly shown |
| ![](fit-adapted.svg) | **Adapted** | 4 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 4 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 2 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 2 borrowed from another theory |
| ![](fit-ruledOut.svg) | **Ruled out** | 0 | the theory as it stands predicts something else |  |
| ![](fit-notYet.svg) | **Not yet** | 11 | nothing yet | 11 not yet |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Some particles last indefinitely: the electron and the proton have never been seen to decay. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Proton stability depends on the folding chosen. |
| M2 | Unstable particles decay at random, each kind with its own fixed half-life, so a sample falls off exponentially. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Decay follows once a particle content is fixed; none matches the Standard Model exactly. |
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Each string vibration is one kind of particle, identical every time; the masses depend on the folding. |
| M4 | Charge comes in whole steps of the electron's charge; quarks carry thirds and are never seen alone. | ![](fit-adapted.svg) Adapted (forced fit) | Whole and fractional charges arise in some foldings, chosen to match. |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Spinors are in the superstring's spectrum. |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Inherits spin-statistics from its quantum field theory limit. |
| M7 | Particles of one kind are exactly identical: swapping two changes nothing measurable. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | String states of one kind are identical. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Inherits antiparticles and annihilation from its quantum field theory limit. |
| M9 | Matter comes in three copies (generations) that differ only in mass. | ![](fit-adapted.svg) Adapted (forced fit) | Generations count half the folding's Euler number; a folding giving three is chosen. |
| M10 | Quarks are confined: they come in colourless threes and pairs, and pulling them apart makes new particles, not free quarks. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Gauge theories confine in some setups (gauge–gravity duality); not shown for the Standard Model's QCD. |
| M11 | Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the proton's charge radius is about 0.84 fm. | ![](fit-notYet.svg) Not yet | Nothing specific. |
| M12 | The universe holds far more matter than antimatter. | ![](fit-notYet.svg) Not yet | Nothing specific. |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is a wave of the same field. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Gauge fields such as electromagnetism are in the spectrum. |
| F2 | The weak force acts only on left-handed matter (parity is broken). | ![](fit-adapted.svg) Adapted (forced fit) | Chiral matter arises in some foldings, chosen to match. |
| F3 | The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Strong-force-like gauge theories arise; not the Standard Model's exactly. |
| F4 | Forces are carried by whole-spin particles: the photon, the W and Z, and gluons. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Gauge bosons are spin-1 string states. |
| F5 | Particles get their masses from a field whose quantum is a spin-0 boson. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Higgs-like fields arise in some foldings. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The graviton is a string state; general relativity is the low-energy limit (beta functions). |
| G2 | Gravity pulls as 1/r² at long range, grows with mass and never cancels. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | General relativity's limit gives Newton's pull. |
| G3 | Light grazing the Sun bends. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Through general relativity's limit. Predicts 1751200 microarcseconds (measured range 1750800 to 1751500). |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Through general relativity's limit. Predicts 4298 hundredths of an arcsecond per century (measured range 4290 to 4306). |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Through general relativity's limit. |
| G6 | Orbiting pairs lose energy to gravitational waves, which travel at light speed with two polarizations. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Through general relativity's limit. |
| G7 | Black holes exist: they merge, ring down and cast shadows, and a merger never shrinks the horizon. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Through general relativity's limit; black-hole entropy counted for some black holes (Strominger and Vafa). |
| G8 | A spinning mass drags the space round it. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Through general relativity's limit. |
| G9 | Galaxies spin faster at their edges than their visible matter explains. | ![](fit-notYet.svg) Not yet | Offers dark matter candidates; nothing derived. |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | There is one top speed, the same for every observer. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Lorentz invariant by construction. |
| L2 | The laws are the same in every moving frame: there is no preferred frame. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Lorentz invariant by construction. |
| L3 | Space has three directions and time has one. | ![](fit-adapted.svg) Adapted (forced fit) | Needs ten dimensions; six are folded away, by choice, to leave three and one. |
| L4 | Nothing outruns light, and causes come before their effects. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Causal in the limits studied. |
| L5 | Moving clocks run slow and moving rulers shorten. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Lorentz invariant by construction. |
| L6 | Two boosts in different directions leave a rotation (Thomas precession). | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Lorentz invariant by construction. |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Order matters: measuring position then momentum is not the same as measuring them the other way round. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory: inherits quantum mechanics' rules. |
| Q2 | Single particles interfere with themselves, even sent one at a time. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory. |
| Q3 | Odds are the squared size of an amplitude (the Born rule). | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory: the Born rule is a starting postulate. |
| Q4 | Amplitudes need complex numbers; real ones are not enough. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory. |
| Q5 | Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory. |
| Q6 | A measurement gives one definite result. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Inherits the measurement problem. |
| Q7 | Energy comes in quanta set by Planck's constant, and bound systems have discrete levels. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory. |
| Q8 | The electron's magnetic moment is g/2 = 1.00115965218059(13). | ![](fit-notYet.svg) Not yet | No Standard Model is recovered to compute it from. |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory. |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T1 | Time has a direction: we remember the past, not the future. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | No arrow from the dynamics; from starting conditions. |
| T2 | The entropy of a closed system never falls (the second law). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | From statistical mechanics with a low-entropy start. |
| T3 | Erasing a bit of information costs at least kT ln 2 of heat. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Landauer's bound from statistical mechanics. |
| T4 | Closed quantum systems lose no information: their evolution can be undone. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Gauge–gravity duality keeps evolution unitary, including black holes. |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From symmetry (Noether), as in its limits. |
| C2 | Momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From symmetry (Noether). |
| C3 | Angular momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From symmetry (Noether). |
| C4 | Electric charge is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From gauge symmetry. |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Through general relativity's expanding solutions. |
| K2 | The expansion is speeding up. | ![](fit-notYet.svg) Not yet | Whether string theory has stable accelerating (de Sitter) solutions is disputed. |
| K3 | Space is filled with light from a hot, even early universe, the same in every direction to 1 part in 10⁵. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Needs the hot Big Bang with Standard Model matter. |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Needs Standard Model nuclear physics. |
| K5 | Galaxies and clusters grew from small early ripples. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Inflation models exist in string theory; none settled. |
| K6 | Space is close to flat on the largest scales. | ![](fit-notYet.svg) Not yet | Nothing specific. |

## The numbers nature picked

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | Electromagnetism's strength, the fine-structure constant α. | ![](fit-notYet.svg) Not yet | Depends on the folding; no unique value. |
| N2 | The proton is 1836.15267343 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Depends on the folding; no unique value. |
| N3 | The muon is 206.7682830 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Depends on the folding; no unique value. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Not explained. |
| N5 | The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units. | ![](fit-notYet.svg) Not yet | The landscape of foldings allows many values; no prediction. |
