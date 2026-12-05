# Reality Check: Special relativity with Maxwell's electromagnetism (1905)

**4 of 60 targets met (derived).** A target counts only when the theory proves it in Lean from its own starting points (and any number it predicts lands in the measured range). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/SpecialRelativity.lean).

Einstein's special relativity with Maxwell's electromagnetism, as in On the Electrodynamics of Moving Bodies (1905): one top speed, no preferred frame, slowed clocks and shortened rulers. It has no gravity and no quanta. Sources: Einstein (1905); Thomas (1926); Bailey et al. (1977) on muon time dilation; Jackson, Classical Electrodynamics.

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 4 | fully proved in Lean from the theory's own starting points; the only label that counts | 4 proved in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 8 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 7 checked, not in Lean, 1 partly shown |
| ![](fit-adapted.svg) | **Adapted** | 2 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 2 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 0 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 1 | the theory as it stands predicts something else | 1 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 45 | nothing yet | 45 not yet |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Some particles last indefinitely: the electron and the proton have never been seen to decay. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M2 | Unstable particles decay at random, each kind with its own fixed half-life, so a sample falls off exponentially. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M4 | Charge comes in whole steps of the electron's charge; quarks carry thirds and are never seen alone. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M7 | Particles of one kind are exactly identical: swapping two changes nothing measurable. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M9 | Matter comes in three copies (generations) that differ only in mass. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M10 | Quarks are confined: they come in colourless threes and pairs, and pulling them apart makes new particles, not free quarks. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M11 | Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the proton's charge radius is about 0.84 fm. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M12 | The universe holds far more matter than antimatter. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is a wave of the same field. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From Maxwell's equations, now consistent with relativity. |
| F2 | The weak force acts only on left-handed matter (parity is broken). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F3 | The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F4 | Forces are carried by whole-spin particles: the photon, the W and Z, and gluons. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F5 | Particles get their masses from a field whose quantum is a spin-0 boson. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| G2 | Gravity pulls as 1/r² at long range, grows with mass and never cancels. | ![](fit-notYet.svg) Not yet | No gravity. |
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
| L1 | There is one top speed, the same for every observer. | ![](fit-derived.svg) **Derived** (met) | A starting postulate; on a line it follows in Lean from composing Doppler factors (Bondi's k-calculus). Lean: `RealityCheck.Lorentz.l1`. |
| L2 | The laws are the same in every moving frame: there is no preferred frame. | ![](fit-derived.svg) **Derived** (met) | A starting postulate. Proved on a line for histories that are forward displacements: a boost keeps the light cone and the interval. Fields and particles with richer histories would need their own proof. Lean: `RealityCheck.Lorentz.l2`, `RealityCheck.Lorentz.boost_keeps_interval`. |
| L3 | Space has three directions and time has one. | ![](fit-adapted.svg) Adapted (forced fit) | Three space directions and one time are assumed. |
| L4 | Nothing outruns light, and causes come before their effects. | ![](fit-derived.svg) **Derived** (met) | Nothing travels faster than light, so causes come first in every frame; an influence is a displacement inside or on the forward light cone (proved on a line). Lean: `RealityCheck.Lorentz.l4`. |
| L5 | Moving clocks run slow and moving rulers shorten. | ![](fit-derived.svg) **Derived** (met) | Time dilation, proved on a line (rate 2D/(D² + 1)); matched by muon lifetimes (Bailey et al. 1977). Lean: `RealityCheck.Lorentz.l5`. |
| L6 | Two boosts in different directions leave a rotation (Thomas precession). | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Thomas precession (1926) follows from composing boosts. |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Order matters: measuring position then momentum is not the same as measuring them the other way round. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q2 | Single particles interfere with themselves, even sent one at a time. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Waves interfere, but a classical wave can't explain single detected particles. |
| Q3 | Odds are the squared size of an amplitude (the Born rule). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q4 | Amplitudes need complex numbers; real ones are not enough. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q5 | Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q6 | A measurement gives one definite result. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q7 | Energy comes in quanta set by Planck's constant, and bound systems have discrete levels. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Classical fields still give infinite light from hot bodies. |
| Q8 | The electron's magnetic moment is g/2 = 1.00115965218059(13). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T1 | Time has a direction: we remember the past, not the future. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| T2 | The entropy of a closed system never falls (the second law). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| T3 | Erasing a bit of information costs at least kT ln 2 of heat. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| T4 | Closed quantum systems lose no information: their evolution can be undone. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The equations run the same backwards. |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Energy, including rest energy E = mc², is conserved. |
| C2 | Momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Relativistic momentum is conserved. |
| C3 | Angular momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Angular momentum is conserved. |
| C4 | Electric charge is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From Maxwell's equations. |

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
| N1 | Electromagnetism's strength, the fine-structure constant α. | ![](fit-adapted.svg) Adapted (forced fit) | The charge is a measured input. |
| N2 | The proton is 1836.15267343 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N3 | The muon is 206.7682830 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N5 | The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
