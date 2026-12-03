# Reality Check: Maxwell's electromagnetism (1865)

**0 of 60 targets met.** A target counts only when the theory proves it in Lean (and any number it predicts lands in the measured range). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/Maxwell.lean).

Maxwell's equations with the Lorentz force: classical electricity, magnetism and light, without quanta. It explains the 1/r² force, light as an electromagnetic wave and the conservation of charge, and fails on the light from hot bodies. Sources: Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics; Rayleigh and Jeans on blackbody light.

![One square per target, coloured by how far the theory gets](reality-check.svg)

| How far | Targets |
|---|---|
| checked, not in Lean | 7 |
| partly shown | 3 |
| forced fit | 2 |
| not yet | 47 |
| ruled out as it stands | 1 |

## Matter and particles

| Id | What reality shows | How far | Where it stands |
|---|---|---|---|
| M1 | Some particles last indefinitely: the electron and the proton have never been seen to decay. | not yet | Says nothing about this. |
| M2 | Unstable particles decay at random, each kind with its own fixed half-life, so a sample falls off exponentially. | not yet | Says nothing about this. |
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | not yet | Says nothing about this. |
| M4 | Charge comes in whole steps of the electron's charge; quarks carry thirds and are never seen alone. | not yet | Says nothing about this. |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | not yet | Says nothing about this. |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | not yet | Says nothing about this. |
| M7 | Particles of one kind are exactly identical: swapping two changes nothing measurable. | not yet | Says nothing about this. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | not yet | Says nothing about this. |
| M9 | Matter comes in three copies (generations) that differ only in mass. | not yet | Says nothing about this. |
| M10 | Quarks are confined: they come in colourless threes and pairs, and pulling them apart makes new particles, not free quarks. | not yet | Says nothing about this. |
| M11 | Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the proton's charge radius is about 0.84 fm. | not yet | Says nothing about this. |
| M12 | The universe holds far more matter than antimatter. | not yet | Says nothing about this. |

## Forces

| Id | What reality shows | How far | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is a wave of the same field. | checked, not in Lean | Gauss's law gives the 1/r² force, and the equations have waves at c: light is electromagnetic. |
| F2 | The weak force acts only on left-handed matter (parity is broken). | not yet | Says nothing about this. |
| F3 | The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range. | not yet | Says nothing about this. |
| F4 | Forces are carried by whole-spin particles: the photon, the W and Z, and gluons. | not yet | The field is a classical wave, not particles. |
| F5 | Particles get their masses from a field whose quantum is a spin-0 boson. | not yet | Says nothing about this. |

## Gravity

| Id | What reality shows | How far | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | not yet | Says nothing about this. |
| G2 | Gravity pulls as 1/r² at long range, grows with mass and never cancels. | not yet | Says nothing about this. |
| G3 | Light grazing the Sun bends. | not yet | Says nothing about this. |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | not yet | Says nothing about this. |
| G5 | Clocks run slower lower down in a gravitational field. | not yet | Says nothing about this. |
| G6 | Orbiting pairs lose energy to gravitational waves, which travel at light speed with two polarizations. | not yet | Says nothing about this. |
| G7 | Black holes exist: they merge, ring down and cast shadows. | not yet | Says nothing about this. |
| G8 | A spinning mass drags the space round it. | not yet | Says nothing about this. |
| G9 | Galaxies spin faster at their edges than their visible matter explains. | not yet | Says nothing about this. |

## Light, the speed limit and moving frames

| Id | What reality shows | How far | Where it stands |
|---|---|---|---|
| L1 | There is one top speed, the same for every observer. | partly shown | The equations give one speed for light, c; Maxwell took it to hold in an ether's frame. |
| L2 | The laws are the same in every moving frame: there is no preferred frame. | partly shown | The equations turned out to be unchanged by Lorentz boosts (Lorentz, Poincaré), but Maxwell assumed an ether. |
| L3 | Space has three directions and time has one. | forced fit | Three space directions and one time are assumed. |
| L4 | Nothing outruns light, and causes come before their effects. | checked, not in Lean | Fields spread at c from their sources (retarded solutions). |
| L5 | Moving clocks run slow and moving rulers shorten. | not yet | Says nothing about this. |
| L6 | Two boosts in different directions leave a rotation (Thomas precession). | not yet | Says nothing about this. |

## Quantum behaviour

| Id | What reality shows | How far | Where it stands |
|---|---|---|---|
| Q1 | Order matters: measuring position then momentum is not the same as measuring them the other way round. | not yet | Says nothing about this. |
| Q2 | Single particles interfere with themselves, even sent one at a time. | partly shown | Waves interfere, but a classical wave can't explain single detected particles. |
| Q3 | Odds are the squared size of an amplitude (the Born rule). | not yet | Says nothing about this. |
| Q4 | Amplitudes need complex numbers; real ones are not enough. | not yet | Says nothing about this. |
| Q5 | Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal. | not yet | Says nothing about this. |
| Q6 | A measurement gives one definite result. | not yet | Says nothing about this. |
| Q7 | Energy comes in quanta set by Planck's constant, and bound systems have discrete levels. | ruled out as it stands | Classical fields share energy continuously, which gives infinite light from hot bodies (the ultraviolet catastrophe). |
| Q8 | The electron's magnetic moment is g/2 = 1.00115965218059(13). | not yet | Says nothing about this. |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | not yet | Says nothing about this. |

## Time, heat and information

| Id | What reality shows | How far | Where it stands |
|---|---|---|---|
| T1 | Time has a direction: we remember the past, not the future. | not yet | Says nothing about this. |
| T2 | The entropy of a closed system never falls (the second law). | not yet | Says nothing about this. |
| T3 | Erasing a bit of information costs at least kT ln 2 of heat. | not yet | Says nothing about this. |
| T4 | Closed quantum systems lose no information: their evolution can be undone. | checked, not in Lean | The equations run the same backwards. |

## What is conserved

| Id | What reality shows | How far | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | checked, not in Lean | Poynting's theorem: field energy is conserved. |
| C2 | Momentum is conserved. | checked, not in Lean | The field carries momentum; total momentum is conserved. |
| C3 | Angular momentum is conserved. | checked, not in Lean | The field carries angular momentum; the total is conserved. |
| C4 | Electric charge is conserved. | checked, not in Lean | Charge conservation follows from the equations. |

## The universe as a whole

| Id | What reality shows | How far | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster. | not yet | Says nothing about this. |
| K2 | The expansion is speeding up. | not yet | Says nothing about this. |
| K3 | Space is filled with light from a hot, even early universe, the same in every direction to 1 part in 10⁵. | not yet | Says nothing about this. |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | not yet | Says nothing about this. |
| K5 | Galaxies and clusters grew from small early ripples. | not yet | Says nothing about this. |
| K6 | Space is close to flat on the largest scales. | not yet | Says nothing about this. |

## The numbers nature picked

| Id | What reality shows | How far | Where it stands |
|---|---|---|---|
| N1 | Electromagnetism's strength, the fine-structure constant α. | forced fit | The charge is a measured input. |
| N2 | The proton is 1836.15267343 times as heavy as the electron. | not yet | Says nothing about this. |
| N3 | The muon is 206.7682830 times as heavy as the electron. | not yet | Says nothing about this. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | not yet | Says nothing about this. |
| N5 | The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units. | not yet | Says nothing about this. |
