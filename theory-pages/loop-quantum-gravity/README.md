# Reality Check: Loop quantum gravity

**0 of 60 targets met (derived).** A target counts only when the theory proves it in Lean from its own starting points (and any number it predicts lands in the measured range). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/LoopQuantumGravity.lean).

Loop quantum gravity: general relativity quantized without a background, giving discrete areas and volumes, with matter taken from the Standard Model. Recovering smooth general relativity at large scales is not fully shown. Sources: Rovelli and Vidotto, Covariant Loop Quantum Gravity (2014); Ashtekar and Lewandowski (2004).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-partlyDerived.svg) | **Partly derived** | 28 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 8 checked, not in Lean, 20 partly shown |
| ![](fit-adapted.svg) | **Adapted** | 4 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 4 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 24 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 24 borrowed from another theory |
| ![](fit-ruledOut.svg) | **Ruled out** | 0 | the theory as it stands predicts something else |  |
| ![](fit-notYet.svg) | **Not yet** | 4 | nothing yet | 4 not yet |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Some particles last indefinitely: the electron and the proton have never been seen to decay. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Matter is taken from the Standard Model. |
| M2 | Unstable particles decay at random, each kind with its own fixed half-life, so a sample falls off exponentially. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Matter is taken from the Standard Model. |
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Matter is taken from the Standard Model. |
| M4 | Charge comes in whole steps of the electron's charge; quarks carry thirds and are never seen alone. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Matter is taken from the Standard Model. |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Matter is taken from the Standard Model. |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Matter is taken from the Standard Model. |
| M7 | Particles of one kind are exactly identical: swapping two changes nothing measurable. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Matter is taken from the Standard Model. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Matter is taken from the Standard Model. |
| M9 | Matter comes in three copies (generations) that differ only in mass. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Matter is taken from the Standard Model. |
| M10 | Quarks are confined: they come in colourless threes and pairs, and pulling them apart makes new particles, not free quarks. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Matter is taken from the Standard Model. |
| M11 | Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the proton's charge radius is about 0.84 fm. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Matter is taken from the Standard Model. |
| M12 | The universe holds far more matter than antimatter. | ![](fit-notYet.svg) Not yet | Nothing specific. |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is a wave of the same field. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Forces other than gravity are taken from the Standard Model. |
| F2 | The weak force acts only on left-handed matter (parity is broken). | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Forces other than gravity are taken from the Standard Model. |
| F3 | The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Forces other than gravity are taken from the Standard Model. |
| F4 | Forces are carried by whole-spin particles: the photon, the W and Z, and gluons. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Forces other than gravity are taken from the Standard Model. |
| F5 | Particles get their masses from a field whose quantum is a spin-0 boson. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Forces other than gravity are taken from the Standard Model. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Built from general relativity; recovering it at large scales is not fully shown. |
| G2 | Gravity pulls as 1/r² at long range, grows with mass and never cancels. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G3 | Light grazing the Sun bends. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G6 | Orbiting pairs lose energy to gravitational waves, which travel at light speed with two polarizations. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Gravitons on a flat background in spin-foam calculations; not fully shown. |
| G7 | Black holes exist: they merge, ring down and cast shadows, and a merger never shrinks the horizon. | ![](fit-adapted.svg) Adapted (forced fit) | Black-hole entropy matches Bekenstein–Hawking once the Barbero–Immirzi parameter is chosen to match. |
| G8 | A spinning mass drags the space round it. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G9 | Galaxies spin faster at their edges than their visible matter explains. | ![](fit-notYet.svg) Not yet | Nothing specific. |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | There is one top speed, the same for every observer. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Whether discrete space keeps exact Lorentz invariance is debated. |
| L2 | The laws are the same in every moving frame: there is no preferred frame. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Whether discrete space keeps exact Lorentz invariance is debated. |
| L3 | Space has three directions and time has one. | ![](fit-adapted.svg) Adapted (forced fit) | Starts from three space dimensions and one time. |
| L4 | Nothing outruns light, and causes come before their effects. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Causal structure in spin foams is studied, not settled. |
| L5 | Moving clocks run slow and moving rulers shorten. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit. |
| L6 | Two boosts in different directions leave a rotation (Thomas precession). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit. |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Order matters: measuring position then momentum is not the same as measuring them the other way round. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory: inherits quantum mechanics' rules. |
| Q2 | Single particles interfere with themselves, even sent one at a time. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory. |
| Q3 | Odds are the squared size of an amplitude (the Born rule). | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory: the Born rule is a starting postulate. |
| Q4 | Amplitudes need complex numbers; real ones are not enough. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory. |
| Q5 | Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory. |
| Q6 | A measurement gives one definite result. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Inherits the measurement problem. |
| Q7 | Energy comes in quanta set by Planck's constant, and bound systems have discrete levels. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory; areas and volumes come in discrete steps too. |
| Q8 | The electron's magnetic moment is g/2 = 1.00115965218059(13). | ![](fit-unproven.svg) Unproven (borrowed from another theory) | From QED, taken from the Standard Model. |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A quantum theory. |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T1 | Time has a direction: we remember the past, not the future. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | No arrow from the dynamics; the problem of time is open. |
| T2 | The entropy of a closed system never falls (the second law). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | From statistical mechanics with a low-entropy start. |
| T3 | Erasing a bit of information costs at least kT ln 2 of heat. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | From statistical mechanics, not from the theory. |
| T4 | Closed quantum systems lose no information: their evolution can be undone. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Unitarity is expected; black-hole evaporation in the theory is not settled. |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | With no background time, energy is tied to a constraint; global energy is subtle (the problem of time). |
| C2 | Momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Recovered only in the large-scale limit. |
| C3 | Angular momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Recovered only in the large-scale limit. |
| C4 | Electric charge is conserved. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | From the Standard Model's gauge symmetry. |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Loop quantum cosmology expands, after a bounce in place of the Big Bang. |
| K2 | The expansion is speeding up. | ![](fit-adapted.svg) Adapted (forced fit) | Needs a cosmological constant chosen to match. |
| K3 | Space is filled with light from a hot, even early universe, the same in every direction to 1 part in 10⁵. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Needs the hot Big Bang with Standard Model matter. |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Needs Standard Model nuclear physics. |
| K5 | Galaxies and clusters grew from small early ripples. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Loop quantum cosmology computes early ripples; not settled against data. |
| K6 | Space is close to flat on the largest scales. | ![](fit-notYet.svg) Not yet | Nothing specific. |

## The numbers nature picked

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | Electromagnetism's strength, the fine-structure constant α. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Taken from the Standard Model, which fits it. |
| N2 | The proton is 1836.15267343 times as heavy as the electron. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Taken from the Standard Model, which fits it. |
| N3 | The muon is 206.7682830 times as heavy as the electron. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Taken from the Standard Model, which fits it. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Not explained. |
| N5 | The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units. | ![](fit-adapted.svg) Adapted (forced fit) | A parameter chosen to match. |
