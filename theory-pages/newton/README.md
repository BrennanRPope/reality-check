# Reality Check: Newton's mechanics and gravity (1687)

**2 of 60 targets met (derived).** A target counts only when the theory proves it in Lean from its own starting points (and any number it predicts lands in the measured range). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/Newton.lean).

Newton's three laws of motion and universal gravitation, in absolute space and time, as in the Principia (1687). It gets falling, orbits and the conservation laws right, and predicts something else for light bending, Mercury, clocks, top speed and anything quantum. Sources: Newton, Principia (1687); Soldner (1801) on light bending; Le Verrier (1859) on Mercury; Will, Living Reviews in Relativity (2014).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 2 | fully proved in Lean from the theory's own starting points; the only label that counts | 2 proved in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 8 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 5 checked, not in Lean, 3 partly shown |
| ![](fit-adapted.svg) | **Adapted** | 1 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 1 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 0 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 15 | the theory as it stands predicts something else | 15 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 34 | nothing yet | 34 not yet |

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
| F1 | Charges pull or push as 1/r², and light is a wave of the same field. | ![](fit-notYet.svg) Not yet | No electric force in Newton's theory; Coulomb's 1/r² law (1785) was added from outside. |
| F2 | The weak force acts only on left-handed matter (parity is broken). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F3 | The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F4 | Forces are carried by whole-spin particles: the photon, the W and Z, and gluons. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F5 | Particles get their masses from a field whose quantum is a spin-0 boson. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Gravitational and inertial mass are equal, so everything falls alike; Newton tested it with pendulums. |
| G2 | Gravity pulls as 1/r² at long range, grows with mass and never cancels. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The law of universal gravitation: always attractive, proportional to the masses, 1/r². |
| G3 | Light grazing the Sun bends. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Treating light as particles gives 0.875 arcseconds, half the measured value (Soldner 1801). Predicts 875000 microarcseconds (measured range 1750800 to 1751500). |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Newton's pull from the other planets leaves about 43 arcseconds a century unexplained (Le Verrier 1859). Predicts 0 hundredths of an arcsecond per century (measured range 4290 to 4306). |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Time is absolute, so clocks run alike at every height. |
| G6 | Orbiting pairs lose energy to gravitational waves, which travel at light speed with two polarizations. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Gravity acts instantly; there are no waves and orbits don't decay. |
| G7 | Black holes exist: they merge, ring down and cast shadows, and a merger never shrinks the horizon. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Michell (1783) and Laplace saw that a dense enough star could trap light; nothing on mergers, ringing or horizons. |
| G8 | A spinning mass drags the space round it. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | A spinning mass pulls exactly like a still one; no dragging. |
| G9 | Galaxies spin faster at their edges than their visible matter explains. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Visible matter gives orbital speeds that fall with distance. |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | There is one top speed, the same for every observer. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Speeds add without limit. |
| L2 | The laws are the same in every moving frame: there is no preferred frame. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Mechanics is the same in every uniformly moving frame (Galilean relativity), but light's speed changes from frame to frame. |
| L3 | Space has three directions and time has one. | ![](fit-adapted.svg) Adapted (forced fit) | Three space directions and absolute time are assumed. |
| L4 | Nothing outruns light, and causes come before their effects. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Gravity acts instantly at any distance. |
| L5 | Moving clocks run slow and moving rulers shorten. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Time and length are absolute. |
| L6 | Two boosts in different directions leave a rotation (Thomas precession). | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Galilean boosts combine into a boost with no rotation. |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Order matters: measuring position then momentum is not the same as measuring them the other way round. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Measurements don't disturb each other, so order doesn't matter. |
| Q2 | Single particles interfere with themselves, even sent one at a time. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Particles follow single paths and don't interfere. |
| Q3 | Odds are the squared size of an amplitude (the Born rule). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q4 | Amplitudes need complex numbers; real ones are not enough. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q5 | Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | A local classical theory stays within Bell's 2. |
| Q6 | A measurement gives one definite result. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Every measurement has a definite result by construction. |
| Q7 | Energy comes in quanta set by Planck's constant, and bound systems have discrete levels. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Energy varies continuously. |
| Q8 | The electron's magnetic moment is g/2 = 1.00115965218059(13). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Position and momentum can both be exact. |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T1 | Time has a direction: we remember the past, not the future. | ![](fit-notYet.svg) Not yet | The laws run the same backwards; no arrow. |
| T2 | The entropy of a closed system never falls (the second law). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| T3 | Erasing a bit of information costs at least kT ln 2 of heat. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| T4 | Closed quantum systems lose no information: their evolution can be undone. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Motion is deterministic and can be run backwards exactly. |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-derived.svg) **Derived** (met) | Energy is conserved for conservative forces (stated later, from Newton's laws). Proved for an elastic collision on a line, where energy passes between the two bodies. Lean: `RealityCheck.Collision.collide_energy`, `RealityCheck.Collision.c1`. |
| C2 | Momentum is conserved. | ![](fit-derived.svg) **Derived** (met) | From the third law. Proved for an elastic collision on a line, where momentum passes between the two bodies. Lean: `RealityCheck.Collision.collide_momentum`, `RealityCheck.Collision.c2`. |
| C3 | Angular momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | From central forces. |
| C4 | Electric charge is conserved. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| K2 | The expansion is speeding up. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| K3 | Space is filled with light from a hot, even early universe, the same in every direction to 1 part in 10⁵. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| K5 | Galaxies and clusters grew from small early ripples. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Jeans (1902) showed with Newtonian gravity that small lumps grow; the history of galaxies needs more. |
| K6 | Space is close to flat on the largest scales. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## The numbers nature picked

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | Electromagnetism's strength, the fine-structure constant α. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N2 | The proton is 1836.15267343 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N3 | The muon is 206.7682830 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N5 | The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
