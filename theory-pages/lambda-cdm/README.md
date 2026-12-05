# Reality Check: ΛCDM, the standard model of cosmology

**0 of 60 targets met (derived).** A target counts only when the theory proves it in Lean from its own starting points (and any number it predicts lands in the measured range). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/LambdaCDM.lean).

General relativity applied to an even, expanding universe of ordinary matter, light, cold dark matter and a cosmological constant, with six numbers fitted to the sky. It builds on general relativity and the Standard Model, so most of what it leans on is unproven here; its own results on the universe as a whole are derived in the literature, not in Lean. Sources: Planck 2018 results VI; Peebles, Principles of Physical Cosmology (1993); Dodelson, Modern Cosmology (2003); Weinberg, Cosmology (2008).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-partlyDerived.svg) | **Partly derived** | 6 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 4 checked, not in Lean, 2 partly shown |
| ![](fit-adapted.svg) | **Adapted** | 7 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 7 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 20 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 20 borrowed from another theory |
| ![](fit-ruledOut.svg) | **Ruled out** | 0 | the theory as it stands predicts something else |  |
| ![](fit-notYet.svg) | **Not yet** | 27 | nothing yet | 27 not yet |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Some particles last indefinitely: the electron and the proton have never been seen to decay. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes the Standard Model's particle physics as given. |
| M2 | Unstable particles decay at random, each kind with its own fixed half-life, so a sample falls off exponentially. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes the Standard Model's particle physics as given. |
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes the Standard Model's particle physics as given. |
| M4 | Charge comes in whole steps of the electron's charge; quarks carry thirds and are never seen alone. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M7 | Particles of one kind are exactly identical: swapping two changes nothing measurable. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes the Standard Model's particle physics as given. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M9 | Matter comes in three copies (generations) that differ only in mass. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M10 | Quarks are confined: they come in colourless threes and pairs, and pulling them apart makes new particles, not free quarks. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M11 | Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the proton's charge radius is about 0.84 fm. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M12 | The universe holds far more matter than antimatter. | ![](fit-adapted.svg) Adapted (forced fit) | The baryon-to-photon ratio is one of its six fitted numbers: about 612 per 10¹² photons. Originally from Planck Collaboration, 2018 results VI: cosmological parameters (2020). Predicts 612 baryons per 10¹² photons (measured range 604 to 620). |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is a wave of the same field. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes the Standard Model's particle physics as given. |
| F2 | The weak force acts only on left-handed matter (parity is broken). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F3 | The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F4 | Forces are carried by whole-spin particles: the photon, the W and Z, and gluons. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| F5 | Particles get their masses from a field whose quantum is a spin-0 boson. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |
| G2 | Gravity pulls as 1/r² at long range, grows with mass and never cancels. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |
| G3 | Light grazing the Sun bends. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |
| G6 | Orbiting pairs lose energy to gravitational waves, which travel at light speed with two polarizations. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |
| G7 | Black holes exist: they merge, ring down and cast shadows, and a merger never shrinks the horizon. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |
| G8 | A spinning mass drags the space round it. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |
| G9 | Galaxies spin faster at their edges than their visible matter explains. | ![](fit-adapted.svg) Adapted (forced fit) | Each galaxy sits in a cold dark matter halo; simulations give the halo's shape, and its mass is fitted to the curve. Originally from Navarro, Frenk and White (1996); Begeman (1989). |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | There is one top speed, the same for every observer. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |
| L2 | The laws are the same in every moving frame: there is no preferred frame. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |
| L3 | Space has three directions and time has one. | ![](fit-adapted.svg) Adapted (forced fit) | Three space directions and one time are assumed. |
| L4 | Nothing outruns light, and causes come before their effects. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |
| L5 | Moving clocks run slow and moving rulers shorten. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |
| L6 | Two boosts in different directions leave a rotation (Thomas precession). | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes general relativity as given. Originally from Einstein (1915). |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Order matters: measuring position then momentum is not the same as measuring them the other way round. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q2 | Single particles interfere with themselves, even sent one at a time. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q3 | Odds are the squared size of an amplitude (the Born rule). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q4 | Amplitudes need complex numbers; real ones are not enough. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q5 | Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q6 | A measurement gives one definite result. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q7 | Energy comes in quanta set by Planck's constant, and bound systems have discrete levels. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes the Standard Model's particle physics as given. |
| Q8 | The electron's magnetic moment is g/2 = 1.00115965218059(13). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T1 | Time has a direction: we remember the past, not the future. | ![](fit-adapted.svg) Adapted (forced fit) | The smooth, low-entropy start is assumed, not explained. Originally from Penrose (1979). |
| T2 | The entropy of a closed system never falls (the second law). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Entropy rises from the assumed smooth start as structure forms. Originally from Penrose (1979). |
| T3 | Erasing a bit of information costs at least kT ln 2 of heat. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| T4 | Closed quantum systems lose no information: their evolution can be undone. | ![](fit-notYet.svg) Not yet | Says nothing about this. |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Energy is conserved locally; no total energy is defined for the expanding universe. Originally from Peebles, Principles of Physical Cosmology (1993). |
| C2 | Momentum is conserved. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| C3 | Angular momentum is conserved. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| C4 | Electric charge is conserved. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Takes the Standard Model's particle physics as given. |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Friedmann's equations with its contents give the expansion; the rate today is fitted, and the two ways of measuring it disagree. Originally from Friedmann (1922); Planck Collaboration, 2018 results VI: cosmological parameters (2020); Riess et al. (2022). |
| K2 | The expansion is speeding up. | ![](fit-adapted.svg) Adapted (forced fit) | The cosmological constant is fitted to make it so. Originally from Riess et al. (1998); Perlmutter et al. (1999). |
| K3 | Space is filled with light from a hot, even early universe, the same in every direction to 1 part in 10⁵. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | A hot early universe leaves blackbody light, even to a part in 10⁵; its temperature today is measured, not predicted. Originally from Alpher and Herman (1948); Fixsen (2009). |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Given the baryon density, standard nucleosynthesis gives 24.7% helium by mass. Originally from Cyburt, Fields, Olive and Yeh (2016). Predicts 2470 parts in 10⁴ by mass (measured range 2390 to 2510). |
| K5 | Galaxies and clusters grew from small early ripples. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | In the matter era ripples grow in step with the scale factor (linear theory, then simulations); the starting ripples' size and tilt are fitted. Originally from Peebles (1980); Dodelson, Modern Cosmology (2003). |
| K6 | Space is close to flat on the largest scales. | ![](fit-adapted.svg) Adapted (forced fit) | Flat space is assumed in the six-parameter model; inflation, outside it, is the usual reason given. Originally from Guth (1981); Planck Collaboration, 2018 results VI: cosmological parameters (2020). Predicts 0 parts in 10⁴ (measured range -40 to 45). |

## The numbers nature picked

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | Electromagnetism's strength, the fine-structure constant α. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N2 | The proton is 1836.15267343 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N3 | The muon is 206.7682830 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| N5 | The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units. | ![](fit-adapted.svg) Adapted (forced fit) | The cosmological constant is fitted: about 2.9 × 10⁻¹²² in Planck units. Originally from Planck Collaboration, 2018 results VI: cosmological parameters (2020). Predicts 290 units of 10⁻¹²⁴ (measured range 200 to 400). |
