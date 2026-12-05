# Reality Check: General relativity (1915)

**0 of 60 targets met (derived).** A target counts only when the theory proves it in Lean from its own starting points (and any number it predicts lands in the measured range). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/GeneralRelativity.lean).

Einstein's theory of gravity on its own: curved spacetime, with matter put in by hand and no quanta. Its classic predictions are derived in the literature but need differential geometry, which core Lean lacks, so nothing is proved in Lean here. Sources: Einstein (1915, 1916); Misner, Thorne and Wheeler, Gravitation (1973); Wald, General Relativity (1984); Will, Living Reviews in Relativity (2014).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-partlyDerived.svg) | **Partly derived** | 20 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 13 checked, not in Lean, 7 partly shown |
| ![](fit-adapted.svg) | **Adapted** | 5 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 5 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 4 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 4 borrowed from another theory |
| ![](fit-ruledOut.svg) | **Ruled out** | 1 | the theory as it stands predicts something else | 1 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 30 | nothing yet | 30 not yet |

## Matter and particles

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| M1 | Some particles last indefinitely: the electron and the proton have never been seen to decay. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M2 | Unstable particles decay at random, each kind with its own fixed half-life, so a sample falls off exponentially. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M4 | Charge comes in whole steps of the electron's charge; quarks carry thirds and are never seen alone. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M7 | Particles of one kind are exactly identical: swapping two changes nothing measurable. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M9 | Matter comes in three copies (generations) that differ only in mass. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M10 | Quarks are confined: they come in colourless threes and pairs, and pulling them apart makes new particles, not free quarks. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M11 | Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the proton's charge radius is about 0.84 fm. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| M12 | The universe holds far more matter than antimatter. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |

## Forces

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is a wave of the same field. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Maxwell's field is added as matter (the Einstein–Maxwell equations); the force itself is not explained. Originally from Reissner (1916); Wald, General Relativity (1984). |
| F2 | The weak force acts only on left-handed matter (parity is broken). | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| F3 | The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| F4 | Forces are carried by whole-spin particles: the photon, the W and Z, and gluons. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| F5 | Particles get their masses from a field whose quantum is a spin-0 boson. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |

## Gravity

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The equivalence principle is the starting postulate, and free bodies follow geodesics whatever they are made of. Originally from Einstein (1907, 1915); Will, Living Reviews in Relativity (2014). |
| G2 | Gravity pulls as 1/r² at long range, grows with mass and never cancels. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Newton's 1/r² pull is the weak-field, slow-motion limit; G is a measured input. Originally from Einstein (1915); Misner, Thorne and Wheeler, Gravitation (1973), ch. 18. |
| G3 | Light grazing the Sun bends. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | 1.7512 arcseconds at the limb, twice Newton's value. Originally from Einstein (1915); Dyson, Eddington and Davidson (1920). Predicts 1751200 microarcseconds (measured range 1750800 to 1751500). |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | 42.98 arcseconds a century. Originally from Einstein (1915). Predicts 4298 hundredths of an arcsecond per century (measured range 4290 to 4306). |
| G5 | Clocks run slower lower down in a gravitational field. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Gravitational redshift, from the equivalence principle. Originally from Einstein (1911); Pound and Rebka (1960). |
| G6 | Orbiting pairs lose energy to gravitational waves, which travel at light speed with two polarizations. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Linearized waves travel at c with two polarizations, and the quadrupole formula gives the binary pulsar's decay. Originally from Einstein (1916, 1918); Peters and Mathews (1963); Weisberg and Huang (2016). |
| G7 | Black holes exist: they merge, ring down and cast shadows, and a merger never shrinks the horizon. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | The Schwarzschild and Kerr solutions; Hawking's area theorem; numerical relativity matches merger signals. Originally from Schwarzschild (1916); Kerr (1963); Hawking (1971). |
| G8 | A spinning mass drags the space round it. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | 39.2 milliarcseconds a year for Gravity Probe B's orbit. Originally from Lense and Thirring (1918); Schiff (1960); Everitt et al. (2011). Predicts 392 tenths of a milliarcsecond per year (measured range 228 to 516). |
| G9 | Galaxies spin faster at their edges than their visible matter explains. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | With only the visible mass, it predicts speeds that fall off far out; matching the curve needs unseen matter put in. Originally from Begeman (1989). |

## Light, the speed limit and moving frames

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| L1 | There is one top speed, the same for every observer. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Locally, yes. In a small enough region spacetime is flat and special relativity holds, which is where the special relativity sheet's Lean proofs apply; this sheet builds no curved-spacetime pieces in Lean (that needs differential geometry, not in core Lean), so it claims none of them. Originally from Einstein (1905, 1915). |
| L2 | The laws are the same in every moving frame: there is no preferred frame. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Local Lorentz invariance is built in; in a small enough region spacetime is flat and special relativity holds, which is where the special relativity sheet's Lean proofs apply; this sheet builds no curved-spacetime pieces in Lean (that needs differential geometry, not in core Lean), so it claims none of them. Originally from Misner, Thorne and Wheeler, Gravitation (1973). |
| L3 | Space has three directions and time has one. | ![](fit-adapted.svg) Adapted (forced fit) | A four-dimensional spacetime of signature (3, 1) is assumed. |
| L4 | Nothing outruns light, and causes come before their effects. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Signals stay inside light cones, but some exact solutions have closed timelike curves, and only an added condition (chronology protection) rules them out. Originally from Gödel (1949); Hawking (1992). |
| L5 | Moving clocks run slow and moving rulers shorten. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Holds in every local frame, as in special relativity; not proved on this sheet. Originally from Misner, Thorne and Wheeler, Gravitation (1973). |
| L6 | Two boosts in different directions leave a rotation (Thomas precession). | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Holds locally as in special relativity; in curved spacetime it adds geodetic precession. Originally from de Sitter (1916); Thomas (1926). |

## Quantum behaviour

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| Q1 | Order matters: measuring position then momentum is not the same as measuring them the other way round. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q2 | Single particles interfere with themselves, even sent one at a time. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q3 | Odds are the squared size of an amplitude (the Born rule). | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q4 | Amplitudes need complex numbers; real ones are not enough. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q5 | Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q6 | A measurement gives one definite result. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q7 | Energy comes in quanta set by Planck's constant, and bound systems have discrete levels. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q8 | The electron's magnetic moment is g/2 = 1.00115965218059(13). | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |

## Time, heat and information

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| T1 | Time has a direction: we remember the past, not the future. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| T2 | The entropy of a closed system never falls (the second law). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | A black hole's horizon area never shrinks, which behaves like an entropy; ordinary entropy is outside the theory. Originally from Hawking (1971); Bekenstein (1973). |
| T3 | Erasing a bit of information costs at least kT ln 2 of heat. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| T4 | Closed quantum systems lose no information: their evolution can be undone. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Initial data fix the evolution both ways where the solution stays regular, but singularities cut it off. Originally from Choquet-Bruhat (1952); Penrose (1965). |

## What is conserved

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| C1 | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Energy is conserved locally (the stress tensor has no divergence), and in total for an isolated system; in an expanding universe no total energy is defined. Originally from Arnowitt, Deser and Misner (1962); Noether (1918). |
| C2 | Momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Conserved locally, and in total for an isolated system. Originally from Arnowitt, Deser and Misner (1962). |
| C3 | Angular momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Conserved locally, and in total for an isolated system. Originally from Arnowitt, Deser and Misner (1962). |
| C4 | Electric charge is conserved. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Comes from Maxwell's equations, added as matter. |

## The universe as a whole

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster. | ![](fit-partlyDerived.svg) Partly derived (checked, not in Lean) | Friedmann's and Lemaître's expanding solutions; the rate is measured, not predicted. Originally from Friedmann (1922); Lemaître (1927). |
| K2 | The expansion is speeding up. | ![](fit-adapted.svg) Adapted (forced fit) | Possible with a cosmological constant chosen to match. Originally from Einstein (1917); Riess et al. (1998). |
| K3 | Space is filled with light from a hot, even early universe, the same in every direction to 1 part in 10⁵. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | The expansion is its own; the hot gas and its blackbody light need thermal and atomic physics from outside. Originally from Alpher and Herman (1948). |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-unproven.svg) Unproven (borrowed from another theory) | Sets the expansion rate; the nuclear reactions come from outside. Originally from Alpher, Bethe and Gamow (1948). |
| K5 | Galaxies and clusters grew from small early ripples. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Small ripples in pressureless matter grow in step with the scale factor; the starting ripples and the dark matter are put in. Originally from Lifshitz (1946). |
| K6 | Space is close to flat on the largest scales. | ![](fit-adapted.svg) Adapted (forced fit) | Flatness is a choice of starting conditions. |

## The numbers nature picked

| Id | What reality shows | Label | Where it stands |
|---|---|---|---|
| N1 | Electromagnetism's strength, the fine-structure constant α. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| N2 | The proton is 1836.15267343 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| N3 | The muon is 206.7682830 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Says nothing about this: matter and quanta are outside the theory. |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-adapted.svg) Adapted (forced fit) | G is a measured input. |
| N5 | The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units. | ![](fit-adapted.svg) Adapted (forced fit) | The cosmological constant is a free number in the field equations. Originally from Einstein (1917). |
