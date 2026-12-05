# Reality Check: Standard Model + general relativity

**Met 0 of 56 across every domain · true but not yet in Lean 37 · inputs needed 4 · ruled out 2.**

- **Its domains:** Gravity; light and electromagnetism; quantum and atomic; particles and nuclei; heat and information; cosmology; spacetime and motion (7 of 7 domains). 56 of the 56 targets are in them.
- **Whole list: met 0 of 56 · true but not yet in Lean 37 · inputs needed 4 · ruled out 2.** This is the same sheet against every target, whatever it declares, so nothing is hidden.
- **Overlap tier: not asked (it does not claim to unify everything).**

Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. A theory is graded on the domains it claims to cover ([how domains work](https://github.com/BrennanRPope/reality-check/blob/main/docs/DOMAINS.md)). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/StandardModelGR.lean).

The Standard Model of particle physics with general relativity and Friedmann cosmology with a cosmological constant: today's mainstream physics. Derived and computed, often to many digits, on most targets, but nothing is proved in Lean. Inputs it does not explain (masses, α, three generations, the cosmological constant) are forced fits. Sources: the Particle Data Group's Review of Particle Physics; Weinberg, The Quantum Theory of Fields; Will, Living Reviews in Relativity (2014); Planck 2018.

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 37 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here | 37 in the literature, not yet in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 5 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 5 partly shown |
| ![](fit-input.svg) | **Input** | 4 | a measured constant the theory takes as given, not claimed as a prediction | 4 a measured input |
| ![](fit-adapted.svg) | **Adapted** | 7 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 7 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 1 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 1 unproven |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 2 | the theory gets it wrong: it predicts something outside what was measured | 2 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 0 | nothing yet |  |

## Domains

A theory is graded on the targets in the domains it declares. The count beside each domain is how many targets it holds (a target can sit in more than one), so a small declared domain shows as a small test.

| Domain | Targets in it | Declared by this theory | Met | Not yet in Lean | Ruled out |
|---|---|---|---|---|---|
| Gravity | 10 | **yes** | 0 | 7 | 1 |
| Light and electromagnetism | 5 | **yes** | 0 | 4 | 0 |
| Quantum and atomic | 15 | **yes** | 0 | 11 | 0 |
| Particles and nuclei | 20 | **yes** | 0 | 12 | 1 |
| Heat and information | 4 | **yes** | 0 | 2 | 0 |
| Cosmology | 9 | **yes** | 0 | 3 | 2 |
| Spacetime and motion | 9 | **yes** | 0 | 7 | 0 |

## Matter and particles

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| M1 | Particles and nuclei | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The electron is the lightest charged particle, so charge conservation keeps it; the proton is kept by baryon number, an accidental symmetry. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| M2 | Particles and nuclei, Quantum and atomic | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Decay rates are computed (the muon's from the Fermi constant, a fitted input); exponential decay is quantum mechanics' standard approximation. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). *Provisional target: The tolerance 1/20 is looser than every limit read from Norman et al. 1988, whose table has not been re-opened.* |
| M4 | Particles and nuclei | Every particle that exists alone carries a whole number of electron charges. | ![](fit-adapted.svg) Adapted (forced fit) | Hypercharges are chosen to match; anomaly cancellation ties them together (formalized in Physlib). Quarks never alone: see M10. |
| M5 | Quantum and atomic, Particles and nuclei | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Spin ½ comes from the Lorentz group's spinor representation (Dirac). Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| M6 | Quantum and atomic, Particles and nuclei | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The spin-statistics theorem, proved in axiomatic quantum field theory (Pauli; Streater and Wightman), not in Lean. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| M7 | Quantum and atomic, Particles and nuclei | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Particles are quanta of one field, so they are exactly identical. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| M8 | Particles and nuclei | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The CPT theorem gives every particle an antiparticle of equal mass; QED gives annihilation into light. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| M9 | Particles and nuclei | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-adapted.svg) Adapted (forced fit) | Three generations are put in by hand; nothing in the theory fixes the number. |
| M10 | Particles and nuclei | Quarks are never seen alone: everything that exists alone is colourless, and quarks carry thirds of the electron's charge. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Lattice QCD computations show confinement; a proof in the continuum is the open Yang–Mills mass-gap problem. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| M11 | Particles and nuclei, Quantum and atomic | The proton has a size: its charge radius is 0.841 fm. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | The electron is pointlike in the theory; lattice QCD gives the proton's radius to a few per cent. |
| M12 | Particles and nuclei, Cosmology | The universe holds far more matter than antimatter. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | The Standard Model's CP violation and electroweak transition give far too little matter excess; something beyond it is needed. |

## Forces

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| F1 | Light and electromagnetism | Charges pull or push as 1/r², and light is the wave of the same field: its speed is fixed by the electric and magnetic force constants. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | QED gives the Coulomb force and light as the same field's wave. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). *Provisional target: The 3 × 10⁻¹⁵ and the 10⁻⁴ come from sources not re-opened (Williams, Faller and Hill 1971; Rosa and Dorsey 1907).* |
| F2 | Particles and nuclei | The charged weak force tells left from right: it acts on left-handed particles and right-handed antiparticles only. | ![](fit-adapted.svg) Adapted (forced fit) | Only left-handed fields feel SU(2): chosen to match Wu's experiment, not derived. |
| F3 | Particles and nuclei | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Asymptotic freedom is computed (Gross, Wilczek, Politzer 1973); strong binding at long range from lattice QCD. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| F4 | Particles and nuclei | Forces are carried by whole-spin particles. Seen: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Gauge fields are spin 1 by construction of a gauge theory. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| F5 | Particles and nuclei | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The Higgs mechanism predicted the boson; its mass is fitted. Physlib proves facts about the Higgs potential's minimum. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |

## Gravity

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| G1 | Gravity | Everything falls the same way, whatever it is made of. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The equivalence principle, a starting postulate of general relativity. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| G2 | Gravity | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Newton's pull is general relativity's weak-field limit; G is a measured input. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). *Provisional target: The 1 part in 100 across the band is deliberately loose; the band tolerances (Adelberger et al. 2003) have not been re-opened.* |
| G3 | Gravity | Light passing the Sun bends, by twice what Newton's gravity would give a particle. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | 1.7512 arcseconds at the limb. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). Predicts 1751200 microarcseconds (measured range 1750750 to 1751450). |
| G4 | Gravity | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | 42.98 arcseconds a century. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). Predicts 4298 hundredths of an arcsecond per century (measured range 4290 to 4306). *Provisional target: The window 42.90 to 43.06 is an inherited round figure with no traced source for its width.* |
| G5 | Gravity | Clocks run slower lower down in a gravitational field. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Gravitational redshift. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| G6 | Gravity | Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of a spin-2 wave. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The quadrupole formula; waves at c with two polarizations. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| G7 | Gravity | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy casts a shadow of the predicted size. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Schwarzschild and Kerr solutions; numerical-relativity templates match LIGO and Virgo signals. The target can't be met yet: no window is set until the mass and distance of the black hole at our galaxy's centre are confirmed. *Provisional target: No window is set: Sgr A*'s mass and distance (GRAVITY) have not been re-opened. Until they are, this target has no Lean goal and can't be met by anyone.* |
| G8 | Gravity | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Frame dragging (Lense–Thirring), matched by Gravity Probe B. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| G9 | Gravity, Cosmology | The outer parts of galaxies turn faster than the pull of their visible matter gives under Newton's law. Whether unseen matter or a different law is the cause is open. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | With only Standard Model matter, general relativity predicts falling rotation curves; dark matter beyond the Standard Model is needed. |

## Light, the speed limit and moving frames

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| L1 | Spacetime and motion, Light and electromagnetism | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A starting postulate of relativity. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet: its source has not been re-opened, and a number that is not confirmed may not decide a score.* |
| L2 | Spacetime and motion | No experiment can tell a moving laboratory from one at rest. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A starting postulate of relativity. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| L3 | Spacetime and motion | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-adapted.svg) Adapted (forced fit) | Three space dimensions and one time are put in, not derived. |
| L4 | Spacetime and motion | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Microcausality: fields commute outside the light cone. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| L5 | Spacetime and motion | Moving clocks run slow. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Time dilation and length contraction follow from Lorentz transformations. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |

## Quantum behaviour

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| Q1 | Quantum and atomic | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Non-commuting operators, a starting rule of quantum mechanics. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| Q2 | Quantum and atomic | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Superposition of amplitudes. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| Q3 | Quantum and atomic | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The Born rule, a starting postulate. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| Q5 | Quantum and atomic | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Quantum mechanics gives Tsirelson's 2√2 and the no-signalling theorem. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| Q6 | Quantum and atomic | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Collapse is a postulate; how one result comes about (the measurement problem) is open. |
| Q7 | Quantum and atomic | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Quantized energy and discrete bound levels (hydrogen, from QED). Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). *Provisional target: The 1 part in 10⁴ is looser than the data; a tight window on the 1S–3S to 1S–2S ratio waits on a confirmed 1S–3S figure.* |
| Q8 | Quantum and atomic, Particles and nuclei | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | QED predicts g/2 to about one part in 10¹² given α (Aoyama, Kinoshita, Nio 2019); the comparison leans on α from another measurement. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| Q9 | Quantum and atomic | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Heisenberg's bound follows from the commutator. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |

## Time, heat and information

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| T2 | Heat and information | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Statistical mechanics gives it from a low-entropy start, which the theory doesn't explain. |
| T3 | Heat and information | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Landauer's bound from statistical mechanics. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| T4 | Heat and information, Quantum and atomic, Spacetime and motion | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Quantum evolution is unitary, but Hawking evaporation in general relativity seems to lose information (the information paradox). |

## What is conserved

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| C1 | Spacetime and motion | Energy is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From time symmetry (Noether); in an expanding universe a global energy isn't generally defined. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| C2 | Spacetime and motion | Momentum is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From space symmetry (Noether). Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| C3 | Spacetime and motion | Angular momentum is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From rotation symmetry (Noether). Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| C4 | Particles and nuclei, Light and electromagnetism | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From the U(1) gauge symmetry. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |

## The universe as a whole

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| K1 | Cosmology | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Friedmann's expanding solutions; the rate is measured. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| K2 | Cosmology | Over the last few billion years the expansion has been speeding up. | ![](fit-adapted.svg) Adapted (forced fit) | Needs a cosmological constant chosen to match. |
| K3 | Cosmology, Heat and information, Light and electromagnetism | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The hot Big Bang gives a blackbody afterglow; its temperature is measured. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | Cosmology | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Big Bang nucleosynthesis gives about 25% helium. Originally from Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024). |
| K5 | Cosmology | Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion. | ![](fit-unproven.svg) Unproven | Needs dark matter and an early ripple spectrum (from inflation), both beyond the theory. *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Cosmology | Space is flat on the largest scales, to within 1%. | ![](fit-adapted.svg) Adapted (forced fit) | Flatness is set by the starting conditions (the flatness problem); inflation, beyond the theory, would explain it. |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| N1 | Light and electromagnetism, Quantum and atomic | The fine-structure constant at low energy: 1/α. | ![](fit-input.svg) Input (a measured input) | α is a measured input. |
| N2 | Particles and nuclei | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-input.svg) Input (a measured input) | The electron's mass is an input; the proton's comes from lattice QCD to about a per cent, given fitted inputs. |
| N3 | Particles and nuclei | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-input.svg) Input (a measured input) | Both masses are inputs. |
| N4 | Gravity, Particles and nuclei | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-input.svg) Input (a measured input) | G and the masses are inputs; why gravity is so weak (the hierarchy problem) is unexplained. |
| N5 | Cosmology | The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation. | ![](fit-adapted.svg) Adapted (forced fit) | An input; quantum field theory's naive estimate of the vacuum's energy is off by about 10¹²⁰. |

## Overlap tier

This theory does not claim to unify everything, so it is not asked for the overlap tier: the consistency requirements for where domains meet (O1 black hole interiors, O2 the very early universe, O3 black hole entropy). They are not measurements and are never counted in a score. They are listed in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md#overlap-tier-consistency-requirements-not-measurements).

## Merged targets (not counted)

| Id | What was observed | What happened |
|---|---|---|
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Merged into M7: its main clause was true by definition. "A state's rest mass is its kind's mass" is now part of M7, and the measured masses are N2 and N3. |
| L6 | Two boosts in different directions leave a rotation behind (Thomas precession). | Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3. |
| Q4 | Quantum amplitudes need complex numbers; real ones are not enough. | Merged into Q5: the reading "amplitudes need complex numbers" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here. |
| T1 | Time has a direction: we remember the past and not the future. | Merged into T2: no measurement and no neutral definition of a record (it passed with "record := earlier"), and its explanation is T2's. |
