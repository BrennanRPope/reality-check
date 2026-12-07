# Reality Check: String theory

**Met 0 of 69 across every domain · true but not yet in Lean 38 · inputs needed 0 · ruled out 0.**

- **Its domains:** every domain (7 of 7; it claims to unify everything). 69 of the 69 targets are in them.
- **Whole list: met 0 of 69 · true but not yet in Lean 38 · inputs needed 0 · ruled out 0.** This is the same sheet against every target, whatever it declares, so nothing is hidden.
- **Overlap tier (consistency requirements, not counted): 0 of 3 met; O1 partly derived, O2 unproven, O3 partly derived.**

Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. A theory is graded on the domains it claims to cover ([how domains work](https://github.com/BrennanRPope/reality-check/blob/main/docs/DOMAINS.md)). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/StringTheory.lean).

Superstring theory and its low-energy limits. It gives general relativity and gauge forces at low energy and is a quantum theory throughout; which particles and numbers come out depends on how six extra dimensions are folded, and no folding is known that gives exactly the Standard Model. Sources: Polchinski, String Theory (1998); Ibáñez and Uranga, String Theory and Particle Physics (2012).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 38 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here | 38 in the literature, not yet in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 9 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 9 partly shown |
| ![](fit-input.svg) | **Input** | 0 | a measured constant the theory takes as given, not claimed as a prediction |  |
| ![](fit-adapted.svg) | **Adapted** | 6 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 6 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 3 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 3 unproven |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 0 | the theory gets it wrong: it predicts something outside what was measured |  |
| ![](fit-notYet.svg) | **Not yet** | 13 | nothing yet | 13 not yet |

## Domains

A theory is graded on the targets in the domains it declares. The count beside each domain is how many targets it holds (a target can sit in more than one), so a small declared domain shows as a small test.

| Domain | Targets in it | Declared by this theory | Met | Not yet in Lean | Ruled out |
|---|---|---|---|---|---|
| Gravity | 14 | **yes** | 0 | 11 | 0 |
| Light and electromagnetism | 5 | **yes** | 0 | 3 | 0 |
| Quantum and atomic | 20 | **yes** | 0 | 15 | 0 |
| Particles and nuclei | 25 | **yes** | 0 | 7 | 0 |
| Heat and information | 5 | **yes** | 0 | 3 | 0 |
| Cosmology | 10 | **yes** | 0 | 1 | 0 |
| Spacetime and motion | 10 | **yes** | 0 | 9 | 0 |

## Matter and particles

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| M1 | Particles and nuclei | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Proton stability depends on the folding chosen. |
| M2 | Particles and nuclei, Quantum and atomic | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Decay follows once a particle content is fixed; none matches the Standard Model exactly. *Provisional target: The tolerance 1/20 is looser than every limit Norman et al. list for manganese-56 (their Table II, read on Dec 7, 2026 in the Berkeley preprint of the letter, LBL-24562: bounds of 0.0068 to 0.035 over 0.3 to 45 half-lives). The scan loses the form of their Eq. 2, which those bounds are stated in, and the published letter (Phys. Rev. Lett. 60, 2246) was not opened, so the tolerance is not yet set by the rule.* |
| M4 | Particles and nuclei | Every particle that exists alone carries a whole number of electron charges. | ![](fit-adapted.svg) Adapted (forced fit) | Whole and fractional charges arise in some foldings, chosen to match. |
| M5 | Quantum and atomic, Particles and nuclei | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Spinors are in the superstring's spectrum. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| M6 | Quantum and atomic, Particles and nuclei | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Inherits spin-statistics from its quantum field theory limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| M7 | Quantum and atomic, Particles and nuclei | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | String states of one kind are identical. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| M8 | Particles and nuclei | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Inherits antiparticles and annihilation from its quantum field theory limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| M9 | Particles and nuclei | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-adapted.svg) Adapted (forced fit) | Generations count half the folding's Euler number; a folding giving three is chosen. |
| M10 | Particles and nuclei | Quarks are never seen alone: everything that exists alone is colourless, and quarks carry thirds of the electron's charge. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Gauge theories confine in some setups (gauge–gravity duality); not shown for the Standard Model's QCD. |
| M11 | Particles and nuclei, Quantum and atomic | The proton has a size: its charge radius is 0.841 fm. | ![](fit-notYet.svg) Not yet | Nothing specific. |
| M12 | Particles and nuclei, Cosmology | The universe holds far more matter than antimatter. | ![](fit-notYet.svg) Not yet | Nothing specific. |
| M14 | Particles and nuclei | Neutrinos change kind in flight: only about a third of the neutrinos reaching us from the Sun are still the electron kind they were made as. | ![](fit-adapted.svg) Adapted (forced fit) | Neutrino masses and mixing depend on the folding, chosen to match. |

## Forces

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| F1 | Light and electromagnetism | Charges pull or push as 1/r², and light is the wave of the same field: its speed is fixed by the electric and magnetic force constants. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Gauge fields such as electromagnetism are in the spectrum. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). *Provisional target: The 3 × 10⁻¹⁵ is confirmed (Williams, Faller and Hill's q ± 2σ is −3.5 to +8.9 × 10⁻¹⁶, which over a factor 10 in distance moves the force by up to 2.0 × 10⁻¹⁵, rounded outward). The 10⁻⁴ is not: it is Rosa and Dorsey's own claimed accuracy, and their value lies 2.7 parts in 10⁴ below today's c, so the tolerance waits on a corrected figure for the ratio of the units.* |
| F2 | Particles and nuclei | The charged weak force tells left from right: it acts on left-handed particles and right-handed antiparticles only. | ![](fit-adapted.svg) Adapted (forced fit) | Chiral matter arises in some foldings, chosen to match. |
| F3 | Particles and nuclei | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Strong-force-like gauge theories arise; not the Standard Model's exactly. |
| F4 | Particles and nuclei | Forces are carried by whole-spin particles. Seen: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Gauge bosons are spin-1 string states. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| F5 | Particles and nuclei | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Higgs-like fields arise in some foldings. |
| F6 | Particles and nuclei | The weak force tells matter from antimatter: the long-lived neutral kaon decays to two pions, which an exact mirror symmetry between matter and antimatter forbids. | ![](fit-adapted.svg) Adapted (forced fit) | Symmetry-breaking phases depend on the folding, chosen to match. |

## Gravity

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| G1 | Gravity | Everything falls the same way, whatever it is made of. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | The graviton is a string state; general relativity is the low-energy limit (beta functions). Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| G2 | Gravity | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | General relativity's limit gives Newton's pull. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). *Provisional target: The 1 part in 100 across the band is deliberately loose. Lee et al. 2020 was read on Dec 7, 2026 (abstract): it bounds a Yukawa force as strong as gravity, not a percentage at each distance, so the band tolerances still wait on the bounds over the whole range (Adelberger et al. 2003), which have not been re-opened.* |
| G3 | Gravity | Light passing the Sun bends, by twice what Newton's gravity would give a particle. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). Predicts 1751200 microarcseconds (measured range 1750750 to 1751450). |
| G4 | Gravity | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). Predicts 4298 hundredths of an arcsecond per century (measured range 4297 to 4299). |
| G5 | Gravity | Clocks run slower lower down in a gravitational field. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| G6 | Gravity | Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of a spin-2 wave. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| G7 | Gravity | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy casts a shadow of the predicted size. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Through general relativity's limit; black-hole entropy counted for some black holes (Strominger and Vafa). The shadow's size comes through general relativity's limit; no number is worked out here. |
| G8 | Gravity | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| G9 | Gravity, Cosmology | The outer parts of galaxies turn faster than the pull of their visible matter gives under Newton's law. Whether unseen matter or a different law is the cause is open. | ![](fit-notYet.svg) Not yet | Offers dark matter candidates; nothing derived. |
| G10 | Gravity | The orbit of the Hulse–Taylor pulsar shrinks, at the rate at which gravitational waves would carry its energy away. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| G11 | Gravity | A radio signal passing the Sun is delayed, by twice what the slowing of clocks near the Sun alone would give. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| G13 | Gravity, Quantum and atomic | Earth's gravity shifts the phase of a neutron's wave: two paths at different heights arrive out of step, by an amount that holds both g and Planck's constant. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory with general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| G14 | Gravity, Quantum and atomic | A neutron held above a mirror by Earth's gravity has discrete states: none get through a slit lower than the lowest state, though a classical ball would. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory with general relativity's limit. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |

## Light, the speed limit and moving frames

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| L1 | Spacetime and motion, Light and electromagnetism | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Lorentz invariant by construction. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet. Its source, Michelson and Morley, Am. J. Sci. 31, 377 (1886), was found on Dec 7, 2026, but the final figure could not be read in the copies reached (the numbers are lost in the scans), and a number that is not confirmed may not decide a score.* |
| L2 | Spacetime and motion | No experiment can tell a moving laboratory from one at rest. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Lorentz invariant by construction. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| L3 | Spacetime and motion | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-adapted.svg) Adapted (forced fit) | Needs ten dimensions; six are folded away, by choice, to leave three and one. |
| L4 | Spacetime and motion | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Causal in the limits studied. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| L5 | Spacetime and motion | Moving clocks run slow. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Lorentz invariant by construction. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| L7 | Spacetime and motion, Particles and nuclei | Mass lost against energy given off: when a silicon or sulfur nucleus gives off gamma rays after taking in a neutron, the mass it loses (weighed in a Penning trap) times c² matches the gamma rays' energy (measured by crystal diffraction). | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Lorentz invariant by construction. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |

## Quantum behaviour

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| Q1 | Quantum and atomic | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory: inherits quantum mechanics' rules. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| Q2 | Quantum and atomic | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| Q3 | Quantum and atomic | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory: the Born rule is a starting postulate. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| Q5 | Quantum and atomic | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| Q6 | Quantum and atomic | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Inherits the measurement problem. |
| Q7 | Quantum and atomic | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| Q8 | Quantum and atomic, Particles and nuclei | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-notYet.svg) Not yet | No Standard Model is recovered to compute it from. |
| Q9 | Quantum and atomic | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| Q10 | Quantum and atomic | The results of nine yes-or-no measurements in a square can't all have been fixed in advance: their row and column products beat the limit of 4 that fixed values must keep (contextuality). | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| Q11 | Particles and nuclei | The muon's magnetic anomaly, (g − 2)/2, is 0.001 165 920 715 (145). | ![](fit-notYet.svg) Not yet | No Standard Model is recovered to compute it from. |
| Q12 | Quantum and atomic | Magnetic flux through a superconducting ring comes in steps, and the step is h/2e: the current is carried by pairs of electrons. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory; the superconductor itself needs Standard Model matter. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |

## Time, heat and information

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| T2 | Heat and information | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | From statistical mechanics with a low-entropy start. |
| T3 | Heat and information | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Landauer's bound from statistical mechanics. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| T4 | Heat and information, Quantum and atomic, Spacetime and motion | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Gauge–gravity duality keeps evolution unitary, including black holes. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| T5 | Heat and information, Quantum and atomic | A solid's heat capacity falls below the classical value as it cools, and for diamond it is far below already at room temperature: the atoms' vibrations freeze out. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory; the solid itself needs Standard Model matter. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). *Provisional target: The window is the spread of the samples the NIST Chemistry WebBook lists between 295 and 300 K (6.081 to 6.61 J/(mol·K), re-read Dec 7, 2026), rounded outward. The WebBook gives no uncertainties, DeSorbo's abstract gives one only for the entropy (0.568 ± 0.005 cal per g-atom per kelvin at 298.16 K), and the full papers have not been opened.* |

## What is conserved

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| C1 | Spacetime and motion | Energy is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From symmetry (Noether), as in its limits. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| C2 | Spacetime and motion | Momentum is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From symmetry (Noether). Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| C3 | Spacetime and motion | Angular momentum is conserved. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From symmetry (Noether). Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| C4 | Particles and nuclei, Light and electromagnetism | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | From gauge symmetry. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |

## The universe as a whole

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| K1 | Cosmology | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Through general relativity's expanding solutions. Originally from Green, Schwarz and Witten, Superstring Theory (1987); Polchinski, String Theory (1998). |
| K2 | Cosmology | Over the last few billion years the expansion has been speeding up. | ![](fit-notYet.svg) Not yet | Whether string theory has stable accelerating (de Sitter) solutions is disputed. |
| K3 | Cosmology, Heat and information, Light and electromagnetism | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-unproven.svg) Unproven | Needs the hot Big Bang with Standard Model matter. *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | Cosmology | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-unproven.svg) Unproven | Needs Standard Model nuclear physics. |
| K5 | Cosmology | Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Inflation models exist in string theory; none settled. *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Cosmology | Space is flat on the largest scales, to within 1%. | ![](fit-notYet.svg) Not yet | Nothing specific. |
| K7 | Cosmology | The afterglow was hotter in the past: gas in a galaxy seen at redshift 0.89 sits in radiation at about 5.1 K, not today's 2.7 K. | ![](fit-unproven.svg) Unproven | Needs the hot Big Bang with Standard Model matter. |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| N1 | Light and electromagnetism, Quantum and atomic | The fine-structure constant at low energy: 1/α. | ![](fit-notYet.svg) Not yet | Depends on the folding; no unique value. |
| N2 | Particles and nuclei | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Depends on the folding; no unique value. |
| N3 | Particles and nuclei | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-notYet.svg) Not yet | Depends on the folding; no unique value. |
| N4 | Gravity, Particles and nuclei | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Not explained. |
| N5 | Cosmology | The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation. | ![](fit-notYet.svg) Not yet | The landscape of foldings allows many values; no prediction. |
| N6 | Particles and nuclei | The Higgs boson is 1.373 times as heavy as the Z boson. | ![](fit-notYet.svg) Not yet | Depends on the folding; no unique value. |

## Overlap tier: consistency requirements, not measurements

Where domains meet and data is scarce or absent. **These are not experimental targets and are never counted in the score above.** Each is a consistency requirement, and each says what it is grounded in. Only a theory that claims to unify everything is asked for them. None has a Lean goal yet, so none can be shown as met.

| Id | Where domains meet | The requirement | Grounded in | Label | Where it stands |
|---|---|---|---|---|---|
| O1 | **Black hole interiors** (Gravity, Quantum and atomic) | The theory says what happens to matter that falls into a black hole all the way in. Its own equations keep giving finite answers there: no place where a predicted density, curvature or tidal force is infinite, and no path of a falling body that simply ends. Outside the horizon it gives what is measured (G5, G6 and G7). | A consistency requirement, not a measurement. Nothing inside a horizon has been observed, and nothing there can be seen from outside. It is grounded in a theorem: general relativity, given a trapped surface and matter with non-negative energy density, predicts paths that end after a finite time (Penrose 1965; Hawking and Penrose 1970), so general relativity predicts that its own description stops. What is observed is the outside only: horizon-scale images and mergers (G6, G7). Sources: Penrose, Phys. Rev. Lett. 14, 57 (1965); Hawking and Penrose, Proc. R. Soc. Lond. A 314, 529 (1970); Hawking and Ellis, The Large Scale Structure of Space-Time (1973). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Strings move smoothly on some singular spaces (orbifolds, conifolds). What replaces the singularity inside a realistic black hole is not settled; fuzzballs are one proposal. Originally from Dixon, Harvey, Vafa and Witten (1985); Strominger (1995); Mathur (2005). |
| O2 | **The very early universe** (Cosmology, Gravity, Quantum and atomic, Particles and nuclei) | The theory's history of the universe can be followed back past the first minutes with its own equations still giving finite answers: no moment at which a predicted density, temperature or curvature is infinite, and no moment before which the theory says nothing. From the first minutes on it gives the expansion and the relics that are measured (K1, K3, K4). | A consistency requirement, not a measurement. The earliest times with direct data are the first minutes (the light elements, K4) and about 380,000 years (the afterglow, K3); nothing earlier has been measured. It is grounded in theorems: general relativity with ordinary matter predicts that an expanding universe has paths that end a finite time ago (Hawking and Penrose 1970), and a universe that has on average been expanding can't be continued back for ever (Borde, Guth and Vilenkin 2003). Sources: Hawking and Penrose, Proc. R. Soc. Lond. A 314, 529 (1970); Hawking and Ellis, The Large Scale Structure of Space-Time (1973); Borde, Guth and Vilenkin, Phys. Rev. Lett. 90, 151301 (2003). | ![](fit-unproven.svg) Unproven | Proposals only (a string gas, a pre-big-bang phase); no agreed account of the first moment. Originally from Brandenberger and Vafa (1989); Gasperini and Veneziano (1993). |
| O3 | **Black hole entropy** (Gravity, Quantum and atomic, Heat and information) | Counting the theory's own microscopic states of a black hole gives the Bekenstein–Hawking entropy for large black holes: S = k·c³·A/(4·G·ħ), a quarter of the horizon's area A in Planck units, with the factor ¼ coming out of the count and not put in. | A consistency requirement, not a measurement. The area formula is a theoretical result: Bekenstein (1973) argued that a black hole's entropy is proportional to its horizon area, and Hawking (1975) fixed the factor ¼ by calculating, with quantum fields on a curved background, that a black hole radiates at temperature ħc³/(8πGMk). That radiation has never been detected (for a black hole of the Sun's mass it is about 6 × 10⁻⁸ K, far below the afterglow's 2.7 K), and no black hole's entropy has been measured. What has been checked against data is only that horizon area did not shrink in one merger (Isi et al. 2021), which TARGETS.md records under G7 as a consistency check of general relativity. Sources: Bekenstein, Phys. Rev. D 7, 2333 (1973); Bardeen, Carter and Hawking, Commun. Math. Phys. 31, 161 (1973); Hawking, Commun. Math. Phys. 43, 199 (1975); Isi et al., Phys. Rev. Lett. 127, 011103 (2021). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Counting brane states gives exactly a quarter of the area for certain supersymmetric, charged black holes, with nothing put in. It is not shown for the uncharged or spinning black holes of astronomy. Originally from Strominger and Vafa (1996). |

## Merged targets (not counted)

| Id | What was observed | What happened |
|---|---|---|
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Merged into M7: its main clause was true by definition. "A state's rest mass is its kind's mass" is now part of M7, and the measured masses are N2 and N3. |
| L6 | Two boosts in different directions leave a rotation behind (Thomas precession). | Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3. |
| Q4 | Quantum amplitudes need complex numbers; real ones are not enough. | Merged into Q5: the reading "amplitudes need complex numbers" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here. |
| T1 | Time has a direction: we remember the past and not the future. | Merged into T2: no measurement and no neutral definition of a record (it passed with "record := earlier"), and its explanation is T2's. |
