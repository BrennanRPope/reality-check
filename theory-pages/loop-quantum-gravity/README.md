# Reality Check: Loop quantum gravity

**Met 0 of 69 across every domain · true but not yet in Lean 8 · inputs needed 0 · ruled out 0.**

- **Its domains:** every domain (7 of 7; it claims to unify everything). 69 of the 69 targets are in them.
- **Whole list: met 0 of 69 · true but not yet in Lean 8 · inputs needed 0 · ruled out 0.** This is the same sheet against every target, whatever it declares, so nothing is hidden.
- **Overlap tier (consistency requirements, not counted): 0 of 3 met; O1 partly derived, O2 partly derived, O3 adapted.**

Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). On a goal that can be passed by writing the answer into a piece (marked weak in TARGETS.md, and every derived number), the answer must also say where its pieces are built, or it shows as "met in Lean, pieces written in" and doesn't count; Lean can't check that sentence, so it is printed for readers to judge. "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. A theory is graded on the domains it claims to cover ([how domains work](https://github.com/BrennanRPope/reality-check/blob/main/docs/DOMAINS.md)). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/LoopQuantumGravity.lean).

Loop quantum gravity: general relativity quantized without a background, giving discrete areas and volumes, with matter taken from the Standard Model. Recovering smooth general relativity at large scales is not fully shown. Sources: Rovelli and Vidotto, Covariant Loop Quantum Gravity (2014); Ashtekar and Lewandowski (2004).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points (on a goal that can be met by writing the answer in, only when the answer says where its pieces are built); the only label that counts |  |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 8 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here | 8 in the literature, not yet in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 23 | some steps are the theory's own (in Lean, or checked by a script); the rest is open. Includes a goal met in Lean with its pieces written in | 23 partly shown |
| ![](fit-input.svg) | **Input** | 0 | a measured constant the theory takes as given, not claimed as a prediction |  |
| ![](fit-adapted.svg) | **Adapted** | 4 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 4 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 30 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 30 unproven |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 0 | the theory gets it wrong: it predicts something outside what was measured |  |
| ![](fit-notYet.svg) | **Not yet** | 4 | nothing yet | 4 not yet |

## Domains

A theory is graded on the targets in the domains it declares. The count beside each domain is how many targets it holds (a target can sit in more than one), so a small declared domain shows as a small test.

| Domain | Targets in it | Declared by this theory | Met | Not yet in Lean | Ruled out |
|---|---|---|---|---|---|
| Gravity | 14 | **yes** | 0 | 0 | 0 |
| Light and electromagnetism | 5 | **yes** | 0 | 0 | 0 |
| Quantum and atomic | 20 | **yes** | 0 | 7 | 0 |
| Particles and nuclei | 25 | **yes** | 0 | 0 | 0 |
| Heat and information | 5 | **yes** | 0 | 0 | 0 |
| Cosmology | 10 | **yes** | 0 | 1 | 0 |
| Spacetime and motion | 10 | **yes** | 0 | 0 | 0 |

## Matter and particles

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| M1 | Particles and nuclei | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M2 | Particles and nuclei, Quantum and atomic | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. *Provisional target: The tolerance 1/20 is looser than every limit Norman et al. list for manganese-56 (their Table II, read on Dec 7, 2026 in the Berkeley preprint of the letter, LBL-24562: bounds of 0.0068 to 0.035 over 0.3 to 45 half-lives). The scan loses the form of their Eq. 2, which those bounds are stated in, and the published letter (Phys. Rev. Lett. 60, 2246) was not opened, so the tolerance is not yet set by the rule.* |
| M4 | Particles and nuclei | Every particle that exists alone carries a whole number of electron charges. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M5 | Quantum and atomic, Particles and nuclei | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M6 | Quantum and atomic, Particles and nuclei | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M7 | Quantum and atomic, Particles and nuclei | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M8 | Particles and nuclei | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M9 | Particles and nuclei | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M10 | Particles and nuclei | No particle carrying a fraction of the electron's charge has ever been found free, though high-energy collisions throw out narrow jets of particles. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M11 | Particles and nuclei, Quantum and atomic | The proton has a size: its charge radius is 0.841 fm. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |
| M12 | Particles and nuclei, Cosmology | The universe holds far more matter than antimatter. | ![](fit-notYet.svg) Not yet | Nothing specific. |
| M14 | Particles and nuclei | Neutrinos change kind in flight: only about a third of the neutrinos reaching us from the Sun are still the electron kind they were made as. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |

## Forces

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| F1 | Light and electromagnetism | Charges pull or push as 1/r², and the ratio of the electric and magnetic units of charge, found with circuits alone, equals light's speed. | ![](fit-unproven.svg) Unproven | Forces other than gravity are taken from the Standard Model. *Provisional target: The 3 × 10⁻¹⁵ is confirmed (Williams, Faller and Hill's q ± 2σ is −3.5 to +8.9 × 10⁻¹⁶, which over a factor 10 in distance moves the force by up to 2.0 × 10⁻¹⁵, rounded outward). The 10⁻⁴ is not: it is Rosa and Dorsey's own claimed accuracy, and their value lies 2.7 parts in 10⁴ below today's c, so the tolerance waits on a corrected figure for the ratio of the units.* |
| F2 | Particles and nuclei | Beta decay and muon decay tell left from right: electrons from polarized cobalt-60 nuclei leave mostly against the nuclear spin, and the electrons from muon decay are not mirror-symmetric either. | ![](fit-unproven.svg) Unproven | Forces other than gravity are taken from the Standard Model. |
| F3 | Particles and nuclei | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-unproven.svg) Unproven | Forces other than gravity are taken from the Standard Model. |
| F4 | Particles and nuclei | Particles of whole spin are seen in each force studied at short range: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-unproven.svg) Unproven | Forces other than gravity are taken from the Standard Model. |
| F5 | Particles and nuclei | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-unproven.svg) Unproven | Forces other than gravity are taken from the Standard Model. |
| F6 | Particles and nuclei | The long-lived neutral kaon sometimes decays to two pions. | ![](fit-unproven.svg) Unproven | Forces other than gravity are taken from the Standard Model. |

## Gravity

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| G1 | Gravity | Everything falls the same way, whatever it is made of. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Built from general relativity; recovering it at large scales is not fully shown. |
| G2 | Gravity | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. *Provisional target: The 1 part in 100 across the band is deliberately loose. Lee et al. 2020 was read on Dec 7, 2026 (abstract): it bounds a Yukawa force as strong as gravity, not a percentage at each distance, so the band tolerances still wait on the bounds over the whole range (Adelberger et al. 2003), which have not been re-opened.* |
| G3 | Gravity | Light passing the Sun bends: a ray grazing its edge is turned by about 1.75″. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G4 | Gravity | Mercury's orbit turns: about 43″ per century of its turn is left over once an ephemeris fit has counted the other planets' pulls and the Sun's flattening. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G5 | Gravity | Clocks run slower lower down in a gravitational field. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G6 | Gravity | Gravitational waves travel at the speed of light, and the detectors' signals disfavour pure vector and pure scalar patterns of stretching. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Gravitons on a flat background in spin-foam calculations; not fully shown. |
| G7 | Gravity | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy shows a dark shadow inside a bright ring. | ![](fit-adapted.svg) Adapted (forced fit) | Black-hole entropy matches Bekenstein–Hawking once the Barbero–Immirzi parameter is chosen to match. |
| G8 | Gravity | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G9 | Gravity, Cosmology | The outer parts of galaxies keep turning fast far past their light: the gas's speed stays high where the visible matter has thinned out. | ![](fit-notYet.svg) Not yet | Nothing specific. |
| G10 | Gravity | The orbit of the Hulse–Taylor pulsar shrinks: its period falls by about 2.4 × 10⁻¹² seconds every second. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G11 | Gravity | A radio signal passing close to the Sun arrives late, by an amount that grows as the signal passes nearer the Sun. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit; not fully shown. |
| G13 | Gravity, Quantum and atomic | Earth's gravity shifts the phase of a neutron's wave: two paths at different heights arrive out of step, and the shift grows as the interferometer is tilted further from level. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit, where it should give quantum mechanics in a weak field; not fully shown. |
| G14 | Gravity, Quantum and atomic | Neutrons held above a mirror by Earth's gravity rise only to set heights: none get through a slit lower than the lowest of them. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit, where it should give quantum mechanics in a weak field; not fully shown. |

## Light, the speed limit and moving frames

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| L1 | Spacetime and motion, Light and electromagnetism | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Whether discrete space keeps exact Lorentz invariance is debated. *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet. Its source, Michelson and Morley, Am. J. Sci. 31, 377 (1886), was found on Dec 7, 2026, but the final figure could not be read in the copies reached (the numbers are lost in the scans), and a number that is not confirmed may not decide a score.* |
| L2 | Spacetime and motion | No experiment can tell a moving laboratory from one at rest. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Whether discrete space keeps exact Lorentz invariance is debated. |
| L3 | Spacetime and motion | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-adapted.svg) Adapted (forced fit) | Starts from three space dimensions and one time. |
| L4 | Spacetime and motion | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Causal structure in spin foams is studied, not settled. |
| L5 | Spacetime and motion | Moving clocks run slow. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit. |
| L7 | Spacetime and motion, Particles and nuclei | Mass lost against energy given off: when a silicon or sulfur nucleus gives off gamma rays after taking in a neutron, the mass it loses (weighed in a Penning trap) times c² matches the gamma rays' energy (measured by crystal diffraction). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Expected in the large-scale limit. |

## Quantum behaviour

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| Q1 | Quantum and atomic | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory: inherits quantum mechanics' rules. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| Q2 | Quantum and atomic | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| Q3 | Quantum and atomic | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory: the Born rule is a starting postulate. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| Q5 | Quantum and atomic | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| Q6 | Quantum and atomic | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Inherits the measurement problem. |
| Q7 | Quantum and atomic | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory; areas and volumes come in discrete steps too. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| Q8 | Quantum and atomic, Particles and nuclei | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-unproven.svg) Unproven | From QED, taken from the Standard Model. |
| Q9 | Quantum and atomic | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| Q10 | Quantum and atomic | The results of nine yes-or-no measurements in a square can't all have been fixed in advance: their row and column products beat the limit of 4 that fixed values must keep (contextuality). | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | A quantum theory. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| Q11 | Particles and nuclei | The muon's magnetic anomaly, (g − 2)/2, is 0.001 165 920 715 (145). | ![](fit-unproven.svg) Unproven | From the Standard Model's calculation, taken as given. |
| Q12 | Quantum and atomic | Magnetic flux through a superconducting ring comes in steps, and the step is h/2e. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. |

## Time, heat and information

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| T2 | Heat and information | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | From statistical mechanics with a low-entropy start. |
| T3 | Heat and information | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-unproven.svg) Unproven | From statistical mechanics, not from the theory. |
| T4 | Heat and information, Quantum and atomic, Spacetime and motion | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Unitarity is expected; black-hole evaporation in the theory is not settled. |
| T5 | Heat and information, Quantum and atomic | A solid's heat capacity falls as it cools, and diamond's is far below that of most solids already at room temperature. | ![](fit-unproven.svg) Unproven | Matter is taken from the Standard Model. *Provisional target: The window is the spread of the samples the NIST Chemistry WebBook lists between 295 and 300 K (6.081 to 6.61 J/(mol·K), re-read Dec 7, 2026), rounded outward. The WebBook gives no uncertainties, DeSorbo's abstract gives one only for the entropy (0.568 ± 0.005 cal per g-atom per kelvin at 298.16 K), and the full papers have not been opened.* |

## What is conserved

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| C1 | Spacetime and motion | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | With no background time, energy is tied to a constraint; global energy is subtle (the problem of time). |
| C2 | Spacetime and motion | Momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Recovered only in the large-scale limit. |
| C3 | Spacetime and motion | Angular momentum is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Recovered only in the large-scale limit. |
| C4 | Particles and nuclei, Light and electromagnetism | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-unproven.svg) Unproven | From the Standard Model's gauge symmetry. |

## The universe as a whole

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| K1 | Cosmology | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Loop quantum cosmology expands, after a bounce in place of the Big Bang. Originally from Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011). |
| K2 | Cosmology | Over the last few billion years the expansion has been speeding up. | ![](fit-adapted.svg) Adapted (forced fit) | Needs a cosmological constant chosen to match. |
| K3 | Cosmology, Heat and information, Light and electromagnetism | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-unproven.svg) Unproven | Needs the hot Big Bang with Standard Model matter. *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | Cosmology | About a quarter of ordinary matter is helium, even in the gas least changed by stars. | ![](fit-unproven.svg) Unproven | Needs Standard Model nuclear physics. |
| K5 | Cosmology | The afterglow is even to a few parts in 100,000, while matter today is clumped into galaxies and clusters, and galaxy surveys see the clumping grow as the universe expands. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Loop quantum cosmology computes early ripples; not settled against data. *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Cosmology | Space is flat on the largest scales, to within 1%. | ![](fit-notYet.svg) Not yet | Nothing specific. |
| K7 | Cosmology | The afterglow was hotter in the past: gas in a galaxy seen at redshift 0.89 sits in radiation at about 5.1 K, not today's 2.7 K. | ![](fit-unproven.svg) Unproven | Needs the hot Big Bang with Standard Model matter. |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| N1 | Light and electromagnetism, Quantum and atomic | The fine-structure constant at low energy: 1/α. | ![](fit-unproven.svg) Unproven | Taken from the Standard Model, which fits it. |
| N2 | Particles and nuclei | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-unproven.svg) Unproven | Taken from the Standard Model, which fits it. |
| N3 | Particles and nuclei | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-unproven.svg) Unproven | Taken from the Standard Model, which fits it. |
| N4 | Gravity, Particles and nuclei | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Not explained. |
| N5 | Cosmology | The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation. | ![](fit-adapted.svg) Adapted (forced fit) | A parameter chosen to match. |
| N6 | Particles and nuclei | The Higgs boson is 1.373 times as heavy as the Z boson. | ![](fit-unproven.svg) Unproven | Taken from the Standard Model, which fits it. |

## Overlap tier: consistency requirements, not measurements

Where domains meet and data is scarce or absent. **These are not experimental targets and are never counted in the score above.** Each is a consistency requirement, and each says what it is grounded in. Only a theory that claims to unify everything is asked for them. None has a Lean goal yet, so none can be shown as met.

| Id | Where domains meet | The requirement | Grounded in | Label | Where it stands |
|---|---|---|---|---|---|
| O1 | **Black hole interiors** (Gravity, Quantum and atomic) | The theory says what happens to matter that falls into a black hole all the way in. Its own equations keep giving finite answers there: no place where a predicted density, curvature or tidal force is infinite, and no path of a falling body that simply ends. Outside the horizon it gives what is measured (G5, G6 and G7). | A consistency requirement, not a measurement. Nothing inside a horizon has been observed, and nothing there can be seen from outside. It is grounded in a theorem: general relativity, given a trapped surface and matter with non-negative energy density, predicts paths that end after a finite time (Penrose 1965; Hawking and Penrose 1970), so general relativity predicts that its own description stops. What is observed is the outside only: horizon-scale images and mergers (G6, G7). Sources: Penrose, Phys. Rev. Lett. 14, 57 (1965); Hawking and Penrose, Proc. R. Soc. Lond. A 314, 529 (1970); Hawking and Ellis, The Large Scale Structure of Space-Time (1973). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | In models cut down by symmetry the singularity is replaced by a bounce. Not derived from the full theory. Originally from Ashtekar and Bojowald (2006); Ashtekar, Olmedo and Singh (2018). |
| O2 | **The very early universe** (Cosmology, Gravity, Quantum and atomic, Particles and nuclei) | The theory's history of the universe can be followed back past the first minutes with its own equations still giving finite answers: no moment at which a predicted density, temperature or curvature is infinite, and no moment before which the theory says nothing. From the first minutes on it gives the expansion and the relics that are measured (K1, K3, K4). | A consistency requirement, not a measurement. The earliest times with direct data are the first minutes (the light elements, K4) and about 380,000 years (the afterglow, K3); nothing earlier has been measured. It is grounded in theorems: general relativity with ordinary matter predicts that an expanding universe has paths that end a finite time ago (Hawking and Penrose 1970), and a universe that has on average been expanding can't be continued back for ever (Borde, Guth and Vilenkin 2003). Sources: Hawking and Penrose, Proc. R. Soc. Lond. A 314, 529 (1970); Hawking and Ellis, The Large Scale Structure of Space-Time (1973); Borde, Guth and Vilenkin, Phys. Rev. Lett. 90, 151301 (2003). | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Loop quantum cosmology replaces the big bang with a bounce in models cut down by symmetry. Not derived from the full theory. Originally from Bojowald (2001); Ashtekar, Pawlowski and Singh (2006). |
| O3 | **Black hole entropy** (Gravity, Quantum and atomic, Heat and information) | Counting the theory's own microscopic states of a black hole gives the Bekenstein–Hawking entropy for large black holes: S = k·c³·A/(4·G·ħ), a quarter of the horizon's area A in Planck units, with the factor ¼ coming out of the count and not put in. | A consistency requirement, not a measurement. The area formula is a theoretical result: Bekenstein (1973) argued that a black hole's entropy is proportional to its horizon area, and Hawking (1975) fixed the factor ¼ by calculating, with quantum fields on a curved background, that a black hole radiates at temperature ħc³/(8πGMk). That radiation has never been detected (for a black hole of the Sun's mass it is about 6 × 10⁻⁸ K, far below the afterglow's 2.7 K), and no black hole's entropy has been measured. What has been checked against data is only that horizon area did not shrink in one merger (Isi et al. 2021), which TARGETS.md records under G7 as a consistency check of general relativity. Sources: Bekenstein, Phys. Rev. D 7, 2333 (1973); Bardeen, Carter and Hawking, Commun. Math. Phys. 31, 161 (1973); Hawking, Commun. Math. Phys. 43, 199 (1975); Isi et al., Phys. Rev. Lett. 127, 011103 (2021). | ![](fit-adapted.svg) Adapted (forced fit) | Counting horizon states gives an entropy proportional to the area; the factor ¼ comes out only after the Barbero–Immirzi parameter is set to match it. Originally from Rovelli (1996); Ashtekar, Baez, Corichi and Krasnov (1998). |

## Merged targets (not counted)

| Id | What was observed | What happened |
|---|---|---|
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Merged into M7: its main clause was true by definition. "A state's rest mass is its kind's mass" is now part of M7, and the measured masses are N2 and N3. |
| L6 | Two boosts in different directions leave a rotation behind (Thomas precession). | Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3. |
| Q4 | Quantum amplitudes need complex numbers; real ones are not enough. | Merged into Q5: the reading "amplitudes need complex numbers" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here. |
| T1 | Time has a direction: we remember the past and not the future. | Merged into T2: no measurement and no neutral definition of a record (it passed with "record := earlier"), and its explanation is T2's. |
