# Reality Check: Maxwell's electromagnetism (1865)

**Met 0 of 5 in its own domains · true but not yet in Lean 1 · inputs needed 0 · ruled out 1.**

- **Its domains:** Light and electromagnetism (1 of 7 domains). 5 of the 69 targets are in them; the other 64 are shown as "outside its domain" and count neither for nor against it.
- **Whole list: met 1 of 69 · true but not yet in Lean 5 · inputs needed 0 · ruled out 2.** This is the same sheet against every target, whatever it declares, so nothing is hidden.
- **Overlap tier: not asked (it does not claim to unify everything).**

Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). On a goal that can be passed by writing the answer into a piece (marked weak in TARGETS.md, and every derived number), the answer must also say where its pieces are built, or it shows as "met in Lean, pieces written in" and doesn't count; Lean can't check that sentence, so it is printed for readers to judge. "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. A theory is graded on the domains it claims to cover ([how domains work](https://github.com/BrennanRPope/reality-check/blob/main/docs/DOMAINS.md)). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/Maxwell.lean).

Maxwell's equations with the Lorentz force: classical electricity, magnetism and light, without quanta. It explains the 1/r² force, light as an electromagnetic wave and the conservation of charge, and fails on the light from hot bodies. Sources: Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics; Rayleigh and Jeans on blackbody light.

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label, in its own domains.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points (on a goal that can be met by writing the answer in, only when the answer says where its pieces are built); the only label that counts |  |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 1 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here | 1 in the literature, not yet in Lean |
| ![](fit-partlyDerived.svg) | **Partly derived** | 2 | some steps are the theory's own (in Lean, or checked by a script); the rest is open. Includes a goal met in Lean with its pieces written in | 1 proved in Lean, 1 partly shown |
| ![](fit-input.svg) | **Input** | 0 | a measured constant the theory takes as given, not claimed as a prediction |  |
| ![](fit-adapted.svg) | **Adapted** | 1 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 1 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 0 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess |  |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 1 | the theory gets it wrong: it predicts something outside what was measured | 1 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 0 | nothing yet |  |
| ![](fit-outside.svg) | Outside its domain | 64 | not in a domain the theory claims to cover: not counted for or against it | |

## Domains

A theory is graded on the targets in the domains it declares. The count beside each domain is how many targets it holds (a target can sit in more than one), so a small declared domain shows as a small test.

| Domain | Targets in it | Declared by this theory | Met | Not yet in Lean | Ruled out |
|---|---|---|---|---|---|
| Gravity | 14 | no | outside | outside | outside |
| Light and electromagnetism | 5 | **yes** | 0 | 1 | 1 |
| Quantum and atomic | 20 | no | outside | outside | outside |
| Particles and nuclei | 25 | no | outside | outside | outside |
| Heat and information | 5 | no | outside | outside | outside |
| Cosmology | 10 | no | outside | outside | outside |
| Spacetime and motion | 10 | no | outside | outside | outside |

## Matter and particles

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| M1 | Particles and nuclei | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M2 | Particles and nuclei, Quantum and atomic | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. *Provisional target: The tolerance 1/20 is looser than every limit Norman et al. list for manganese-56 (their Table II, read on Dec 7, 2026 in the Berkeley preprint of the letter, LBL-24562: bounds of 0.0068 to 0.035 over 0.3 to 45 half-lives). The scan loses the form of their Eq. 2, which those bounds are stated in, and the published letter (Phys. Rev. Lett. 60, 2246) was not opened, so the tolerance is not yet set by the rule.* |
| M4 | Particles and nuclei | Every particle that exists alone carries a whole number of electron charges. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M5 | Quantum and atomic, Particles and nuclei | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M6 | Quantum and atomic, Particles and nuclei | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M7 | Quantum and atomic, Particles and nuclei | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M8 | Particles and nuclei | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M9 | Particles and nuclei | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M10 | Particles and nuclei | No particle carrying a fraction of the electron's charge has ever been found free, though high-energy collisions throw out narrow jets of particles. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M11 | Particles and nuclei, Quantum and atomic | The proton has a size: its charge radius is 0.841 fm. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M12 | Particles and nuclei, Cosmology | The universe holds far more matter than antimatter. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M14 | Particles and nuclei | Neutrinos change kind in flight: only about a third of the neutrinos reaching us from the Sun are still the electron kind they were made as. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |

## Forces

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| F1 | Light and electromagnetism | Charges pull or push as 1/r², and the ratio of the electric and magnetic units of charge, found with circuits alone, equals light's speed. | ![](fit-partlyDerived.svg) Partly derived (proved in Lean) | In Gaussian units with c = 1 (ke = 1, km = 1/c² = 1): Coulomb's force times r² is ke·q₁q₂ and Ampère's force per length times r is 2·km·i₁i₂, exactly; light waves are the plane waves that solve Faraday's and the Ampère–Maxwell equations, and Lean derives from those two equations that their speed squared times km is ke: the wave speed is fixed by the two force constants, Maxwell's 1865 prediction, matched by Weber and Kohlrausch's ratio of the units. The force laws are written in as the theory's formulas (deriving Coulomb's law from Gauss's law needs integrals over a sphere); the wave's speed is derived, for straight profiles moving along one line. Originally from Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998), appendix on units. *Met in Lean, pieces written in: The electric and magnetic forces and the wave speed are pieces only this goal reads, so the known laws can be typed in. It counts only when the answer says where its pieces are built.* Lean: `Theories.MaxwellPieces.f1`, `RealityCheck.Light.PlaneWave.speed_sq`. *Provisional target: The 3 × 10⁻¹⁵ is confirmed (Williams, Faller and Hill's q ± 2σ is −3.5 to +8.9 × 10⁻¹⁶, which over a factor 10 in distance moves the force by up to 2.0 × 10⁻¹⁵, rounded outward). The 10⁻⁴ is not: it is Rosa and Dorsey's own claimed accuracy, and their value lies 2.7 parts in 10⁴ below today's c, so the tolerance waits on a corrected figure for the ratio of the units.* |
| F2 | Particles and nuclei | Beta decay and muon decay tell left from right: electrons from polarized cobalt-60 nuclei leave mostly against the nuclear spin, and the electrons from muon decay are not mirror-symmetric either. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F3 | Particles and nuclei | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F4 | Particles and nuclei | Particles of whole spin are seen in each force studied at short range: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. The field is a classical wave, not particles. |
| F5 | Particles and nuclei | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F6 | Particles and nuclei | The long-lived neutral kaon sometimes decays to two pions. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |

## Gravity

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| G1 | Gravity | Everything falls the same way, whatever it is made of. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| G2 | Gravity | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. *Provisional target: The 1 part in 100 across the band is deliberately loose. Lee et al. 2020 was read on Dec 7, 2026 (abstract): it bounds a Yukawa force as strong as gravity, not a percentage at each distance, so the band tolerances still wait on the bounds over the whole range (Adelberger et al. 2003), which have not been re-opened.* |
| G3 | Gravity | Light passing the Sun bends: a ray grazing its edge is turned by about 1.75″. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| G4 | Gravity | Mercury's orbit turns: about 43″ per century of its turn is left over once an ephemeris fit has counted the other planets' pulls and the Sun's flattening. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| G5 | Gravity | Clocks run slower lower down in a gravitational field. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| G6 | Gravity | Gravitational waves travel at the speed of light, and the detectors' signals disfavour pure vector and pure scalar patterns of stretching. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| G7 | Gravity | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy shows a dark shadow inside a bright ring. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| G8 | Gravity | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| G9 | Gravity, Cosmology | The outer parts of galaxies keep turning fast far past their light: the gas's speed stays high where the visible matter has thinned out. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| G10 | Gravity | The orbit of the Hulse–Taylor pulsar shrinks: its period falls by about 2.4 × 10⁻¹² seconds every second. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| G11 | Gravity | A radio signal passing close to the Sun arrives late, by an amount that grows as the signal passes nearer the Sun. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| G13 | Gravity, Quantum and atomic | Earth's gravity shifts the phase of a neutron's wave: two paths at different heights arrive out of step, and the shift grows as the interferometer is tilted further from level. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| G14 | Gravity, Quantum and atomic | Neutrons held above a mirror by Earth's gravity rise only to set heights: none get through a slit lower than the lowest of them. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |

## Light, the speed limit and moving frames

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| L1 | Spacetime and motion, Light and electromagnetism | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | The equations give one speed for light, c; Maxwell took it to hold in an ether's frame. *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet. Its source, Michelson and Morley, Am. J. Sci. 31, 377 (1886), was found on Dec 7, 2026, but the final figure could not be read in the copies reached (the numbers are lost in the scans), and a number that is not confirmed may not decide a score.* |
| L2 | Spacetime and motion | No experiment can tell a moving laboratory from one at rest. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Partly derived (partly shown). The equations turned out to be unchanged by Lorentz boosts (Lorentz, Poincaré), but Maxwell assumed an ether. |
| L3 | Spacetime and motion | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Adapted (forced fit). Three space directions and one time are assumed. |
| L4 | Spacetime and motion | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet in Lean (in the literature, not yet in Lean). Fields spread at c from their sources (retarded solutions). Not in Lean: the goal also asks that every slower-than-light observer agrees on what is an influence, which needs boosts. Maxwell's own change of frame was Galilean (an ether's frame); that his equations keep their form under Lorentz boosts was found by Lorentz (1904) and Einstein (1905), so meeting L4 here would mean taking special relativity's kinematics into this sheet. d'Alembert's step (kit RealityCheck.Light) already shows the field moving at exactly c. Originally from Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998). |
| L5 | Spacetime and motion | Moving clocks run slow. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| L7 | Spacetime and motion, Particles and nuclei | Mass lost against energy given off: when a silicon or sulfur nucleus gives off gamma rays after taking in a neutron, the mass it loses (weighed in a Penning trap) times c² matches the gamma rays' energy (measured by crystal diffraction). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |

## Quantum behaviour

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| Q1 | Quantum and atomic | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q2 | Quantum and atomic | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Partly derived (partly shown). Waves interfere, but a classical wave can't explain single detected particles. |
| Q3 | Quantum and atomic | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q5 | Quantum and atomic | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q6 | Quantum and atomic | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q7 | Quantum and atomic | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Ruled out (ruled out as it stands). Classical fields share energy continuously, which gives infinite light from hot bodies (the ultraviolet catastrophe). |
| Q8 | Quantum and atomic, Particles and nuclei | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q9 | Quantum and atomic | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q10 | Quantum and atomic | The results of nine yes-or-no measurements in a square can't all have been fixed in advance: their row and column products beat the limit of 4 that fixed values must keep (contextuality). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q11 | Particles and nuclei | The muon's magnetic anomaly, (g − 2)/2, is 0.001 165 920 715 (145). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q12 | Quantum and atomic | Magnetic flux through a superconducting ring comes in steps, and the step is h/2e. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |

## Time, heat and information

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| T2 | Heat and information | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| T3 | Heat and information | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| T4 | Heat and information, Quantum and atomic, Spacetime and motion | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Derived (met). The equations run the same backwards. Proved for every field on a line with no charges: by d'Alembert's solution each field is a right-moving and a left-moving part moving at c, and a step of −1 undoes a unit of time exactly. A right-moving and a left-moving ramp that start alike at the origin end in different cells after a unit of time, and running back brings them together again. Originally from Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998). Lean: `Theories.MaxwellPieces.t4`, `RealityCheck.Light.step_back`. |
| T5 | Heat and information, Quantum and atomic | A solid's heat capacity falls as it cools, and diamond's is far below that of most solids already at room temperature. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. *Provisional target: The window is the spread of the samples the NIST Chemistry WebBook lists between 295 and 300 K (6.081 to 6.61 J/(mol·K), re-read Dec 7, 2026), rounded outward. The WebBook gives no uncertainties, DeSorbo's abstract gives one only for the entropy (0.568 ± 0.005 cal per g-atom per kelvin at 298.16 K), and the full papers have not been opened.* |

## What is conserved

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| C1 | Spacetime and motion | Energy is conserved. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet in Lean (in the literature, not yet in Lean). Poynting's theorem, with the Lorentz force: energy passes between the field and charges, and the total stays (radiation pressure, a charge speeding up in a field). Not in Lean here: this sheet has light in empty space only, and two light pulses pass through each other without trading energy, so nothing passes between two things. Until Dec 6, 2026 this was met with the two halves of space as the parts; the target was tightened so the parts must be things. Originally from Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998). |
| C2 | Spacetime and motion | Momentum is conserved. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet in Lean (in the literature, not yet in Lean). The field carries momentum, and with the Lorentz force it passes to charges and back (radiation pressure). Not in Lean here, for the same reason as C1: in empty space two light pulses don't trade momentum. Originally from Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998). |
| C3 | Spacetime and motion | Angular momentum is conserved. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet in Lean (in the literature, not yet in Lean). The field carries angular momentum; the total is conserved (Poynting 1909; Beth's 1936 plate turned by circularly polarized light). Not in Lean: the sheet's waves live on one line and have no sideways extent, so they carry no angular momentum, and circular polarization needs sines and cosines the rationals lack. Originally from Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998). |
| C4 | Particles and nuclei, Light and electromagnetism | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-notInLean.svg) Not yet in Lean (in the literature, not yet in Lean) | Charge conservation follows from the equations: the divergence of the Ampère–Maxwell equation, with Gauss's law, gives the continuity equation. Not in Lean: proving it needs derivatives of fields in three directions, which core Lean lacks, and the goal is about particle kinds and their decays, with a charged kind that never decays (the electron); Maxwell's theory has a charge density, no list of kinds, and says nothing about the electron's stability. Originally from Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998). |

## The universe as a whole

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| K1 | Cosmology | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K2 | Cosmology | Over the last few billion years the expansion has been speeding up. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K3 | Cosmology, Heat and information, Light and electromagnetism | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | The afterglow itself is outside the theory, but the blackbody curve the target asks for is not: classical fields share heat equally among their modes, which gives the Rayleigh–Jeans curve and endless light at high frequency, not the measured curve. *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | Cosmology | About a quarter of ordinary matter is helium, even in the gas least changed by stars. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K5 | Cosmology | The afterglow is even to a few parts in 100,000, while matter today is clumped into galaxies and clusters, and galaxy surveys see the clumping grow as the universe expands. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Cosmology | Space is flat on the largest scales, to within 1%. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K7 | Cosmology | The afterglow was hotter in the past: gas in a galaxy seen at redshift 0.89 sits in radiation at about 5.1 K, not today's 2.7 K. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| N1 | Light and electromagnetism, Quantum and atomic | The fine-structure constant at low energy: 1/α. | ![](fit-adapted.svg) Adapted (forced fit) | The charge is a measured input. |
| N2 | Particles and nuclei | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| N3 | Particles and nuclei | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| N4 | Gravity, Particles and nuclei | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| N5 | Cosmology | The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| N6 | Particles and nuclei | The Higgs boson is 1.373 times as heavy as the Z boson. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |

## Overlap tier

This theory does not claim to unify everything, so it is not asked for the overlap tier: the consistency requirements for where domains meet (O1 black hole interiors, O2 the very early universe, O3 black hole entropy). They are not measurements and are never counted in a score. They are listed in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md#overlap-tier-consistency-requirements-not-measurements).

## Merged targets (not counted)

| Id | What was observed | What happened |
|---|---|---|
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Merged into M7: its main clause was true by definition. "A state's rest mass is its kind's mass" is now part of M7, and the measured masses are N2 and N3. |
| L6 | Two boosts in different directions leave a rotation behind (Thomas precession). | Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3. |
| Q4 | Quantum amplitudes need complex numbers; real ones are not enough. | Merged into Q5: the reading "amplitudes need complex numbers" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here. |
| T1 | Time has a direction: we remember the past and not the future. | Merged into T2: no measurement and no neutral definition of a record (it passed with "record := earlier"), and its explanation is T2's. |
