# Reality Check: Newton's mechanics and gravity (1687)

**Met 6 of 37 in its own domains · true but not yet in Lean 0 · inputs needed 0 · ruled out 16.**

- **Its domains:** Gravity; spacetime and motion (2 of 7 domains). 37 of the 108 targets are in them; the other 71 are shown as "outside its domain" and count neither for nor against it.
- **Whole list: met 6 of 108 · true but not yet in Lean 0 · inputs needed 0 · ruled out 22.** This is the same sheet against every target, whatever it declares, so nothing is hidden.
- **Overlap tier: not asked (it does not claim to unify everything).**

Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). On a goal that can be passed by writing the answer into a piece (marked weak in TARGETS.md, and every derived number), the answer must also say where its pieces are built, or it shows as "met in Lean, pieces written in" and doesn't count; Lean can't check that sentence, so it is printed for readers to judge. "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. A theory is graded on the domains it claims to cover ([how domains work](https://github.com/BrennanRPope/reality-check/blob/main/docs/DOMAINS.md)). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/Newton.lean).

Newton's three laws of motion and universal gravitation, in absolute space and time, as in the Principia (1687). It gets falling, orbits and the conservation laws right, and predicts something else for light bending, Mercury, clocks, top speed and anything quantum. Sources: Newton, Principia (1687); Soldner (1801) on light bending; Le Verrier (1859) on Mercury; Will, Living Reviews in Relativity (2014).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label, in its own domains.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 6 | fully proved in Lean from the theory's own starting points (on a goal that can be met by writing the answer in, only when the answer says where its pieces are built); the only label that counts | 6 proved in Lean |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 0 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here |  |
| ![](fit-partlyDerived.svg) | **Partly derived** | 0 | some steps are the theory's own (in Lean, or checked by a script); the rest is open. Includes a goal met in Lean with its pieces written in |  |
| ![](fit-input.svg) | **Input** | 0 | a measured constant the theory takes as given, not claimed as a prediction |  |
| ![](fit-adapted.svg) | **Adapted** | 1 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 1 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 0 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess |  |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 16 | the theory gets it wrong: it predicts something outside what was measured | 16 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 1 | nothing yet | 1 not yet |
| ![](fit-none.svg) | no answer | 13 | | |
| ![](fit-outside.svg) | Outside its domain | 71 | not in a domain the theory claims to cover: not counted for or against it | |

## Domains

A theory is graded on the targets in the domains it declares. The count beside each domain is how many targets it holds (a target can sit in more than one), so a small declared domain shows as a small test.

| Domain | Targets in it | Declared by this theory | Met | Not yet in Lean | Ruled out |
|---|---|---|---|---|---|
| Gravity | 26 | **yes** | 2 | 0 | 11 |
| Light and electromagnetism | 10 | no | outside | outside | outside |
| Quantum and atomic | 36 | no | outside | outside | outside |
| Particles and nuclei | 33 | no | outside | outside | outside |
| Heat and information | 13 | no | outside | outside | outside |
| Cosmology | 11 | no | outside | outside | outside |
| Spacetime and motion | 11 | **yes** | 4 | 0 | 5 |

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
| M13 | Particles and nuclei | There are three kinds of light neutrino, no more. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M14 | Particles and nuclei | Neutrinos change kind in flight: only about a third of the neutrinos reaching us from the Sun are still the electron kind they were made as. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M15 | Particles and nuclei | A free neutron lives about a quarter of an hour on average before it decays. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M16 | Particles and nuclei | Of all nuclei, nickel-62 holds its parts most tightly: no other nucleus has a larger binding energy per nucleon. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M17 | Particles and nuclei | Almost all of an atom's mass and positive charge sit in a tiny centre: alpha particles fired at gold foil mostly pass straight through, and a few bounce back. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: The paper gives no error bars. The window takes 20% at 1σ, from the authors' own corrections of up to 20% to the counts, and has not been checked against a modern reanalysis.* |
| M18 | Quantum and atomic, Particles and nuclei | The elements can be counted: the square root of each element's sharpest X-ray frequency rises by the same step from one element to the next. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: Moseley gives no error bars; the window of ±2% is set from the scatter of his steps and has not been checked against a modern table.* |
| M19 | Quantum and atomic | The elements repeat in periods: the energy to pull one electron off a neutral atom falls by more than half from certain elements to the next one, and the sixth such element is number 86. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M20 | Heat and information, Quantum and atomic | Gases combine in whole-number volumes: two volumes of hydrogen join one of oxygen to make water. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: The 1% is the measurement's spread as Gay-Lussac reports it, read as 1σ; it has not been checked against a modern gas analysis.* |
| M21 | Quantum and atomic | It takes 24.587 electronvolts to pull one electron off a helium atom, more than for any other atom. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M22 | Quantum and atomic | The hydrogen molecule takes 4.478 electronvolts to break into two atoms: chemistry's simplest bond. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M23 | Heat and information | Ice, liquid water and water vapour can sit together at one pressure only: 611.657 pascals. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M24 | Quantum and atomic, Heat and information | Atoms in a silicon crystal sit in a lattice that repeats every 0.543 nanometres. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M25 | Quantum and atomic, Heat and information | Silicon resists being squeezed: its bulk modulus is about 98 gigapascals. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: Neither source's uncertainty has been read; the window is set wide enough to hold both values.* |
| M26 | Quantum and atomic, Heat and information | Turning solid silicon into separate atoms takes about 450 kilojoules per mole. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: The table's ± 8 is read as one standard deviation; that has not been checked in the source.* |
| M27 | Heat and information | Every dilute gas gives the same gas constant: helium and argon agree to a few parts per million. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |

## Forces

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| F1 | Light and electromagnetism | Charges pull or push as 1/r², and the ratio of the electric and magnetic units of charge, found with circuits alone, equals light's speed. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. No electric force in Newton's theory; Coulomb's 1/r² law (1785) was added from outside. *Provisional target: The 3 × 10⁻¹⁵ is confirmed (Williams, Faller and Hill's q ± 2σ is −3.5 to +8.9 × 10⁻¹⁶, which over a factor 10 in distance moves the force by up to 2.0 × 10⁻¹⁵, rounded outward). The 10⁻⁴ is not: it is Rosa and Dorsey's own claimed accuracy, and their value lies 2.7 parts in 10⁴ below today's c, so the tolerance waits on a corrected figure for the ratio of the units.* |
| F2 | Particles and nuclei | Beta decay and muon decay tell left from right: electrons from polarized cobalt-60 nuclei leave mostly against the nuclear spin, and the electrons from muon decay are not mirror-symmetric either. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F3 | Particles and nuclei | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F4 | Particles and nuclei | Particles of whole spin are seen in each force studied at short range: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F5 | Particles and nuclei | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F6 | Particles and nuclei | The long-lived neutral kaon sometimes decays to two pions. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F7 | Particles and nuclei | The neutron shows no electric dipole: its charges are spread evenly to better than 10⁻²⁶ e·cm. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| F8 | Particles and nuclei | The electron shows no electric dipole: /d_e/ is below 4.1 × 10⁻³⁰ e·cm. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| F9 | Quantum and atomic, Light and electromagnetism | Two bare, uncharged metal plates close together pull on each other, more strongly than 1/d⁴ would let any leftover charge explain away. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |

## Gravity

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| G1 | Gravity | Everything falls the same way, whatever it is made of. | ![](fit-derived.svg) **Derived** (met) | A body's acceleration is the pull G·M·m/r² on it divided by its mass (the second law), and one mass serves as both weight and inertia, so the mass cancels and every body falls at G·M/r² whatever it is made of; proved in Lean, exactly. That one mass does both jobs is Newton's postulate, which he tested with pendulums of nine materials (Principia, Book III, Prop. 6); the theory does not explain it. Originally from Newton, Principia (1687), Book III, Prop. 6. Pieces built: every body's acceleration is the pull G·M·m/r² over its mass, from Newton's second law and his law of gravitation, the theory's starting postulates; the mass cancels in Lean. Lean: `Theories.NewtonPieces.g1`, `Theories.NewtonPieces.accel_eq`. |
| G2 | Gravity | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-derived.svg) **Derived** (met) | The law of universal gravitation, G·m₁m₂/r² with G = 6.67430 × 10⁻¹¹ m³/(kg·s²) in SI units: the pull times r² is exactly G·m₁m₂ at every distance, so it holds over the band the goal asks (1 m to 10¹⁵ m here). The inverse square is Newton's law itself, not derived from anything deeper; Newton got it from Kepler's third law and the Moon's fall. Originally from Newton, Principia (1687), Book III; CODATA 2018 for G. Pieces built: the pull is Newton's law of gravitation, one of the theory's starting postulates, used as stated; nothing deeper builds the inverse square. Lean: `Theories.NewtonPieces.g2`. *Provisional target: The 1 part in 100 across the band is deliberately loose. Lee et al. 2020 was read on Dec 7, 2026 (abstract): it bounds a Yukawa force as strong as gravity, not a percentage at each distance, so the band tolerances still wait on the bounds over the whole range (Adelberger et al. 2003), which have not been re-opened.* |
| G3 | Gravity | Light passing the Sun bends: a ray grazing its edge is turned by about 1.75″. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Treating light as particles gives 0.875 arcseconds, half the measured value (Soldner 1801). Predicts 875000 microarcseconds (measured range 1750750 to 1751450). |
| G4 | Gravity | Mercury's orbit turns: about 43″ per century of its turn is left over once an ephemeris fit has counted the other planets' pulls and the Sun's flattening. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Newton's pull from the other planets leaves about 43 arcseconds a century unexplained (Le Verrier 1859). Predicts 0 hundredths of an arcsecond per century (measured range 4297 to 4299). |
| G5 | Gravity | Clocks run slower lower down in a gravitational field. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Time is absolute, so clocks run alike at every height. |
| G6 | Gravity | Gravitational waves travel at the speed of light, and the detectors' signals disfavour pure vector and pure scalar patterns of stretching. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Gravity acts instantly; there are no waves and orbits don't decay. |
| G7 | Gravity | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy shows a dark shadow inside a bright ring. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | No ringing black holes: gravity acts instantly and nothing rings. |
| G8 | Gravity | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | A spinning mass pulls exactly like a still one; no dragging. |
| G9 | Gravity, Cosmology | The outer parts of galaxies keep turning fast far past their light: the gas's speed stays high where the visible matter has thinned out. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Visible matter gives orbital speeds that fall with distance. |
| G10 | Gravity | The orbit of the Hulse–Taylor pulsar shrinks: its period falls by about 2.4 × 10⁻¹² seconds every second. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Gravity acts instantly and there are no waves to carry energy off, so two bodies keep their orbital period: it predicts no change. Predicts 0 units of 10⁻¹⁵ s/s (measured range -2406 to -2390). |
| G11 | Gravity | A radio signal passing close to the Sun arrives late, by an amount that grows as the signal passes nearer the Sun. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Time is absolute and nothing slows a signal near a mass, so no delay is predicted. Predicts 0 picoseconds (measured range 9850858 to 9851312). |
| G12 | Gravity | A gyroscope orbiting the Earth slowly turns in the plane of its orbit, even with no torque on it. | ![](fit-none.svg) no answer |  |
| G13 | Gravity, Quantum and atomic | Earth's gravity shifts the phase of a neutron's wave: two paths at different heights arrive out of step, and the shift grows as the interferometer is tilted further from level. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | A particle carries no wave, so there are no fringes for gravity to shift. The size of the measured shift does use Newton's potential energy m·g·h. |
| G14 | Gravity, Quantum and atomic | Neutrons held above a mirror by Earth's gravity rise only to set heights: none get through a slit lower than the lowest of them. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | A ball bouncing on a floor can have any height, however small, so every slit would let some through. |
| G15 | Gravity | The Earth and the Moon fall toward the Sun alike, though the Earth holds far more of its mass as the energy that binds it together. | ![](fit-none.svg) no answer |  |
| G16 | Gravity | A neutron star and a white dwarf fall alike toward a third star, though gravity binds the neutron star far more tightly. | ![](fit-none.svg) no answer |  |
| G17 | Gravity | The star S2, orbiting the dark object at the centre of our galaxy, does not close its ellipse: each orbit is turned forward by about 13 arcminutes. | ![](fit-none.svg) no answer |  |
| G18 | Gravity | Light from the star S2 is shifted to the red by about 200 km/s more than its motion explains when it passes closest to the galaxy's centre. | ![](fit-none.svg) no answer | *Provisional target: The papers give f, not km/s; the window is f's range times the 200 km/s scale they quote, and has not been redone from their spectra.* |
| G19 | Gravity | The dark object at the centre of the galaxy M87 shows a dark shadow inside a bright ring about 42 microarcseconds across. | ![](fit-none.svg) no answer |  |
| G20 | Gravity | Matter falling onto the dark object at the centre of our galaxy does not glow as it would on landing on a hard surface. | ![](fit-none.svg) no answer |  |
| G21 | Gravity | The Sun's pull on the planets carries no extra tidal field beyond that of the known bodies: none of the kind the galaxy's pull would add if gravity were changed at weak accelerations. | ![](fit-none.svg) no answer |  |
| G22 | Gravity | After two black holes merge, the new one rings down like a struck bell, fading in a few cycles: about 3.5 cycles in each e-fold of its amplitude. | ![](fit-none.svg) no answer | *Provisional target: The window is propagated from the published 90% intervals as if they were Gaussian, with f and the damping rate taken as independent; the joint posterior has not been read.* |
| G23 | Gravity | The black hole left by the merger GW250114 rings at about 247 Hz. | ![](fit-none.svg) no answer |  |
| G24 | Gravity | The ringing of the black hole left by GW250114 fades by a factor e in about 4.5 milliseconds. | ![](fit-none.svg) no answer |  |
| G25 | Gravity | In disc galaxies the pull felt is fixed by the visible matter alone: one curve links them, bending at about 1.2 × 10⁻¹⁰ m/s². | ![](fit-none.svg) no answer |  |

## Light, the speed limit and moving frames

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| L1 | Spacetime and motion, Light and electromagnetism | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Speeds add without limit. *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet. Its source, Michelson and Morley, Am. J. Sci. 31, 377 (1886), was found on Dec 7, 2026, but the final figure could not be read in the copies reached (the numbers are lost in the scans), and a number that is not confirmed may not decide a score.* |
| L2 | Spacetime and motion | No experiment can tell a moving laboratory from one at rest. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Mechanics is the same in every uniformly moving frame (Galilean relativity), but light's speed changes from frame to frame. |
| L3 | Spacetime and motion | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-adapted.svg) Adapted (forced fit) | Three space directions and absolute time are assumed. |
| L4 | Spacetime and motion | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Gravity acts instantly at any distance. |
| L5 | Spacetime and motion | Moving clocks run slow. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Time and length are absolute. |
| L7 | Spacetime and motion, Particles and nuclei | Mass lost against energy given off: when a silicon or sulfur nucleus gives off gamma rays after taking in a neutron, the mass it loses (weighed in a Penning trap) times c² matches the gamma rays' energy (measured by crystal diffraction). | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Mass is conserved on its own: a body that gives off energy keeps its mass. |
| L8 | Light and electromagnetism, Spacetime and motion | Light's speed is the same in every direction, to 1 part in 10¹⁸. | ![](fit-none.svg) no answer |  |

## Quantum behaviour

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| Q1 | Quantum and atomic | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Ruled out (ruled out as it stands). Measurements don't disturb each other, so order doesn't matter. |
| Q2 | Quantum and atomic | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Ruled out (ruled out as it stands). Particles follow single paths and don't interfere. |
| Q3 | Quantum and atomic | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q5 | Quantum and atomic | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Ruled out (ruled out as it stands). A local classical theory stays within Bell's 2. |
| Q6 | Quantum and atomic | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about quantum measurement. |
| Q7 | Quantum and atomic | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Ruled out (ruled out as it stands). Energy varies continuously. |
| Q8 | Quantum and atomic, Particles and nuclei | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q9 | Quantum and atomic | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Ruled out (ruled out as it stands). Position and momentum can both be exact. |
| Q10 | Quantum and atomic | The results of nine yes-or-no measurements in a square can't all have been fixed in advance: their row and column products beat the limit of 4 that fixed values must keep (contextuality). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Ruled out (ruled out as it stands). Every quantity has a value fixed in advance, so the sum stays within 4. |
| Q11 | Particles and nuclei | The muon's magnetic anomaly, (g − 2)/2, is 0.001 165 920 715 (145). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q12 | Quantum and atomic | Magnetic flux through a superconducting ring comes in steps, and the step is h/2e. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q13 | Quantum and atomic, Light and electromagnetism | Light knocks electrons out of a metal with an energy that rises in step with its frequency, not its brightness, by the same slope for every metal. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| Q14 | Quantum and atomic, Particles and nuclei | X-rays bounced off electrons come back with a longer wavelength, by an amount set only by the angle. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: Compton gives no uncertainty; the window takes ± 0.005 Å from his reading precision and has not been checked against a later measurement.* |
| Q15 | Quantum and atomic | A beam of silver atoms passing through a magnet that pulls harder on one side splits into two separate beams, not a smear. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| Q16 | Quantum and atomic, Light and electromagnetism | One photon at a beam splitter goes one way only: the two exits almost never fire together. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| Q17 | Quantum and atomic | Two levels of hydrogen that the simplest quantum theory puts at the same energy are split: the Lamb shift. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| Q18 | Quantum and atomic | Hydrogen's 1S to 2S line, measured to 15 digits. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| Q19 | Quantum and atomic, Heat and information | The quantum Hall resistance is the same in every material: graphene and gallium arsenide agree to 10⁻¹⁰. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |

## Time, heat and information

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| T2 | Heat and information | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| T3 | Heat and information | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| T4 | Heat and information, Quantum and atomic, Spacetime and motion | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-derived.svg) **Derived** (met) | Motion under Newton's laws runs backward as well as forward: an echo. Two pairs of bodies that haven't met yet are a unit of time later in different cells (one pair has met and one hasn't), and running the motion for −1 undoes the unit exactly, collision and all. Proved for the same two bodies as C1 to C3. Originally from Newton, Principia (1687); Loschmidt (1876) for the reversal argument; Goldstein, Classical Mechanics (1980). Lean: `Theories.NewtonPieces.t4`, `Theories.NewtonPieces.evolve_add`. |
| T5 | Heat and information, Quantum and atomic | A solid's heat capacity falls as it cools, and diamond's is far below that of most solids already at room temperature. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about heat. Classical statistical mechanics built on it gives 3R = 24.94 J/(mol·K), four times too much. *Provisional target: The window is the spread of the samples the NIST Chemistry WebBook lists between 295 and 300 K (6.081 to 6.61 J/(mol·K), re-read Dec 7, 2026), rounded outward. The WebBook gives no uncertainties, DeSorbo's abstract gives one only for the entropy (0.568 ± 0.005 cal per g-atom per kelvin at 298.16 K), and the full papers have not been opened.* |
| T6 | Heat and information, Light and electromagnetism | A black body gives off heat radiation in proportion to the fourth power of its temperature, at a fixed rate per area. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: The ± 0.000 76 is read as one standard deviation; that has not been checked in the paper.* |

## What is conserved

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| C1 | Spacetime and motion | Energy is conserved. | ![](fit-derived.svg) **Derived** (met) | Energy is conserved for conservative forces, stated after Newton from his laws. Proved for two bodies of mass 2 that come together, push each other apart with a force of 4 while they are closer than 1, and fly apart: a body alone keeps its kinetic energy, the total (kinetic plus the push's potential energy) stays the same, and the first body comes in with 9/4 and leaves with 1/4, with no push acting before or after. The potential energy is worked out from the force, not put in by hand. Lean: `Theories.NewtonPieces.c1`, `Theories.NewtonPieces.rel_energy`. |
| C2 | Spacetime and motion | Momentum is conserved. | ![](fit-derived.svg) **Derived** (met) | From the third law. Proved for the same two bodies: the push is equal and opposite, so the total momentum stays the same in all three directions while the first body's changes in the collision. Lean: `Theories.NewtonPieces.c2`, `Theories.NewtonPieces.momentum_eq`. |
| C3 | Spacetime and motion | Angular momentum is conserved. | ![](fit-derived.svg) **Derived** (met) | From central forces: the third law in its strong form (equal, opposite and along the line joining the bodies). Proved for the same two bodies, a unit off the axis: the first body's angular momentum about the origin changes in the collision and the total does not. The bodies collide head on (they share their sideways motion), so the push's direction never turns; a general orbit, such as Kepler's, needs functions the rationals lack. Originally from Newton, Principia (1687), Book I, Prop. 1; Euler (1775) for the general law; Goldstein, Classical Mechanics (1980). Lean: `Theories.NewtonPieces.c3`, `Theories.NewtonPieces.angMom_eq`. |
| C4 | Particles and nuclei, Light and electromagnetism | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |

## The universe as a whole

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| K1 | Cosmology | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K2 | Cosmology | Over the last few billion years the expansion has been speeding up. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K3 | Cosmology, Heat and information, Light and electromagnetism | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | Cosmology | About a quarter of ordinary matter is helium, even in the gas least changed by stars. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K5 | Cosmology | The afterglow is even to a few parts in 100,000, while matter today is clumped into galaxies and clusters, and galaxy surveys see the clumping grow as the universe expands. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Partly derived (partly shown). Jeans (1902) showed with Newtonian gravity that small lumps grow; the history of galaxies needs more. *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Cosmology | Space is flat on the largest scales, to within 1%. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K7 | Cosmology | The afterglow was hotter in the past: gas in a galaxy seen at redshift 0.89 sits in radiation at about 5.1 K, not today's 2.7 K. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K8 | Cosmology | Nearby galaxies recede at about 70 km/s for every megaparsec of distance. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| N1 | Light and electromagnetism, Quantum and atomic | The fine-structure constant at low energy: 1/α. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| N2 | Particles and nuclei | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| N3 | Particles and nuclei | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| N4 | Gravity, Particles and nuclei | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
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
