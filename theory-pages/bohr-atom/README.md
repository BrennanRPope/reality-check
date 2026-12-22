# Reality Check: Bohr's atom (1913)

**Met 1 of 41 in its own domains, of which 1 choice-free · true but not yet in Lean 0 · inputs needed 0 · ruled out 1.**

- **Its domains:** Quantum and atomic (1 of 7 domains). 41 of the 122 targets are in them; the other 81 are shown as "outside its domain" and count neither for nor against it.
- **Whole list: met 1 of 122, of which 1 choice-free · true but not yet in Lean 0 · inputs needed 0 · ruled out 1.** This is the same sheet against every target, whatever it declares, so nothing is hidden.
- **Overlap tier: not asked (it does not claim to unify everything).**

Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). On a goal that can be passed by writing the answer into a piece (marked weak in TARGETS.md, and every derived number), the answer must also say where its pieces are built, or it shows as "met in Lean, pieces written in" and doesn't count; Lean can't check that sentence, so it is printed for readers to judge. "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. "Choice-free" counts the met targets whose proofs do without the axiom of choice, so each could in principle be run to produce what it promises. Lean works it out from the proofs, and it changes nothing about what is met. A theory is graded on the domains it claims to cover ([how domains work](https://github.com/BrennanRPope/reality-check/blob/main/docs/DOMAINS.md)). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by the Theory pages workflow from [the answer sheet](../../Theories/BohrModel.lean).

Bohr's model of the atom: electrons on circular orbits with angular momentum in whole steps of ħ, jumping between them by emitting light. It explains hydrogen's discrete levels and spectrum, borrows the rest from classical physics, and fails beyond hydrogen-like atoms. Sources: Bohr, On the Constitution of Atoms and Molecules (1913); Pais, Niels Bohr's Times (1991).

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label, in its own domains.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 1 | fully proved in Lean from the theory's own starting points (on a goal that can be met by writing the answer in, only when the answer says where its pieces are built); the only label that counts | 1 proved in Lean |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 0 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here |  |
| ![](fit-partlyDerived.svg) | **Partly derived** | 0 | some steps are the theory's own (in Lean, or checked by a script); the rest is open. Includes a goal met in Lean with its pieces written in |  |
| ![](fit-input.svg) | **Input** | 0 | a measured constant the theory takes as given, not claimed as a prediction |  |
| ![](fit-adapted.svg) | **Adapted** | 1 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 1 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 0 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess |  |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 1 | the theory gets it wrong: it predicts something outside what was measured | 1 ruled out as it stands |
| ![](fit-notYet.svg) | **Not yet** | 17 | nothing yet | 17 not yet |
| ![](fit-none.svg) | no answer | 21 | | |
| ![](fit-outside.svg) | Outside its domain | 81 | not in a domain the theory claims to cover: not counted for or against it | |

## Domains

A theory is graded on the targets in the domains it declares. The count beside each domain is how many targets it holds (a target can sit in more than one), so a small declared domain shows as a small test.

| Domain | Targets in it | Declared by this theory | Met | Not yet in Lean | Ruled out |
|---|---|---|---|---|---|
| Gravity | 33 | no | outside | outside | outside |
| Light and electromagnetism | 10 | no | outside | outside | outside |
| Quantum and atomic | 41 | **yes** | 1 | 0 | 1 |
| Particles and nuclei | 33 | no | outside | outside | outside |
| Heat and information | 15 | no | outside | outside | outside |
| Cosmology | 14 | no | outside | outside | outside |
| Spacetime and motion | 12 | no | outside | outside | outside |

## Matter and particles

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| M1 | Particles and nuclei | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M2 | Particles and nuclei, Quantum and atomic | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-notYet.svg) Not yet | Says nothing about this. *Provisional target: The tolerance 1/20 is looser than every limit Norman et al. list for manganese-56 (their Table II, read on Dec 7, 2026 in the Berkeley preprint of the letter, LBL-24562: bounds of 0.0068 to 0.035 over 0.3 to 45 half-lives). The scan loses the form of their Eq. 2, which those bounds are stated in, and the published letter (Phys. Rev. Lett. 60, 2246) was not opened, so the tolerance is not yet set by the rule.* |
| M4 | Particles and nuclei | Every particle that exists alone carries a whole number of electron charges. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M5 | Quantum and atomic, Particles and nuclei | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M6 | Quantum and atomic, Particles and nuclei | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M7 | Quantum and atomic, Particles and nuclei | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M8 | Particles and nuclei | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M9 | Particles and nuclei | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M10 | Particles and nuclei | No particle carrying a fraction of the electron's charge has ever been found free, though high-energy collisions throw out narrow jets of particles. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M11 | Particles and nuclei, Quantum and atomic | The proton has a size: its charge radius is 0.841 fm. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| M12 | Particles and nuclei, Cosmology | The universe holds far more matter than antimatter. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M13 | Particles and nuclei | There are three kinds of light neutrino, no more. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M14 | Particles and nuclei | Neutrinos change kind in flight: only about a third of the neutrinos reaching us from the Sun are still the electron kind they were made as. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| M15 | Particles and nuclei | A free neutron lives about a quarter of an hour on average before it decays. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M16 | Particles and nuclei | Of all nuclei, nickel-62 holds its parts most tightly: no other nucleus has a larger binding energy per nucleon. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M17 | Particles and nuclei | Almost all of an atom's mass and positive charge sit in a tiny centre: alpha particles fired at gold foil mostly pass straight through, and a few bounce back. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: The paper gives no error bars. The window takes 20% at 1σ, from the authors' own corrections of up to 20% to the counts, and has not been checked against a modern reanalysis.* |
| M18 | Quantum and atomic, Particles and nuclei | The elements can be counted: the square root of each element's sharpest X-ray frequency rises by the same step from one element to the next. | ![](fit-none.svg) no answer | *Provisional target: Moseley gives no error bars; the window of ±2% is set from the scatter of his steps and has not been checked against a modern table.* |
| M19 | Quantum and atomic | The elements repeat in periods: the energy to pull one electron off a neutral atom falls by more than half from certain elements to the next one, and the sixth such element is number 86. | ![](fit-none.svg) no answer |  |
| M20 | Heat and information, Quantum and atomic | Gases combine in whole-number volumes: two volumes of hydrogen join one of oxygen to make water. | ![](fit-none.svg) no answer | *Provisional target: The 1% is the measurement's spread as Gay-Lussac reports it, read as 1σ; it has not been checked against a modern gas analysis.* |
| M21 | Quantum and atomic | It takes 24.587 electronvolts to pull one electron off a helium atom, more than for any other atom. | ![](fit-none.svg) no answer |  |
| M22 | Quantum and atomic | The hydrogen molecule takes 4.478 electronvolts to break into two atoms: chemistry's simplest bond. | ![](fit-none.svg) no answer |  |
| M23 | Heat and information | Ice, liquid water and water vapour can sit together at one pressure only: 611.657 pascals. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M24 | Quantum and atomic, Heat and information | Atoms in a silicon crystal sit in a lattice that repeats every 0.543 nanometres. | ![](fit-none.svg) no answer |  |
| M25 | Quantum and atomic, Heat and information | Silicon resists being squeezed: its bulk modulus is about 98 gigapascals. | ![](fit-none.svg) no answer | *Provisional target: Neither source's uncertainty has been read; the window is set wide enough to hold both values.* |
| M26 | Quantum and atomic, Heat and information | Turning solid silicon into separate atoms takes about 450 kilojoules per mole. | ![](fit-none.svg) no answer | *Provisional target: The table's ± 8 is read as one standard deviation; that has not been checked in the source.* |
| M27 | Heat and information | Every dilute gas gives the same gas constant: helium and argon agree to a few parts per million. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| M28 | Quantum and atomic, Heat and information | A flawless sheet of graphene is the strongest material measured: it breaks at a tension of about 42 newtons per metre (about 130 gigapascals). | ![](fit-none.svg) no answer | *Provisional target: The paper does not say whether its ± 4 N/m is one standard deviation; the window reads it as one. The supporting material, where it may be defined, was not opened.* |
| M29 | Heat and information | Water has a critical point: above about 647 K no pressure turns its vapour into a separate liquid. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |

## Forces

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| F1 | Light and electromagnetism | Charges pull or push as 1/r², and the ratio of the electric and magnetic units of charge, found with circuits alone, equals light's speed. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Unproven. Uses Coulomb's law from classical electromagnetism. *Provisional target: The 3 × 10⁻¹⁵ is confirmed (Williams, Faller and Hill's q ± 2σ is −3.5 to +8.9 × 10⁻¹⁶, which over a factor 10 in distance moves the force by up to 2.0 × 10⁻¹⁵, rounded outward). The 10⁻⁴ is not: it is Rosa and Dorsey's own claimed accuracy, and their value lies 2.7 parts in 10⁴ below today's c, so the tolerance waits on a corrected figure for the ratio of the units.* |
| F2 | Particles and nuclei | Beta decay and muon decay tell left from right: electrons from polarized cobalt-60 nuclei leave mostly against the nuclear spin, and the electrons from muon decay are not mirror-symmetric either. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F3 | Particles and nuclei | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F4 | Particles and nuclei | Particles of whole spin are seen in each force studied at short range: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F5 | Particles and nuclei | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F6 | Particles and nuclei | The long-lived neutral kaon sometimes decays to two pions. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| F7 | Particles and nuclei | The neutron shows no electric dipole: its charges are spread evenly to better than 10⁻²⁶ e·cm. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| F8 | Particles and nuclei | The electron shows no electric dipole: /d_e/ is below 4.1 × 10⁻³⁰ e·cm. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| F9 | Quantum and atomic, Light and electromagnetism | Two bare, uncharged metal plates close together pull on each other, more strongly than 1/d⁴ would let any leftover charge explain away. | ![](fit-none.svg) no answer |  |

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
| G12 | Gravity | A gyroscope orbiting the Earth slowly turns in the plane of its orbit, even with no torque on it. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G13 | Gravity, Quantum and atomic | Earth's gravity shifts the phase of a neutron's wave: two paths at different heights arrive out of step, and the shift grows as the interferometer is tilted further from level. | ![](fit-notYet.svg) Not yet | Orbits with fixed steps, not waves: it gives no phase to a free neutron. |
| G14 | Gravity, Quantum and atomic | Neutrons held above a mirror by Earth's gravity rise only to set heights: none get through a slit lower than the lowest of them. | ![](fit-notYet.svg) Not yet | Not worked out here. The model's rule of whole-number steps was made for orbits in an atom. |
| G15 | Gravity | The Earth and the Moon fall toward the Sun alike, though the Earth holds far more of its mass as the energy that binds it together. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G16 | Gravity | A neutron star and a white dwarf fall alike toward a third star, though gravity binds the neutron star far more tightly. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G17 | Gravity | The star S2, orbiting the dark object at the centre of our galaxy, does not close its ellipse: each orbit is turned forward by about 13 arcminutes. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G18 | Gravity | Light from the star S2 is shifted to the red by about 200 km/s more than its motion explains when it passes closest to the galaxy's centre. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: The papers give f, not km/s; the window is f's range times the 200 km/s scale they quote, and has not been redone from their spectra.* |
| G19 | Gravity | The dark object at the centre of the galaxy M87 shows a dark shadow inside a bright ring about 42 microarcseconds across. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G20 | Gravity | Matter falling onto the dark object at the centre of our galaxy does not glow as it would on landing on a hard surface. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G21 | Gravity | The Sun's pull on the planets carries no extra tidal field beyond that of the known bodies: none of the kind the galaxy's pull would add if gravity were changed at weak accelerations. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G22 | Gravity | After two black holes merge, the new one rings down like a struck bell, fading in a few cycles: about 3.5 cycles in each e-fold of its amplitude. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: The window is propagated from the published 90% intervals as if they were Gaussian, with f and the damping rate taken as independent; the joint posterior has not been read.* |
| G23 | Gravity | The black hole left by the merger GW250114 rings at about 247 Hz. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G24 | Gravity | The ringing of the black hole left by GW250114 fades by a factor e in about 4.5 milliseconds. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G25 | Gravity | In disc galaxies the pull felt is fixed by the visible matter alone: one curve links them, bending at about 1.2 × 10⁻¹⁰ m/s². | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G26 | Gravity, Spacetime and motion | Thousands of asteroids share Jupiter's orbit in two swarms that swing about points 60° ahead of and behind the planet. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: No observed centre with an error bar was found; the window is the hull of the families' mean angles in both swarms, and a centre at 60° sits on its lower edge.* |
| G27 | Gravity | The Sun falls as any body would, though its own gravity binds it: Mercury's orbit shows no sign of the difference Nordtvedt pointed out, to about 1 part in 10⁴. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: The paper calls its ± a formal uncertainty and gives no confidence level; the window reads it as one standard deviation.* |
| G28 | Gravity | The strength of gravity does not drift: G changes by less than 4 parts in 10¹⁴ per year. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: The paper states an upper limit only; the lower edge is set from its 2σ spread of 5.0 × 10⁻¹⁴ about zero.* |
| G29 | Gravity | In the double pulsar, two neutron stars 2.45 hours apart spiral together as gravitational waves carry energy away: the orbit's period shortens by 1.25 × 10⁻¹² seconds every second. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G30 | Gravity | The first black-hole merger heard, GW150914, rose in pitch at the rate set by a chirp mass of about 30 suns. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G31 | Gravity | GW150914 sent out about three suns' worth of energy as gravitational waves in a fraction of a second. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| G32 | Gravity, Cosmology | In the Bullet Cluster two clusters passed through each other and left their hot gas behind: the mass that bends light follows the galaxies, not the gas, which holds most of the visible mass. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: The paper does not label its errors; the window reads them as one standard deviation.* |

## Light, the speed limit and moving frames

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| L1 | Spacetime and motion, Light and electromagnetism | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet. Its source, Michelson and Morley, Am. J. Sci. 31, 377 (1886), was found on Dec 7, 2026, but the final figure could not be read in the copies reached (the numbers are lost in the scans), and a number that is not confirmed may not decide a score.* |
| L2 | Spacetime and motion | No experiment can tell a moving laboratory from one at rest. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| L3 | Spacetime and motion | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Unproven. Takes three-dimensional space from classical physics. |
| L4 | Spacetime and motion | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| L5 | Spacetime and motion | Moving clocks run slow. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| L7 | Spacetime and motion, Particles and nuclei | Mass lost against energy given off: when a silicon or sulfur nucleus gives off gamma rays after taking in a neutron, the mass it loses (weighed in a Penning trap) times c² matches the gamma rays' energy (measured by crystal diffraction). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| L8 | Light and electromagnetism, Spacetime and motion | Light's speed is the same in every direction, to 1 part in 10¹⁸. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |

## Quantum behaviour

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| Q1 | Quantum and atomic | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-notYet.svg) Not yet | No operators; orbits are classical paths. |
| Q2 | Quantum and atomic | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q3 | Quantum and atomic | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q5 | Quantum and atomic | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q6 | Quantum and atomic | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q7 | Quantum and atomic | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-derived.svg) **Derived** (met, choice-free) | Proved from Bohr's two conditions on a circular orbit: the Coulomb pull is the centripetal force (m·v²/r = k/r²) and the angular momentum is a whole number of ħ (m·v·r = n·ħ). Lean solves them, v = k/(nħ) and r = n²ħ²/(mk), so the orbit's energy m·v²/2 − k/r is −m·k²/(2n²ħ²); the model's bound energies are the energies of these orbits, and they are exactly the levels. The levels then rise in steps, stay below zero, crowd up to it, and their gaps follow 1 − 1/n² exactly. Atomic units (m = k = ħ = 1, hartrees): the goal is about ratios. The two conditions are Bohr's postulates, not derived from anything deeper. Originally from Bohr, Philosophical Magazine 26 (1913). Pieces built: the levels are the energies of Bohr's circular orbits, solved in Lean from his two conditions (the theory's starting postulates) in Hydrogen.bohr_energy. Lean: `Theories.Bohr.q7`, `RealityCheck.Hydrogen.bohr_energy`, `RealityCheck.Hydrogen.bohrBound_iff`. |
| Q8 | Quantum and atomic, Particles and nuclei | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q9 | Quantum and atomic | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-ruledOut.svg) Ruled out (ruled out as it stands) | Orbits have exact positions and momenta. |
| Q10 | Quantum and atomic | The results of nine yes-or-no measurements in a square can't all have been fixed in advance: their row and column products beat the limit of 4 that fixed values must keep (contextuality). | ![](fit-notYet.svg) Not yet | Says nothing about this: the model has orbits, not measurements that can be made together. |
| Q11 | Particles and nuclei | The muon's magnetic anomaly, (g − 2)/2, is 0.001 165 920 715 (145). | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| Q12 | Quantum and atomic | Magnetic flux through a superconducting ring comes in steps, and the step is h/2e. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| Q13 | Quantum and atomic, Light and electromagnetism | Light knocks electrons out of a metal with an energy that rises in step with its frequency, not its brightness, by the same slope for every metal. | ![](fit-none.svg) no answer |  |
| Q14 | Quantum and atomic, Particles and nuclei | X-rays bounced off electrons come back with a longer wavelength, by an amount set only by the angle. | ![](fit-none.svg) no answer | *Provisional target: Compton gives no uncertainty; the window takes ± 0.005 Å from his reading precision and has not been checked against a later measurement.* |
| Q15 | Quantum and atomic | A beam of silver atoms passing through a magnet that pulls harder on one side splits into two separate beams, not a smear. | ![](fit-none.svg) no answer |  |
| Q16 | Quantum and atomic, Light and electromagnetism | One photon at a beam splitter goes one way only: the two exits almost never fire together. | ![](fit-none.svg) no answer |  |
| Q17 | Quantum and atomic | Two levels of hydrogen that the simplest quantum theory puts at the same energy are split: the Lamb shift. | ![](fit-none.svg) no answer |  |
| Q18 | Quantum and atomic | Hydrogen's 1S to 2S line, measured to 15 digits. | ![](fit-none.svg) no answer |  |
| Q19 | Quantum and atomic, Heat and information | The quantum Hall resistance is the same in every material: graphene and gallium arsenide agree to 10⁻¹⁰. | ![](fit-none.svg) no answer |  |
| Q20 | Quantum and atomic | The Josephson voltage is the same in every junction: two very different junctions under the same microwaves give the same voltage to 2 parts in 10¹⁶. | ![](fit-none.svg) no answer | *Provisional target: The exponent of the bound was read in the Stony Brook record of the same work (OSTI 5208464), not in the letter itself, and no confidence level was found.* |
| Q21 | Quantum and atomic | Electrons passing through mercury vapour lose energy only in steps of about 4.9 electronvolts, and the atoms then give off ultraviolet light at 253.7 nm, whose photons carry that energy. | ![](fit-none.svg) no answer | *Provisional target: Neither the 1914 value nor the modern mean spacing comes with an error; the window is the hull of the two readings, with 0.1 V allowed above Franck and Hertz's 4.9.* |
| Q22 | Quantum and atomic | Electrons bounce off a crystal as waves: at 54 electronvolts the angles they leave nickel at give a wavelength of about 0.167 nanometres, the h/p de Broglie proposed. | ![](fit-none.svg) no answer | *Provisional target: No error is stated in what was read; the window takes ± 3%, the largest spread the reanalysis reports between beams. The 1927 papers' own tables were not opened.* |

## Time, heat and information

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| T2 | Heat and information | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| T3 | Heat and information | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| T4 | Heat and information, Quantum and atomic, Spacetime and motion | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-notYet.svg) Not yet | Says nothing about this. |
| T5 | Heat and information, Quantum and atomic | A solid's heat capacity falls as it cools, and diamond's is far below that of most solids already at room temperature. | ![](fit-notYet.svg) Not yet | Einstein's 1907 quantum solid is older than this model and is not part of it. *Provisional target: The window is the spread of the samples the NIST Chemistry WebBook lists between 295 and 300 K (6.081 to 6.61 J/(mol·K), re-read Dec 7, 2026), rounded outward. The WebBook gives no uncertainties, DeSorbo's abstract gives one only for the entropy (0.568 ± 0.005 cal per g-atom per kelvin at 298.16 K), and the full papers have not been opened.* |
| T6 | Heat and information, Light and electromagnetism | A black body gives off heat radiation in proportion to the fourth power of its temperature, at a fixed rate per area. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. *Provisional target: The ± 0.000 76 is read as one standard deviation; that has not been checked in the paper.* |

## What is conserved

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| C1 | Spacetime and motion | Energy is conserved. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Unproven. Taken from classical mechanics. |
| C2 | Spacetime and motion | Momentum is conserved. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Unproven. Taken from classical mechanics. |
| C3 | Spacetime and motion | Angular momentum is conserved. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Unproven. Taken from classical mechanics, with the angular momentum quantized. |
| C4 | Particles and nuclei, Light and electromagnetism | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Unproven. Taken from classical electromagnetism. |

## The universe as a whole

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| K1 | Cosmology | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K2 | Cosmology | Over the last few billion years the expansion has been speeding up. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K3 | Cosmology, Heat and information, Light and electromagnetism | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | Cosmology | About a quarter of ordinary matter is helium, even in the gas least changed by stars. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K5 | Cosmology | The afterglow is even to a few parts in 100,000, while matter today is clumped into galaxies and clusters, and galaxy surveys see the clumping grow as the universe expands. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Cosmology | Space is flat on the largest scales, to within 1%. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K7 | Cosmology | The afterglow was hotter in the past: gas in a galaxy seen at redshift 0.89 sits in radiation at about 5.1 K, not today's 2.7 K. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: Not yet. Says nothing about this. |
| K8 | Cosmology | Nearby galaxies recede at about 70 km/s for every megaparsec of distance. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |
| K9 | Cosmology, Quantum and atomic | The fine-structure constant was the same in galaxies seen at redshifts 2.5 to 9.5 as it is today, to about 1 part in 10⁴. | ![](fit-none.svg) no answer |  |
| K10 | Cosmology | Galaxies sit a little more often at one spacing, left by sound in the early universe. At redshift 0.93 that spacing, measured across the sky and along the line of sight, gives the two distances in the ratio 1.22. | ![](fit-outside.svg) Outside its domain | Not counted. The sheet's own answer: no answer. |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| N1 | Light and electromagnetism, Quantum and atomic | The fine-structure constant at low energy: 1/α. | ![](fit-adapted.svg) Adapted (forced fit) | Built from the measured charge and Planck's constant. |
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
