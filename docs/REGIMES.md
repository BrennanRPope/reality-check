# Regimes: the checks on a grid, so the gaps show

Written by `scripts/regimes.py` from the Lean lists, the sample sheets and the placements in that script; edit the script, not this page.

![The targets placed on a grid of regimes: slow or fast, classical or quantum, with or without gravity, plus many bodies and the whole universe](regimes-grid.svg)

Added Dec 5, 2026, on the owner's yes to: "map the checks onto a regime grid so you can see the gaps." This page changes no target, goal or score. It is a second way to look at the same 122 targets and 3 overlap requirements.

A domain in [DOMAINS.md](DOMAINS.md) is a subject: gravity, light, particles. A **regime** is a place in nature, set by how fast, how small and how heavy things are. Theories are built for regimes, and the famous open problems sit where regimes meet. So the grid answers a question the domains can't: in which parts of nature does the list hold measurements, and in which does it hold none?

## The axes

Three yes-or-no questions about the experiment, one for each of three constants of nature:

| Axis | The constant | "No" means | "Yes" means |
|---|---|---|---|
| Speed | c, the speed of light | everything is slow, and the result would be the same if light were infinitely fast | something moves near c, or mass turns to energy, or an effect of size v²/c² or GM/rc² is itself what is measured |
| Action | ħ, Planck's constant | large and classical: the result would be the same if ħ were zero | the result needs quanta: one particle interfering, discrete states, spin, chance, entanglement |
| Gravity | G, Newton's constant | gravity plays no part in the result | gravity is what is measured |

Three questions make eight cells, the corners of a cube. Each corner is named here by the constants that matter in it: none, c, ħ, G, c ħ, c G, ħ G and c ħ G.

**Why these three.** Each constant marks a border that experiments found: below it the older, simpler description works, and past it it fails. They are also the three that the leading theories are built on. The picture is known as the cube of theories, or the cGh cube. L. B. Okun's note "Cube or hypercube of natural units" (arXiv hep-ph/0112339, 2001; in the Marinov memorial volume, World Scientific 2002) traces it to a 1928 article by Gamow, Ivanenko and Landau and says Bronstein (1933, 1936) and Zelmanov (1967, 1969) developed it. That credit was checked against Okun's note only; the earlier papers were not re-opened.

**Two regimes that are not on the cube.** The cube has no place for two things the list measures, so they get boxes of their own beside it:

- **Many bodies: heat and number.** Entropy, heat and the cost of erasing are about very many parts at a temperature. The constant is Boltzmann's k. Okun's note points out that Planck's natural units were four (h, c, G and k), which is why its title asks "cube or hypercube". Here it is kept as one box and not a fourth axis, because the list has only a handful of thermal targets and doubling the grid to sixteen cells would leave most of them empty for no gain.
- **The whole universe: cosmic size.** Cosmology is a regime of size, with no constant of its own: the same laws, asked about everything at once, where only the sky can be the experiment.

**What the grid does not show: energy.** Energy is not an axis here, and c and ħ together do not stand in for it. The c ħ cell runs from one cold electron in a trap (Q8) to the Higgs boson at 125 GeV (N6), and the grid draws all of that as one box. Inside it the forces change with energy: the strong force is weak at high energy (F3) and strong at low energy, where it binds quarks (M10), and no laboratory collision has been made above about 14,000 GeV. So the count for c ħ does not say the cell is evenly covered. The same holds for gravity: the c G cell holds weak fields (the Sun, the Earth) and strong ones (merging neutron stars, a black hole's shadow) in one box. A ladder of energy inside c ħ, and of field strength inside c G, would show this. Neither is drawn.

## The rule for placing a target

1. **Place by the regime of the experiment that measured it, not by which theory explains it.** Mercury's orbit (G4) is in c G because the measured excess vanishes if c is infinite, not because general relativity explains it.
2. **A constant counts only if the result depends on it.** Photons move at c, but two photons leaving a beam splitter together (M7) would do the same at any speed, so that is not a test of c. An atomic clock is a quantum device, but a clock compared at two heights (G5) tests gravity and c, and the atoms only keep time.
3. **A target can sit in more than one cell** when its cited measurements do (M24, M25, M26, M28, G32, L3, Q12, Q19, Q20, T4, T5, T6, K3, K9 do).
4. **Never place to help or hurt a theory**, the same rule as for domains.
5. **Say when it is a judgment call.** 68 of the 122 placements carry a reason below. They are a first pass by one reader, open to correction.

## The count

Ten boxes: the eight cells of the cube and the two beside it.

| | All ten | The cube's eight | Which |
|---|---|---|---|
| Has met targets | 9 | 7 | none, c, G, c G, ħ, c ħ, ħ G, many, cosmos |
| Measured checks, none met | 0 | 0 | none |
| Consistency requirements only | 1 | 1 | c ħ G |
| Empty | 0 | 0 | none |

## Coverage, cell by cell

**Claimed by** is worked out from each sheet's declared domains: a sheet claims a cell when some target placed there carries a domain the sheet declares, or when the sheet claims to unify. **Met** counts only typed Lean proofs, as everywhere in Reality Check.

| Cell | What it is | Measured checks | Consistency requirements | Status | Claimed by | Met there |
|---|---|---|---|---|---|---|
| **none** | Slow, classical, no gravity: everyday motion; none of c, ħ, G | 2: M17, C3 | none | has met targets | Newton's mechanics and gravity; Special relativity with Maxwell's electromagnetism; General relativity; The Standard Model; Standard Model + general relativity; String theory; Loop quantum gravity | Newton's mechanics and gravity (1687): C3; Special relativity with Maxwell's electromagnetism (1905): C3; Quantum mechanics (1925–1932): C3; The Standard Model (quantum field theory): C3; Standard Model + general relativity: C3 |
| **c** | c matters, classical, no gravity: near light speed; fields and light | 7: F1, L1, L2, L3, L4, L5, L8 | none | has met targets | Newton's mechanics and gravity; Maxwell's electromagnetism; Special relativity with Maxwell's electromagnetism; General relativity; The Standard Model; Standard Model + general relativity; String theory; Loop quantum gravity | Maxwell's electromagnetism (1865): F1; Special relativity with Maxwell's electromagnetism (1905): F1, L1, L2, L4, L5; General relativity (1915): L1, L2, L5; The Standard Model (quantum field theory): F1, L1, L2, L4, L5; Standard Model + general relativity: F1, L1, L2, L4, L5 |
| **G** | Slow, classical, gravity: falling, orbits, weak gravity | 8: G1, G2, G9, G21, G25, G26, G28, N4 | none | has met targets | Newton's mechanics and gravity; Special relativity with Maxwell's electromagnetism; General relativity; The Standard Model; ΛCDM, the standard model of cosmology; Standard Model + general relativity; String theory; Loop quantum gravity | Newton's mechanics and gravity (1687): G1, G2; General relativity (1915): G1, G2; Standard Model + general relativity: G1, G2 |
| **c G** | c matters, classical, gravity: light and clocks in gravity; waves | 23: G3, G4, G5, G6, G7, G8, G10, G11, G12, G15, G16, G17, G18, G19, G20, G22, G23, G24, G27, G29, G30, G31, G32 | none | has met targets | Newton's mechanics and gravity; General relativity; ΛCDM, the standard model of cosmology; Standard Model + general relativity; String theory; Loop quantum gravity | General relativity (1915): G3, G4, G5, G6, G8, G10, G11; Standard Model + general relativity: G3, G4, G5, G6, G8, G10, G11 |
| **ħ** | Slow, quantum, no gravity: atoms, single quanta, interference | 30: M4, M5, M6, M7, M18, M19, M24, M25, M26, M28, Q1, Q2, Q3, Q5, Q6, Q7, Q9, Q10, Q12, Q13, Q15, Q16, Q19, Q20, Q21, Q22, T4, T5, N1, N2 | none | has met targets | Newton's mechanics and gravity; Maxwell's electromagnetism; Special relativity with Maxwell's electromagnetism; Bohr's atom; General relativity; Quantum mechanics; The Standard Model; Standard Model + general relativity; String theory; Loop quantum gravity | Newton's mechanics and gravity (1687): T4; Maxwell's electromagnetism (1865): T4; Special relativity with Maxwell's electromagnetism (1905): T4; Bohr's atom (1913): Q7; Quantum mechanics (1925–1932): M5, M7, Q1, Q2, Q3, Q5, Q6, Q7, Q9, Q10, Q12, T4; The Standard Model (quantum field theory): M5, M6, M7, Q1, Q2, Q3, Q5, Q7, Q10, Q12, T4; Standard Model + general relativity: M5, M6, M7, Q1, Q2, Q3, Q5, Q7, Q10, Q12, T4 |
| **c ħ** | c matters, quantum, no gravity: particles made, destroyed, decaying | 35: M1, M2, M8, M9, M10, M11, M13, M14, M15, M16, M21, M22, F2, F3, F4, F5, F6, F7, F8, F9, L3, L7, Q8, Q11, Q14, Q17, Q18, T4, T6, C1, C2, C4, K9, N3, N6 | none | has met targets | Newton's mechanics and gravity; Maxwell's electromagnetism; Special relativity with Maxwell's electromagnetism; Bohr's atom; General relativity; Quantum mechanics; The Standard Model; ΛCDM, the standard model of cosmology; Standard Model + general relativity; String theory; Loop quantum gravity | Newton's mechanics and gravity (1687): T4, C1, C2; Maxwell's electromagnetism (1865): T4; Special relativity with Maxwell's electromagnetism (1905): L7, T4, C1, C2; General relativity (1915): L7; Quantum mechanics (1925–1932): M2, T4, C1, C2; The Standard Model (quantum field theory): M1, M8, F4, F5, L7, T4, C1, C2, C4; Standard Model + general relativity: M1, M8, F4, F5, L7, T4, C1, C2, C4 |
| **ħ G** | Slow, quantum, gravity: quantum matter falling in gravity | 2: G13, G14 | none | has met targets | Newton's mechanics and gravity; Bohr's atom; General relativity; Quantum mechanics; The Standard Model; Standard Model + general relativity; String theory; Loop quantum gravity | Quantum mechanics (1925–1932): G13, G14 |
| **c ħ G** | c matters, quantum, gravity: black hole insides; first instant | 0: none | O1, O2, O3 | consistency requirements only | String theory; Loop quantum gravity | none |
| **many** | Many bodies: heat and number: entropy, heat, statistics (Boltzmann's k) | 16: M20, M23, M24, M25, M26, M27, M28, M29, Q12, Q19, Q20, T2, T3, T5, T6, K3 | O3 | has met targets | Maxwell's electromagnetism; Special relativity with Maxwell's electromagnetism; Bohr's atom; Quantum mechanics; The Standard Model; ΛCDM, the standard model of cosmology; Standard Model + general relativity; String theory; Loop quantum gravity | Quantum mechanics (1925–1932): Q12; The Standard Model (quantum field theory): Q12; ΛCDM, the standard model of cosmology: K3; Standard Model + general relativity: Q12 |
| **cosmos** | The whole universe: cosmic size: the sky as a whole; the horizon scale | 13: M12, G32, K1, K2, K3, K4, K5, K6, K7, K8, K9, K10, N5 | O2 | has met targets | Newton's mechanics and gravity; Maxwell's electromagnetism; Special relativity with Maxwell's electromagnetism; Bohr's atom; General relativity; Quantum mechanics; The Standard Model; ΛCDM, the standard model of cosmology; Standard Model + general relativity; String theory; Loop quantum gravity | ΛCDM, the standard model of cosmology: K1, K3, K5, K7; Standard Model + general relativity: K5, K7 |

Met counts per theory per cell (blank where a theory has met nothing there):

| Theory | none | c | G | c G | ħ | c ħ | ħ G | c ħ G | many | cosmos | All cells |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Newton's mechanics and gravity (1687) | 1 | · | 2 | · | 1 | 3 | · |  |  | · | 6 |
| Maxwell's electromagnetism (1865) |  | 1 |  |  | 1 | 1 |  |  | · | · | 2 |
| Special relativity with Maxwell's electromagnetism (1905) | 1 | 5 | · |  | 1 | 4 |  |  | · | · | 10 |
| Bohr's atom (1913) |  |  |  |  | 1 | · | · |  | · | · | 1 |
| General relativity (1915) | · | 3 | 2 | 7 | · | 1 | · |  |  | · | 13 |
| Quantum mechanics (1925–1932) | 1 |  |  |  | 12 | 4 | 2 |  | 1 | · | 18 |
| The Standard Model (quantum field theory) | 1 | 5 | · |  | 11 | 9 | · |  | 1 | · | 25 |
| ΛCDM, the standard model of cosmology |  |  | · | · |  | · |  |  | 1 | 4 | 4 |
| Standard Model + general relativity | 1 | 5 | 2 | 7 | 11 | 9 | · |  | 1 | 2 | 36 |
| String theory | · | · | · | · | · | · | · | · | · | · | 0 |
| Loop quantum gravity | · | · | · | · | · | · | · | · | · | · | 0 |

A dot is a cell the sheet claims and has met nothing in. A target placed in two cells is counted in both, so a row can add up to more than the last column.

In the one cell with no measured check, c ħ G, only the sheets that claim to unify are shown as claiming, because a claim to unify is a claim on every cell. Standard Model + general relativity declares all seven domains, but there is no target there to grade it on, and the pair is known not to fit together where gravity and quanta meet. In ħ G the two neutron targets carry the gravity and the quantum tags, so every sheet that declares either is graded there.

Three things stand out:

- **Claiming by subject reaches cells a theory was never built for.** Newton's sheet declares gravity and motion, so it is graded on light bending past the Sun (c G) and on Compton scattering (c ħ). That is how the scoring is meant to work: Newton's laws do speak about gravity and motion everywhere, and they are wrong there. But it shows that a domain is not a regime.
- **A theory can meet a target in a cell far from home.** Newton's two met targets, energy and momentum conservation (C1, C2), are placed in c ħ, because the cited tests are event by event in Compton scattering. The proofs are about Newton's own collisions. The statement holds in every cell; the placement only says where it was measured.
- **No sheet has met anything in .** Those boxes hold measured checks and no Lean proof from any sample theory yet.

## Every target and its cell

| Id | What is observed | Domains | Cell | Why there, when it is a judgment call |
|---|---|---|---|---|
| M1 | Ordinary matter lasts | Particles and nuclei | c ħ |  |
| M2 | Unstable particles decay at random with a fixed half-life | Particles and nuclei, Quantum and atomic | c ħ | Nuclei at rest, but the decay is a weak-force process that makes a fast electron and a neutrino. The chance element alone would put it in ħ. |
| M4 | Every particle that exists alone carries a whole number of electron charges | Particles and nuclei | ħ | Bulk gas in a resonator and slow neutrons in a beam: slow, and what is counted is charge in whole steps on atoms and neutrons. The reading about quarks belongs to M10. |
| M5 | Matter particles have spin one half | Quantum and atomic, Particles and nuclei | ħ |  |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch | Quantum and atomic, Particles and nuclei | ħ |  |
| M7 | Particles of one kind are identical | Quantum and atomic, Particles and nuclei | ħ | Cold atoms are slow. The two-photon test uses light, but light's speed plays no part in the result, so it is not counted as a c test. |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light | Particles and nuclei | c ħ | The trap holds a slow antiproton, but antiprotons exist only by making pairs at energies above their rest mass, so the experiment sits on an accelerator. |
| M9 | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV | Particles and nuclei | c ħ |  |
| M10 | No particle carrying a fraction of the electron's charge has ever been found free, though high-energy collisions throw out narrow jets of particles | Particles and nuclei | c ħ |  |
| M11 | The proton has a size | Particles and nuclei, Quantum and atomic | c ħ | Laser spectroscopy of an atom, but the atom is made with a muon beam and the measured shift (the Lamb shift) is zero without c. |
| M12 | The universe holds far more matter than antimatter | Particles and nuclei, Cosmology | cosmos | Read from the sky as a whole (the afterglow and primordial deuterium). The cause lies in c ħ, but no experiment there measures it. |
| M13 | There are three kinds of light neutrino, no more | Particles and nuclei | c ħ |  |
| M14 | Neutrinos change kind in flight | Particles and nuclei | c ħ | Neutrinos made in the Sun's core and caught one at a time: particles made and destroyed, moving at very nearly c. The Sun's size and density matter, but its gravity does not. |
| M15 | A free neutron lives about a quarter of an hour on average before it decays | Particles and nuclei | c ħ | Slow neutrons, but the decay is a weak-force process that makes an electron and a neutrino, as in M2. |
| M16 | Of all nuclei, nickel-62 holds its parts most tightly | Particles and nuclei | c ħ | Read from masses at rest, but a binding energy is a mass difference times c², and the strong force behind it needs ħ. |
| M17 | Almost all of an atom's mass and positive charge sit in a tiny centre | Particles and nuclei | none | Slow alpha particles and a classical count. The scattering law that fits it holds no ħ and no c, though the nucleus it reveals is a quantum object. |
| M18 | The elements can be counted | Quantum and atomic, Particles and nuclei | ħ | Inner electrons of slow atoms; the step holds ħ through the Rydberg frequency and needs no c at this precision. |
| M19 | The elements repeat in periods | Quantum and atomic | ħ | Slow electrons in atoms; the periods come from ħ and the exclusion of identical electrons, not from c. |
| M20 | Gases combine in whole-number volumes | Heat and information, Quantum and atomic | many | Bulk gases: the whole numbers come from counting very many molecules in equal volumes. |
| M21 | It takes 24.587 electronvolts to pull one electron off a helium atom, more than for any other atom | Quantum and atomic | c ħ | Slow electrons, but at this precision the value holds relativistic and radiative corrections that are zero without c. |
| M22 | The hydrogen molecule takes 4.478 electronvolts to break into two atoms | Quantum and atomic | c ħ | Slow nuclei and electrons, but at this precision the value holds relativistic and radiative corrections that are zero without c. |
| M23 | Ice, liquid water and water vapour can sit together at one pressure only | Heat and information | many |  |
| M24 | Atoms in a silicon crystal sit in a lattice that repeats every 0.543 nanometres | Quantum and atomic, Heat and information | ħ, many | A crystal is very many atoms at a temperature, and its spacing is set by ħ and the electron's charge and mass, with no c. |
| M25 | Silicon resists being squeezed | Quantum and atomic, Heat and information | ħ, many | As M24: a property of very many atoms, set by ħ and no c. |
| M26 | Turning solid silicon into separate atoms takes about 450 kilojoules per mole | Quantum and atomic, Heat and information | ħ, many | As M24: a property of very many atoms, set by ħ and no c. |
| M27 | Every dilute gas gives the same gas constant | Heat and information | many |  |
| M28 | A flawless sheet of graphene is the strongest material measured | Quantum and atomic, Heat and information | ħ, many | As M24: a crystal sheet whose bonds are set by ħ. |
| M29 | Water has a critical point | Heat and information | many |  |
| F1 | Charges pull or push as 1/r², and the ratio of the electric and magnetic units of charge, found with circuits alone, equals light's speed | Light and electromagnetism | c | The 1/r² test is a slow laboratory one. The target also says light is the field's wave at a speed fixed by the force constants, which is a statement about c with no ħ in it. |
| F2 | Beta decay and muon decay tell left from right | Particles and nuclei | c ħ |  |
| F3 | The strong force weakens at short range | Particles and nuclei | c ħ |  |
| F4 | Particles of whole spin are seen in each force studied at short range | Particles and nuclei | c ħ |  |
| F5 | There is a spin-0 boson that couples to other particles in proportion to their mass | Particles and nuclei | c ħ |  |
| F6 | The long-lived neutral kaon sometimes decays to two pions | Particles and nuclei | c ħ |  |
| F7 | The neutron shows no electric dipole | Particles and nuclei | c ħ | Slow neutrons, but the bound tests the mismatch of matter and antimatter in the strong force, a particle-physics question. |
| F8 | The electron shows no electric dipole | Particles and nuclei | c ħ | Slow molecules, but the bound tests particles' self-energy loops, which are zero without c. |
| F9 | Two bare, uncharged metal plates close together pull on each other, more strongly than 1/d⁴ would let any leftover charge explain away | Quantum and atomic, Light and electromagnetism | c ħ | Slow plates, but the pull per area holds both ħ and c. |
| G1 | Everything falls the same way, whatever it is made of | Gravity | G |  |
| G2 | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system | Gravity | G |  |
| G3 | Light passing the Sun bends | Gravity | c G |  |
| G4 | Mercury's orbit turns | Gravity | c G | A slow planet, but the measured excess is of order GM/rc² and vanishes without c. |
| G5 | Clocks run slower lower down in a gravitational field | Gravity | c G | The satellites are slow and the clocks are atomic, but the shift measured is ΔU/c², and the atoms serve only as clocks. |
| G6 | Gravitational waves travel at the speed of light, and the detectors' signals disfavour pure vector and pure scalar patterns of stretching | Gravity | c G |  |
| G7 | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy shows a dark shadow inside a bright ring | Gravity | c G |  |
| G8 | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin | Gravity | c G |  |
| G9 | The outer parts of galaxies keep turning fast far past their light | Gravity, Cosmology | G | Slow gas in weak gravity at the size of a galaxy. That is far below the whole universe, so it is not placed in the cosmic box, though its domain tags include cosmology. |
| G10 | The orbit of the Hulse–Taylor pulsar shrinks | Gravity | c G |  |
| G11 | A radio signal passing close to the Sun arrives late, by an amount that grows as the signal passes nearer the Sun | Gravity | c G |  |
| G12 | A gyroscope orbiting the Earth slowly turns in the plane of its orbit, even with no torque on it | Gravity | c G | Slow satellite, but the turning is of order GM/rc² and vanishes without c. |
| G13 | Earth's gravity shifts the phase of a neutron's wave | Gravity, Quantum and atomic | ħ G | Slow neutrons, and the phase measured holds ħ and g together: 2π·λ·m²·g·A/h². Nothing in it needs c. |
| G14 | Neutrons held above a mirror by Earth's gravity rise only to set heights | Gravity, Quantum and atomic | ħ G | Neutrons slower than a walking pace. The height of the lowest state is set by ħ, g and the neutron's mass. |
| G15 | The Earth and the Moon fall toward the Sun alike, though the Earth holds far more of its mass as the energy that binds it together | Gravity | c G | Slow bodies, but the binding energy tested is a mass of order GM²/(rc²). |
| G16 | A neutron star and a white dwarf fall alike toward a third star, though gravity binds the neutron star far more tightly | Gravity | c G | Slow orbits, but the binding energy tested is a large fraction of the neutron star's mass c². |
| G17 | The star S2, orbiting the dark object at the centre of our galaxy, does not close its ellipse | Gravity | c G |  |
| G18 | Light from the star S2 is shifted to the red by about 200 km/s more than its motion explains when it passes closest to the galaxy's centre | Gravity | c G |  |
| G19 | The dark object at the centre of the galaxy M87 shows a dark shadow inside a bright ring about 42 microarcseconds across | Gravity | c G |  |
| G20 | Matter falling onto the dark object at the centre of our galaxy does not glow as it would on landing on a hard surface | Gravity | c G |  |
| G21 | The Sun's pull on the planets carries no extra tidal field beyond that of the known bodies | Gravity | G | Slow planets in weak gravity; the field tested is Newtonian in form. |
| G22 | After two black holes merge, the new one rings down like a struck bell, fading in a few cycles | Gravity | c G |  |
| G23 | The black hole left by the merger GW250114 rings at about 247 Hz | Gravity | c G |  |
| G24 | The ringing of the black hole left by GW250114 fades by a factor e in about 4.5 milliseconds | Gravity | c G |  |
| G25 | In disc galaxies the pull felt is fixed by the visible matter alone | Gravity | G | As G9: slow gas in weak gravity at the size of galaxies. |
| G26 | Thousands of asteroids share Jupiter's orbit in two swarms that swing about points 60° ahead of and behind the planet | Gravity, Spacetime and motion | G |  |
| G27 | The Sun falls as any body would, though its own gravity binds it | Gravity | c G | As G15: slow bodies, but the binding energy tested is a mass of order GM²/(rc²). |
| G28 | The strength of gravity does not drift | Gravity | G | What drifts would be G itself, read from slow planets. |
| G29 | In the double pulsar, two neutron stars 2.45 hours apart spiral together as gravitational waves carry energy away | Gravity | c G |  |
| G30 | The first black-hole merger heard, GW150914, rose in pitch at the rate set by a chirp mass of about 30 suns | Gravity | c G |  |
| G31 | GW150914 sent out about three suns' worth of energy as gravitational waves in a fraction of a second | Gravity | c G |  |
| G32 | In the Bullet Cluster two clusters passed through each other and left their hot gas behind | Gravity, Cosmology | c G, cosmos | Light bent by a cluster of galaxies, at a size near the universe's. |
| L1 | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add | Spacetime and motion, Light and electromagnetism | c | The source is a fast pion, but what is measured is a speed, with no quantum effect in it. |
| L2 | No experiment can tell a moving laboratory from one at rest | Spacetime and motion | c |  |
| L3 | Space has three directions and time one, and boosts in different directions don't commute | Spacetime and motion | c, c ħ | Three directions come from the classical inverse-square tests; the rotation left by two boosts is read from the spin–orbit splitting in atoms, which needs c and ħ. |
| L4 | Nothing outruns light, and causes come before their effects for every observer | Spacetime and motion | c | Neutrinos are particles, but the result is a race against light over 160,000 light years. |
| L5 | Moving clocks run slow | Spacetime and motion | c | Fast ions and stored muons used as clocks; the slowing itself has no ħ in it. |
| L7 | Mass lost against energy given off | Spacetime and motion, Particles and nuclei | c ħ | The statement is about c alone, but it was measured on nuclei, with gamma rays counted one wavelength at a time. |
| L8 | Light's speed is the same in every direction, to 1 part in 10¹⁸ | Light and electromagnetism, Spacetime and motion | c |  |
| Q1 | Some measurements disturb each other | Quantum and atomic | ħ |  |
| Q2 | Single particles interfere with themselves, even sent one at a time | Quantum and atomic | ħ | The electrons are quick, but their speed plays no part in the fringes. |
| Q3 | Paths interfere in pairs and no further | Quantum and atomic | ħ | Single photons; light's speed plays no part in the result. |
| Q5 | Entangled pairs beat Bell's limit of 2 and still send no signal | Quantum and atomic | ħ | Photons and trapped spins; light's speed matters only for closing the signalling loophole. |
| Q6 | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance | Quantum and atomic | ħ |  |
| Q7 | Atoms have sharp spectral lines | Quantum and atomic | ħ | The goal tests the series 1 − 1/n², which holds without c. The fine corrections would be c ħ. |
| Q8 | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13) | Quantum and atomic, Particles and nuclei | c ħ | A slow electron in a trap, but the anomaly measured is zero without c: it comes from the electron making and taking back light. |
| Q9 | Position and momentum can't both be sharp | Quantum and atomic | ħ |  |
| Q10 | The results of nine yes-or-no measurements in a square can't all have been fixed in advance | Quantum and atomic | ħ |  |
| Q11 | The muon's magnetic anomaly, (g − 2)/2, is 0.001 165 920 715 (145) | Particles and nuclei | c ħ |  |
| Q12 | Magnetic flux through a superconducting ring comes in steps, and the step is h/2e | Quantum and atomic | ħ, many | Slow electrons, and the step holds ħ and no c in SI units (the paper writes hc/2e in Gaussian units). It shows only because very many electrons pair up and act as one state, so it also sits in the many-body box. |
| Q13 | Light knocks electrons out of a metal with an energy that rises in step with its frequency, not its brightness, by the same slope for every metal | Quantum and atomic, Light and electromagnetism | ħ |  |
| Q14 | X-rays bounced off electrons come back with a longer wavelength, by an amount set only by the angle | Quantum and atomic, Particles and nuclei | c ħ |  |
| Q15 | A beam of silver atoms passing through a magnet that pulls harder on one side splits into two separate beams, not a smear | Quantum and atomic | ħ |  |
| Q16 | One photon at a beam splitter goes one way only | Quantum and atomic, Light and electromagnetism | ħ | Single photons; light's speed plays no part in the result, as in Q3. |
| Q17 | Two levels of hydrogen that the simplest quantum theory puts at the same energy are split | Quantum and atomic | c ħ | A slow atom, but the shift comes from the electron making and taking back light and is zero without c. |
| Q18 | Hydrogen's 1S to 2S line, measured to 15 digits | Quantum and atomic | c ħ | Q7's ratios hold without c; the absolute frequency to 15 digits needs relativity and radiative corrections. |
| Q19 | The quantum Hall resistance is the same in every material | Quantum and atomic, Heat and information | ħ, many | As Q12: slow electrons, and very many of them acting as one state. |
| Q20 | The Josephson voltage is the same in every junction | Quantum and atomic | ħ, many | As Q12: slow electrons acting as one state. |
| Q21 | Electrons passing through mercury vapour lose energy only in steps of about 4.9 electronvolts, and the atoms then give off ultraviolet light at 253.7 nm, whose photons carry that energy | Quantum and atomic | ħ |  |
| Q22 | Electrons bounce off a crystal as waves | Quantum and atomic | ħ | As Q2: the electrons are quick, but their speed plays no part in the angles. |
| T2 | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are | Heat and information | many |  |
| T3 | Erasing one bit costs heat | Heat and information | many | One bead, but in a bath of very many molecules at a temperature; the result is in units of kT. |
| T4 | No loss of information has been seen in an isolated system | Heat and information, Quantum and atomic, Spacetime and motion | ħ, c ħ | Molecule interference and spin echoes are slow quantum tests; the kaon bound is a particle test. Spin echoes use very many spins, but what is reversed is each spin's own motion, so it is not placed in the many-body box. Placing it there would turn that box to "has met targets" through quantum mechanics' proof of T4. |
| T5 | A solid's heat capacity falls as it cools, and diamond's is far below that of most solids already at room temperature | Heat and information, Quantum and atomic | many, ħ | A heat capacity is a property of very many atoms at a temperature. What is measured is how far it falls below the classical value, which is zero without ħ. |
| T6 | A black body gives off heat radiation in proportion to the fourth power of its temperature, at a fixed rate per area | Heat and information, Light and electromagnetism | many, c ħ | Heat radiation in balance at a temperature; the constant holds ħ and c. |
| C1 | Energy is conserved | Spacetime and motion | c ħ | Tested event by event in the scattering of X-ray quanta off electrons, and by weighing nuclei. The statement holds in every cell; the cited measurements are here. |
| C2 | Momentum is conserved | Spacetime and motion | c ħ | As C1: tested event by event in Compton scattering. |
| C3 | Angular momentum is conserved | Spacetime and motion | none | A rod on a fibre and a plate turned by light: slow, large, classical measurements. What turns them (electron spin, polarized light) reaches into ħ and c. |
| C4 | Electric charge is never made or lost | Particles and nuclei, Light and electromagnetism | c ħ |  |
| K1 | The universe expands | Cosmology | cosmos |  |
| K2 | Over the last few billion years the expansion has been speeding up | Cosmology | cosmos |  |
| K3 | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed | Cosmology, Heat and information, Light and electromagnetism | cosmos, many | The whole sky, and a blackbody: heat radiation in balance. |
| K4 | About a quarter of ordinary matter is helium, even in the gas least changed by stars | Cosmology | cosmos | Read from old gas clouds across the sky. The nuclear reactions behind it are c ħ and thermal. |
| K5 | The afterglow is even to a few parts in 100,000, while matter today is clumped into galaxies and clusters, and galaxy surveys see the clumping grow as the universe expands | Cosmology | cosmos |  |
| K6 | Space is flat on the largest scales, to within 1% | Cosmology | cosmos |  |
| K7 | The afterglow was hotter in the past | Cosmology | cosmos | Gas in one galaxy, but what is read is the temperature of the radiation that fills all of space, at an earlier time. |
| K8 | Nearby galaxies recede at about 70 km/s for every megaparsec of distance | Cosmology | cosmos |  |
| K9 | The fine-structure constant was the same in galaxies seen at redshifts 2.5 to 9.5 as it is today, to about 1 part in 10⁴ | Cosmology, Quantum and atomic | c ħ, cosmos | The constant holds c and ħ; it is read across most of the universe's age. |
| K10 | Galaxies sit a little more often at one spacing, left by sound in the early universe | Cosmology | cosmos |  |
| N1 | The fine-structure constant at low energy | Light and electromagnetism, Quantum and atomic | ħ | Slow atoms kicked by single photons in an atom interferometer. The constant itself contains c, and a little c ħ theory is used on the way. |
| N2 | The proton is 1836.152673426 times as heavy as the electron | Particles and nuclei | ħ | Single slow ions in a trap. The number is a property of particles, measured without making or destroying any. |
| N3 | The muon is 206.7682827 times as heavy as the electron | Particles and nuclei | c ħ | Spectroscopy of muonium, an atom made with a muon beam that lives two microseconds. |
| N4 | Gravity is extremely weak | Gravity, Particles and nuclei | G | The number compares gravity with the electric force between protons, but what is measured is G, with slow masses on a balance. |
| N5 | The dark energy today, written as a cosmological constant in Planck units | Cosmology | cosmos |  |
| N6 | The Higgs boson is 1.373 times as heavy as the Z boson | Particles and nuclei | c ħ |  |

The overlap tier. These are consistency requirements, **not measurements**, and are never counted:

| Id | Where domains meet | Cell | Why there |
|---|---|---|---|
| O1 | Black hole interiors (Gravity, Quantum and atomic) | c ħ G | All three constants at once: strong gravity, quanta and light speed together. |
| O2 | The very early universe (Cosmology, Gravity, Quantum and atomic, Particles and nuclei) | c ħ G, cosmos | The first instant is all three constants at once, and it is the whole universe. |
| O3 | Black hole entropy (Gravity, Quantum and atomic, Heat and information) | c ħ G, many | An entropy, so it is also a count of very many states. |

## How the seven domains sit on the grid

A domain is a **subject**: a kind of thing or force that targets are about. A regime is a **place in nature**. The table counts each domain's targets by the cell they were measured in.

| Domain | none | c | G | c G | ħ | c ħ | ħ G | c ħ G | many | cosmos | What that says |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Gravity |  |  | 8 | 23 |  |  | 2 |  |  | 1 | G and c G, the gravity columns of the classical row, and since Dec 6, 2026 two neutron results in ħ G. |
| Light and electromagnetism |  | 3 |  |  | 3 | 3 |  |  | 2 | 1 | No home cell. Five targets spread over five boxes: light is a subject that shows up in most regimes. |
| Quantum and atomic |  |  |  |  | 28 | 11 | 2 |  | 9 | 1 | Nearly a regime: the ħ cell, with a few targets that also need c, two that need g, and two shared with the many-body box. |
| Particles and nuclei | 1 |  | 1 |  | 6 | 24 |  |  |  | 1 | Mostly the c ħ cell, where particles are made and destroyed, with slow trapped-particle measurements in ħ. |
| Heat and information |  |  |  |  | 7 | 2 |  |  | 14 | 1 | The many-body box, plus T4, which was measured on quantum systems, and T5, which needs ħ. |
| Cosmology |  |  | 1 | 1 |  | 1 |  |  | 1 | 13 | The cosmic box, plus galaxy rotation (G9), which is a galaxy and not the universe. |
| Spacetime and motion | 1 | 6 | 1 |  | 1 | 5 |  |  |  |  | Mostly the c cell and c ħ. Its conservation targets hold everywhere and were measured in c ħ. |

**Special relativity, quantum mechanics and the rest are theories, not domains and not regimes.** A theory is a set of rules. It claims cells, and it is right in some and wrong in others. The usual home of each, by the regime it was built for (this is textbook physics, not something the scoring uses):

| Theory | Built for | Fails or says nothing in |
|---|---|---|
| Newton's mechanics and gravity | none and G: slow, classical, with or without gravity | every cell where c or ħ matters |
| Maxwell's electromagnetism | c, as a classical field | every quantum cell (the blackbody curve, K3) |
| Special relativity | c: how moving frames relate | cells with gravity; it has no quanta of its own |
| Bohr's atom, and quantum mechanics | ħ: slow and small | cells where c matters (particles made and destroyed) and cells with gravity |
| The Standard Model (quantum field theory) | c ħ, with c and ħ as its slow and its large limits | every cell with gravity |
| General relativity | c G, with G as its slow limit; with ΛCDM, the cosmic box | every quantum cell |
| String theory, loop quantum gravity | c ħ G, and through it every other cell | not known: no measurement reaches c ħ G |

Each theory on a corner of the cube is meant to give back its neighbours when a constant is switched off: let c go to infinity, ħ to zero or G to zero and the simpler theory should come out. That is why special relativity is not a domain. "Spacetime and motion" is the subject. The c cell is the regime. Special relativity is one theory's rules for that cell, and those rules are then carried into c ħ and c G by the theories built on it.

## The gaps

- **ħ G held nothing until Dec 6, 2026.** It now holds two neutron results, G13 (gravity shifts a neutron wave's phase) and G14 (a neutron above a mirror has discrete states), and no sheet has met either. It is the only place where a quantum theory and a theory of gravity can be asked the same measured question today. Both results are in weak, slow gravity: nothing here needs gravity itself to be quantum.
- **c ħ G has no detection, only bounds.** It holds only O1 to O3. No experiment reaches it directly: the Planck energy is some fifteen powers of ten above any accelerator. What the literature has is searches that saw nothing. One example: gamma rays of very different energies from a distant burst arrived together, which puts the scale of any first-order change of light's speed with energy above 1.2 Planck energies (Abdo et al., the Fermi telescope, Nature 462, 331 (2009); the bound was checked against the abstract, the page number was not). A bound like that tests one kind of proposal, not the corner as a whole, and none is proposed as a target here. So this gap can't be filled with a detection from the literature. The proposed overlap requirements O4 to O6 in [TARGETS.md](../TARGETS.md) would also sit here; O5 (the gravity of a mass in two places at once) would sit in ħ G and would become a measurement if the experiment is ever done.
- **The everyday cell is still thin.** One target, C3. Energy and momentum conservation are stated for every cell, but their cited measurements are in c ħ. Two results were looked at for it on Dec 6, 2026 and not added; the table below says why.
- **The quantum row meets gravity only in ħ G.** Every other gravity target is classical, and no measurement reaches c ħ G. That is the list's version of the best-known gap in physics.
- **Heat is still thin.** 16 targets, none met by any sheet. Two were added on Dec 6, 2026, both quantum matter in bulk: the flux step in a superconductor (Q12) and diamond's heat capacity (T5). Quantum many-body matter has no box of its own; those two sit in both ħ and many.
- **The c ħ cell gained two major results it lacked:** neutrinos changing kind (M14) and the weak force telling matter from antimatter (F6).
- ** hold measurements that no sample sheet has met.** Those are gaps in the proofs, not in the list.

### Added on Dec 6, 2026

The owner's word was "Add the gaps first". Seven measured results became targets that day: G13 and G14 in ħ G, M14 and F6 in c ħ, Q12 and T5 in ħ and many, and K7 in the cosmic box. [CHANGELOG.md](../CHANGELOG.md) gives each one's source and window.

### Still proposed, with the reason each was not added

Not targets. None of these counts, none has an id, a Lean goal or a window, and nothing here changes any score. They are measured results that were looked at for the empty and thin cells and left out, each for the reason in the last column. The rule was to keep the list one idea and not a catalog: add a result if it fills an empty or thin regime or is a major fact no target covers, and skip near-duplicates. "Unconfirmed" means the source was cited from memory and not opened for this page.

| Cell | Result | What was measured | Source | Was the source checked? | Why it was not added |
|---|---|---|---|---|---|
| **ħ G** | Atoms in an interferometer fall as g says | Cold atoms split and rejoined by light pulses measure g to parts in a billion, in agreement with a falling corner cube. The phase read out is k·g·T² (the light's wave number, g and the time between pulses), with no ħ and no mass in it, so the atoms measure the same g a falling mirror does. | Kasevich and Chu, Phys. Rev. Lett. 67, 181 (1991); Peters, Chung and Chu, Nature 400, 849 (1999) | checked: Kasevich and Chu against a publisher index (journal, volume, pages 181 to 184, year); Peters, Chung and Chu against Physics World's report (Nature 400, 849, and about three parts in a billion). The agreement with a falling corner cube is unconfirmed | The number measured holds no ħ, so by rule 2 it is not an ħ G result |
| **ħ G** | Two kinds of atom, each in a superposition of heights, fall alike | Rubidium-85 and rubidium-87 in a dual atom interferometer: the Eötvös parameter is [1.6 ± 1.8 (stat) ± 3.4 (sys)] × 10⁻¹². What is quantum is the state of the falling atoms; the number holds no ħ. | Asenbaum, Overstreet, Kim, Curti and Kasevich, Phys. Rev. Lett. 125, 191101 (2020) | checked against the arXiv abstract (2005.11624): authors, isotopes and the number | It is G1's question asked again, and the number holds no ħ |
| **ħ G** | A matter wave's phase shifts in the gravity of a nearby mass | An atom interferometer with arms far apart sees a phase from a heavy mass placed near one arm. | Overstreet et al., Science 375, 226 (2022) | unconfirmed: cited from memory, not opened | The same question as G13, with a source not opened |
| **ħ G** | A shaken mirror drives neutrons between their gravity states | Vibrating the mirror at the right frequencies moves ultracold neutrons from one bound state in Earth's gravity to another. | Jenke et al., Nature Physics 7, 468 (2011) | the citation is from memory; that the transitions were seen was checked against Abele and Leeb, New J. Phys. 14, 055010 (2012) | The same question as G14, which is the older and simpler statement |
| **ħ** | The Hall resistance of a thin layer comes in exact steps | In a strong magnetic field the Hall resistance of a two-dimensional electron gas sits on plateaus at h/e² divided by whole numbers. | von Klitzing, Dorda and Pepper, Phys. Rev. Lett. 45, 494 (1980) | unconfirmed: cited from memory, not opened | Since 2019 the ohm is defined through it, so the step's size is no longer a free number. The part left to measure, that the step is the same in every material, is Q19 since Dec 17, 2026 |
| **ħ** | A magnetic field an electron never touches shifts its fringes | Electrons passing on either side of a shielded magnet interfere with a phase set by the enclosed flux. | Tonomura et al., Phys. Rev. Lett. 56, 792 (1986) | checked against the abstract only, which gives no number | No measured number was found to set a window, and Q12 now asks about the same flux step |
| **ħ** | Photons from one atom arrive one at a time | Light from a single atom shows fewer close pairs of photons than any classical wave allows. | Kimble, Dagenais and Mandel, Phys. Rev. Lett. 39, 691 (1977) | unconfirmed: cited from memory, not opened | Close to M6, M7 and Q3, and the ħ cell is not thin |
| **c** | An electron's speed stops rising as its energy grows | Electrons of 0.5 to 15 MeV timed over 8.4 metres, with their energy measured as heat: the speed levels off below c. | Bertozzi, American Journal of Physics 32, 551 (1964) | checked against an encyclopedia page only (five runs, 0.5 to 15 MeV, 8.4 m, errors of about 10%); the paper's table of speeds was not found | Without the table no measured number can set a window. It is first in line once the paper is opened |
| **none** | Force and acceleration stay in proportion at very small accelerations | A torsion pendulum follows Newton's second law down to accelerations of 5 × 10⁻¹⁴ m/s². | Gundlach et al., Phys. Rev. Lett. 98, 150801 (2007) | checked against the abstract (the 5 × 10⁻¹⁴ m/s² and that good agreement is reported) | The abstract states no tolerance, so there is no honest window yet, and the goal would need a new kit |
| **none** | Work turns into heat at a fixed rate | A falling weight stirs water and warms it by a fixed amount per unit of work: energy conservation (C1) measured in the everyday cell, where the list has only C3 today. | Joule, Philosophical Transactions 140, 61 (1850) | checked against a scan of the paper (title, journal, volume, year, pages 61 to 82) | A near-duplicate of C1, and no modern number with its uncertainty was opened |
| **many** | Grains in water jiggle as molecules of a definite number require | The spread of Brownian grains with height and time gives Avogadro's number, in agreement with other routes: heat is the motion of countable parts. | Perrin, Annales de Chimie et de Physique (1909) | unconfirmed: cited from memory, not re-opened | The source was not opened |
| **many** | Liquid helium's heat capacity near its transition follows a power law | Measured in orbit to within billionths of a degree of the transition; the exponent is a pure number. | Lipa et al., Phys. Rev. B 68, 174518 (2003) | unconfirmed: cited from memory, not opened | A pure number that needs a kit for critical behaviour, and the source was not opened |
| **c G** | Clocks 33 centimetres apart in height tick at different rates | Two aluminium-ion optical clocks, one raised by 33 cm: the higher one runs faster by the amount ΔU/c² gives. | Chou, Hume, Rosenband and Wineland, Science 329, 1630 (2010) | checked against Physics Today's report (authors, citation, 33 cm) | A near-duplicate of G5 |
| **c G** | The gravitational redshift across one millimetre | One cloud of about 100,000 ultracold strontium atoms: the top and bottom, a millimetre apart, tick at rates that differ by about 10⁻¹⁹. | Bothwell et al., Nature (2022), doi 10.1038/s41586-021-04349-7 | checked against NIST's announcement (authors, journal, DOI, the millimetre and 10⁻¹⁹); volume 602, page 420 is unconfirmed | A near-duplicate of G5 |
| **c G** | Gamma rays climbing a tower are redshifted | The redshift of gamma rays climbing a tower (Pound and Rebka). (GW150914, the double pulsar and the star S2, once in this row, are G30 and G31, G29, and G17 and G18 since Dec 17 and 18, 2026.) | Pound and Rebka 1960 | unconfirmed: not opened for this pass | A near-duplicate of G5, in a cell that is not thin |
| **cosmos** | The afterglow's ripples have peaks at fixed angular sizes | The acoustic peaks in the afterglow and the matching bump in how galaxies cluster. | Planck 2018; Eisenstein et al. 2005 | unconfirmed: not opened for this pass | It is the raw data behind K6 and M12, which already cite it. The galaxy bump, read through a cosmology, is K10 since Dec 18, 2026 |

## A first target for Root Composition

**Update, Dec 6, 2026:** the recommendation was taken. Root Composition derived the speed ruler and, on the owner's yes, widened its axiom 2 to the relativity principle (with one observed fact, a finite invariant speed, picking Einstein's case over Galileo's), so L1 and L5 now count as met (2 targets, both in the c cell). The rest of this section is kept as written on Dec 5.

[Root Composition](https://github.com/BrennanRPope/root-composition) is the owner's own theory, built on one operation, a ∘ₖ b = a + b + k·ab, read as lines y = mx + b. It claims to unify, so it is graded on all 122 targets, and on Dec 5, 2026 it has met none. The owner's question was which regime it can claim first: "I'm trying to cover both the small and the large, but we have 0 right now." What follows is read from its answer sheet and its own status page on that day. It is advice, not a score.

**Nothing is close in the sense of needing only more Lean.** Its own survey says no target can count today without a flag coming off an axiom or a new core result. So the honest question is which is least far.

**Recommended first cell: c (c matters, classical, no gravity). Targets: L1 first, then L5.**

- *Why this cell.* It is the one regime where the operation is the physics and not a reading laid over it: composing two speeds is the operation, and the operation's wall is light speed. That core result rests on no flagged axiom. Nowhere else on the grid does the theory stand on unflagged ground.
- *L1 (light's speed is the same for all, and slower speeds don't simply add).* The sheet already carries a Lean proof of Reality Check's own L1 goal for the pieces it hands over. It is labelled adapted, not derived, because the proof is special relativity's Doppler algebra line for line, and the step that ties it to the operation is not used in it.
- *What L1 still needs.* One new core result: derive the velocity kit from the axioms. That means showing that frames along a line, related by straight-line maps that chain, must compose by the operation (the theory has this), and then deriving the ruler that turns a slope into a speed from a frame's own clock and rulers, where today it is taken from Einstein and Bondi. The sign of the dial (a speed limit, not a circle) would still come from observation. A core result needs the owner's yes.
- *L5 (moving clocks run slow) comes second.* The clock rate is put in today, and since the goal was restated it also asks for boosts, which the sheet does not hand over. The same core result that derives the ruler should give the clock rate; boosts are extra work.
- *What it would and wouldn't show.* It would be an honest first met target, in the theory's home cell. It would not be the small or the large. The c cell is the speed axis only.

**The nearest single target by steps left is T4, in the ħ cell, with a caution.** The sheet has a Lean proof of T4's goal (a closed log whose tick can always be run backwards). It is labelled partly derived because the tick's two-entry form is the flagged part of the theory's axiom 6. Its status page says the flag will not come off by derivation as things stand, so T4 would count only on the owner's decision about that flag, not on a new proof. And T4 sits in the ħ cell because of where it was measured (spin echoes, molecules, kaons). The theory's proof is about a reversible log with nothing quantum in it. Meeting T4 would put a mark in the small cell without the theory having covered the small.

**The small (ħ and c ħ), honestly.** Past T4, the best is Bell's limit (Q5): proved in Lean, but resting on two flagged axioms (the tick, and complex values). Everything about particles waits on something that lasts and moves, which its page calls half done. Not close.

**The large (G, c G and the cosmic box), honestly.** Every gravity answer is labelled unproven or not yet, and every cosmology answer is not yet. The least far is clocks running slower lower down (G5): the price of energy at a place being its clock rate is proved in Lean, but that every mass slows clocks the same way is put in by hand. The light-bending number (G3) comes out at 1.751 arcseconds, but on a working assumption its own sheet says makes the theory general relativity at that order, so the sheet says a proof of the number would not make it count. Not close.

**Where small and large would first meet.** The ħ G cell is worth the owner's eye for this theory in particular. Its gravity is a clock rate at each place and its quantum side is a turning rate, and the neutron interferometer phase is exactly a difference of clock rates read as a turn. That is a pointer, not a claim: today it would need the energy-as-turning-rate reading (labelled adapted) and the hand-added coupling of energy to clocks (labelled unproven), so it is further off than L1. But it is the only measured place where the theory's two halves could be tested together, and since Dec 6, 2026 the list asks about it (G13 and G14).

## What is a judgment here

- The placements are a first pass by one reader, under the rule above. The reasons are in the table so each can be argued with.
- "Claimed by" is worked out from declared domains. It is not a statement by any theory about regimes.
- The proposals are not audited the way targets are. Each needs its source re-opened and a window taken from it before it could be a target.
- The Root Composition section reads that theory's own pages as they stood on Dec 5, 2026, and will go stale as its work moves.
