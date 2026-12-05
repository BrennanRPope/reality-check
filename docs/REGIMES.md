# Regimes: the checks on a grid, so the gaps show

Written by `scripts/regimes.py` from the Lean lists, the sample sheets and the placements in that script; edit the script, not this page.

![The targets placed on a grid of regimes: slow or fast, classical or quantum, with or without gravity, plus many bodies and the whole universe](regimes-grid.svg)

Added Dec 5, 2026, on the owner's yes to: "map the checks onto a regime grid so you can see the gaps." This page changes no target, goal or score. It is a second way to look at the same 62 targets and 3 overlap requirements.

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
3. **A target can sit in more than one cell** when its cited measurements do (L3, T4, K3 do).
4. **Never place to help or hurt a theory**, the same rule as for domains.
5. **Say when it is a judgment call.** 31 of the 62 placements carry a reason below. They are a first pass by one reader, open to correction.

## The count

Ten boxes: the eight cells of the cube and the two beside it.

| | All ten | The cube's eight | Which |
|---|---|---|---|
| Has met targets | 4 | 4 | c, c G, ħ, c ħ |
| Measured checks, none met | 4 | 2 | none, G, many, cosmos |
| Consistency requirements only | 1 | 1 | c ħ G |
| Empty | 1 | 1 | ħ G |

## Coverage, cell by cell

**Claimed by** is worked out from each sheet's declared domains: a sheet claims a cell when some target placed there carries a domain the sheet declares, or when the sheet claims to unify. **Met** counts only typed Lean proofs, as everywhere in Reality Check.

| Cell | What it is | Measured checks | Consistency requirements | Status | Claimed by | Met there |
|---|---|---|---|---|---|---|
| **none** | Slow, classical, no gravity: everyday motion; none of c, ħ, G | 1: C3 | none | measured checks, none met | Newton's mechanics and gravity; Special relativity with Maxwell's electromagnetism; General relativity; The Standard Model; Standard Model + general relativity; String theory; Loop quantum gravity | none |
| **c** | c matters, classical, no gravity: near light speed; fields and light | 6: F1, L1, L2, L3, L4, L5 | none | has met targets | Newton's mechanics and gravity; Maxwell's electromagnetism; Special relativity with Maxwell's electromagnetism; General relativity; The Standard Model; Standard Model + general relativity; String theory; Loop quantum gravity | Special relativity with Maxwell's electromagnetism (1905): L1, L2, L4, L5 |
| **G** | Slow, classical, gravity: falling, orbits, weak gravity | 4: G1, G2, G9, N4 | none | measured checks, none met | Newton's mechanics and gravity; General relativity; The Standard Model; ΛCDM, the standard model of cosmology; Standard Model + general relativity; String theory; Loop quantum gravity | none |
| **c G** | c matters, classical, gravity: light and clocks in gravity; waves | 8: G3, G4, G5, G6, G7, G8, G10, G11 | none | has met targets | Newton's mechanics and gravity; General relativity; Standard Model + general relativity; String theory; Loop quantum gravity | General relativity (1915): G3, G11 |
| **ħ** | Slow, quantum, no gravity: atoms, single quanta, interference | 15: M4, M5, M6, M7, Q1, Q2, Q3, Q5, Q6, Q7, Q9, Q10, T4, N1, N2 | none | has met targets | Newton's mechanics and gravity; Maxwell's electromagnetism; Special relativity with Maxwell's electromagnetism; Bohr's atom; General relativity; Quantum mechanics; The Standard Model; Standard Model + general relativity; String theory; Loop quantum gravity | Quantum mechanics (1925–1932): M5, Q2, Q3, Q5, Q6, Q10, T4 |
| **c ħ** | c matters, quantum, no gravity: particles made, destroyed, decaying | 20: M1, M2, M8, M9, M10, M11, F2, F3, F4, F5, L3, L7, Q8, Q11, T4, C1, C2, C4, N3, N6 | none | has met targets | Newton's mechanics and gravity; Maxwell's electromagnetism; Special relativity with Maxwell's electromagnetism; Bohr's atom; General relativity; Quantum mechanics; The Standard Model; Standard Model + general relativity; String theory; Loop quantum gravity | Newton's mechanics and gravity (1687): C1, C2; Quantum mechanics (1925–1932): T4 |
| **ħ G** | Slow, quantum, gravity: quantum matter falling in gravity | 0: none | none | empty | String theory; Loop quantum gravity | none |
| **c ħ G** | c matters, quantum, gravity: black hole insides; first instant | 0: none | O1, O2, O3 | consistency requirements only | String theory; Loop quantum gravity | none |
| **many** | Many bodies: heat and number: entropy, heat, statistics (Boltzmann's k) | 3: T2, T3, K3 | O3 | measured checks, none met | Maxwell's electromagnetism; Special relativity with Maxwell's electromagnetism; The Standard Model; ΛCDM, the standard model of cosmology; Standard Model + general relativity; String theory; Loop quantum gravity | none |
| **cosmos** | The whole universe: cosmic size: the sky as a whole; the horizon scale | 8: M12, K1, K2, K3, K4, K5, K6, N5 | O2 | measured checks, none met | Maxwell's electromagnetism; Special relativity with Maxwell's electromagnetism; The Standard Model; ΛCDM, the standard model of cosmology; Standard Model + general relativity; String theory; Loop quantum gravity | none |

Met counts per theory per cell (blank where a theory has met nothing there):

| Theory | none | c | G | c G | ħ | c ħ | ħ G | c ħ G | many | cosmos | All cells |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Newton's mechanics and gravity (1687) | · | · | · | · | · | 2 |  |  |  |  | 2 |
| Maxwell's electromagnetism (1865) |  | · |  |  | · | · |  |  | · | · | 0 |
| Special relativity with Maxwell's electromagnetism (1905) | · | 4 |  |  | · | · |  |  | · | · | 4 |
| Bohr's atom (1913) |  |  |  |  | · | · |  |  |  |  | 0 |
| General relativity (1915) | · | · | · | 2 | · | · |  |  |  |  | 2 |
| Quantum mechanics (1925–1932) |  |  |  |  | 7 | 1 |  |  |  |  | 7 |
| The Standard Model (quantum field theory) | · | · | · |  | · | · |  |  | · | · | 0 |
| ΛCDM, the standard model of cosmology |  |  | · |  |  |  |  |  | · | · | 0 |
| Standard Model + general relativity | · | · | · | · | · | · |  |  | · | · | 0 |
| String theory | · | · | · | · | · | · | · | · | · | · | 0 |
| Loop quantum gravity | · | · | · | · | · | · | · | · | · | · | 0 |

A dot is a cell the sheet claims and has met nothing in. A target placed in two cells is counted in both, so a row can add up to more than the last column.

In the two cells with no measured check, ħ G and c ħ G, only the sheets that claim to unify are shown as claiming, because a claim to unify is a claim on every cell. Standard Model + general relativity declares all seven domains, but there is no target there to grade it on, and the pair is known not to fit together where gravity and quanta meet.

Three things stand out:

- **Claiming by subject reaches cells a theory was never built for.** Newton's sheet declares gravity and motion, so it is graded on light bending past the Sun (c G) and on Compton scattering (c ħ). That is how the scoring is meant to work: Newton's laws do speak about gravity and motion everywhere, and they are wrong there. But it shows that a domain is not a regime.
- **A theory can meet a target in a cell far from home.** Newton's two met targets, energy and momentum conservation (C1, C2), are placed in c ħ, because the cited tests are event by event in Compton scattering. The proofs are about Newton's own collisions. The statement holds in every cell; the placement only says where it was measured. All the targets met in c ħ (C1, C2 and T4) are statements of that kind, true in every cell. No sheet has yet met a target about particles being made or destroyed, so that cell's green says less than the green of c, c G or ħ.
- **No sheet has met anything in slow gravity, in the everyday cell, in heat, or in cosmology.** Those four boxes hold measured checks and no Lean proof from any sample theory yet.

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
| M10 | Quarks are never seen alone | Particles and nuclei | c ħ |  |
| M11 | The proton has a size | Particles and nuclei, Quantum and atomic | c ħ | Laser spectroscopy of an atom, but the atom is made with a muon beam and the measured shift (the Lamb shift) is zero without c. |
| M12 | The universe holds far more matter than antimatter | Particles and nuclei, Cosmology | cosmos | Read from the sky as a whole (the afterglow and primordial deuterium). The cause lies in c ħ, but no experiment there measures it. |
| F1 | Charges pull or push as 1/r², and light is the wave of the same field | Light and electromagnetism | c | The 1/r² test is a slow laboratory one. The target also says light is the field's wave at a speed fixed by the force constants, which is a statement about c with no ħ in it. |
| F2 | The charged weak force tells left from right | Particles and nuclei | c ħ |  |
| F3 | The strong force weakens at short range | Particles and nuclei | c ħ |  |
| F4 | Forces are carried by whole-spin particles | Particles and nuclei | c ħ |  |
| F5 | There is a spin-0 boson that couples to other particles in proportion to their mass | Particles and nuclei | c ħ |  |
| G1 | Everything falls the same way, whatever it is made of | Gravity | G |  |
| G2 | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system | Gravity | G |  |
| G3 | Light passing the Sun bends, by twice what Newton's gravity would give a particle | Gravity | c G |  |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains | Gravity | c G | A slow planet, but the measured excess is of order GM/rc² and vanishes without c. |
| G5 | Clocks run slower lower down in a gravitational field | Gravity | c G | The satellites are slow and the clocks are atomic, but the shift measured is ΔU/c², and the atoms serve only as clocks. |
| G6 | Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of a spin-2 wave | Gravity | c G |  |
| G7 | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy casts a shadow of the predicted size | Gravity | c G |  |
| G8 | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin | Gravity | c G |  |
| G9 | The outer parts of galaxies turn faster than the pull of their visible matter gives under Newton's law | Gravity, Cosmology | G | Slow gas in weak gravity at the size of a galaxy. That is far below the whole universe, so it is not placed in the cosmic box, though its domain tags include cosmology. |
| G10 | The orbit of the Hulse–Taylor pulsar shrinks, at the rate at which gravitational waves would carry its energy away | Gravity | c G |  |
| G11 | A radio signal passing the Sun is delayed, by twice what the slowing of clocks near the Sun alone would give | Gravity | c G |  |
| L1 | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add | Spacetime and motion, Light and electromagnetism | c | The source is a fast pion, but what is measured is a speed, with no quantum effect in it. |
| L2 | No experiment can tell a moving laboratory from one at rest | Spacetime and motion | c |  |
| L3 | Space has three directions and time one, and boosts in different directions don't commute | Spacetime and motion | c, c ħ | Three directions come from the classical inverse-square tests; the rotation left by two boosts is read from the spin–orbit splitting in atoms, which needs c and ħ. |
| L4 | Nothing outruns light, and causes come before their effects for every observer | Spacetime and motion | c | Neutrinos are particles, but the result is a race against light over 160,000 light years. |
| L5 | Moving clocks run slow | Spacetime and motion | c | Fast ions and stored muons used as clocks; the slowing itself has no ħ in it. |
| L7 | Mass lost against energy given off | Spacetime and motion, Particles and nuclei | c ħ | The statement is about c alone, but it was measured on nuclei, with gamma rays counted one wavelength at a time. |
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
| T2 | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are | Heat and information | many |  |
| T3 | Erasing one bit costs heat | Heat and information | many | One bead, but in a bath of very many molecules at a temperature; the result is in units of kT. |
| T4 | No loss of information has been seen in an isolated system | Heat and information, Quantum and atomic, Spacetime and motion | ħ, c ħ | Molecule interference and spin echoes are slow quantum tests; the kaon bound is a particle test. Spin echoes use very many spins, but what is reversed is each spin's own motion, so it is not placed in the many-body box. Placing it there would turn that box to "has met targets" through quantum mechanics' proof of T4. |
| C1 | Energy is conserved | Spacetime and motion | c ħ | Tested event by event in the scattering of X-ray quanta off electrons, and by weighing nuclei. The statement holds in every cell; the cited measurements are here. |
| C2 | Momentum is conserved | Spacetime and motion | c ħ | As C1: tested event by event in Compton scattering. |
| C3 | Angular momentum is conserved | Spacetime and motion | none | A rod on a fibre and a plate turned by light: slow, large, classical measurements. What turns them (electron spin, polarized light) reaches into ħ and c. |
| C4 | Electric charge is never made or lost | Particles and nuclei, Light and electromagnetism | c ħ |  |
| K1 | The universe expands | Cosmology | cosmos |  |
| K2 | Over the last few billion years the expansion has been speeding up | Cosmology | cosmos |  |
| K3 | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed | Cosmology, Heat and information, Light and electromagnetism | cosmos, many | The whole sky, and a blackbody: heat radiation in balance. |
| K4 | The light elements formed in the first minutes | Cosmology | cosmos | Read from old gas clouds across the sky. The nuclear reactions behind it are c ħ and thermal. |
| K5 | Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion | Cosmology | cosmos |  |
| K6 | Space is flat on the largest scales, to within 1% | Cosmology | cosmos |  |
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
| Gravity |  |  | 4 | 8 |  |  |  |  |  |  | Two cells, G and c G: the gravity column of the classical row. Nothing in the quantum row. |
| Light and electromagnetism |  | 2 |  |  | 1 | 1 |  |  | 1 | 1 | No home cell. Five targets spread over five boxes: light is a subject that shows up in most regimes. |
| Quantum and atomic |  |  |  |  | 13 | 4 |  |  |  |  | Nearly a regime: the ħ cell, with a few targets that also need c. |
| Particles and nuclei |  |  | 1 |  | 5 | 16 |  |  |  | 1 | Mostly the c ħ cell, where particles are made and destroyed, with slow trapped-particle measurements in ħ. |
| Heat and information |  |  |  |  | 1 | 1 |  |  | 3 | 1 | The many-body box, plus T4, which was measured on quantum systems. |
| Cosmology |  |  | 1 |  |  |  |  |  | 1 | 8 | The cosmic box, plus galaxy rotation (G9), which is a galaxy and not the universe. |
| Spacetime and motion | 1 | 5 |  |  | 1 | 5 |  |  |  |  | Mostly the c cell and c ħ. Its conservation targets hold everywhere and were measured in c ħ. |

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

- **ħ G is empty.** Slow quantum matter in gravity: no target and no consistency requirement. It is the one corner of the cube where good laboratory measurements exist and the list has none. It is also the only place where a quantum theory and a theory of gravity can be asked the same measured question today.
- **c ħ G has no detection, only bounds.** It holds only O1 to O3. No experiment reaches it directly: the Planck energy is some fifteen powers of ten above any accelerator. What the literature has is searches that saw nothing. One example: gamma rays of very different energies from a distant burst arrived together, which puts the scale of any first-order change of light's speed with energy above 1.2 Planck energies (Abdo et al., the Fermi telescope, Nature 462, 331 (2009); the bound was checked against the abstract, the page number was not). A bound like that tests one kind of proposal, not the corner as a whole, and none is proposed as a target here. So this gap can't be filled with a detection from the literature. The proposed overlap requirements O4 to O6 in [TARGETS.md](../TARGETS.md) would also sit here; O5 (the gravity of a mass in two places at once) would sit in ħ G and would become a measurement if the experiment is ever done.
- **The everyday cell is thin.** One target, C3. Energy and momentum conservation are stated for every cell, but their cited measurements are in c ħ.
- **The quantum row has no gravity at all, and the gravity columns have no quanta.** Every gravity target is classical. That is the list's version of the best-known gap in physics.
- **Heat is thin.** Three targets, none met by any sheet.
- **Slow gravity and the cosmic box hold measurements that no sample sheet has met.** Those are gaps in the proofs, not in the list.

### Proposed, awaiting approval

Not targets. None of these counts, none has an id, a Lean goal or a window, and nothing here changes any score. They are real measured results that would fill the empty and thin cells, listed for the owner to say yes or no to. "Unconfirmed" means the source was cited from memory and not re-opened for this page.

| Cell | Result | What was measured | Source | Was the source checked? |
|---|---|---|---|---|
| **ħ G** | Gravity shifts a matter wave's phase | A neutron's two paths through a silicon interferometer sit at different heights, and tilting the interferometer moves the fringes: the first result that needs both ħ and Earth's g. | Colella, Overhauser and Werner, Phys. Rev. Lett. 34, 1472 (1975) | checked against the publisher's page (journal, volume, page, year, and that a gravity-induced neutron phase shift is reported); the fringe count is not quoted here |
| **ħ G** | Neutrons bouncing on a mirror in Earth's gravity have discrete states | Ultracold neutrons above a horizontal mirror do not take every height: they pass a narrow slit only above a lowest height, as bound states in gravity's well require. | Nesvizhevsky et al., Nature 415, 297–299 (2002) | checked (authors, title, journal, pages); the lowest height, about 15 micrometres, is unconfirmed |
| **ħ G** | Atoms in an interferometer fall as g says | Cold atoms split and rejoined by light pulses measure g to parts in a billion, in agreement with a falling corner cube. By rule 2 this is a borderline case for the cell: the phase read out is k·g·T² (the light's wave number, g and the time between pulses), with no ħ and no mass in it, so the atoms measure the same g a falling mirror does. The two neutron results above do hold ħ in the number measured. | Kasevich and Chu, Phys. Rev. Lett. 67, 181 (1991); Peters, Chung and Chu, Nature 400, 849 (1999) | checked: Kasevich and Chu against a publisher index (journal, volume, pages 181 to 184, year); Peters, Chung and Chu against Physics World's report (Nature 400, 849, and about three parts in a billion). The agreement with a falling corner cube is unconfirmed |
| **ħ G** | Two kinds of atom, each in a superposition of heights, fall alike | Rubidium-85 and rubidium-87 in a dual atom interferometer: the Eötvös parameter is [1.6 ± 1.8 (stat) ± 3.4 (sys)] × 10⁻¹². It is G1's question asked of quantum matter. The same caution applies as in the row above: the number holds no ħ, and what is quantum is the state of the falling atoms. | Asenbaum, Overstreet, Kim, Curti and Kasevich, Phys. Rev. Lett. 125, 191101 (2020) | checked against the arXiv abstract (2005.11624): authors, isotopes and the number |
| **c G** | Clocks 33 centimetres apart in height tick at different rates | Two aluminium-ion optical clocks, one raised by 33 cm: the higher one runs faster by the amount ΔU/c² gives. It is G5 at the scale of a table, and as close to the c ħ G corner as measurement has come: the clock is a single quantum system, though nothing here needs gravity itself to be quantum. | Chou, Hume, Rosenband and Wineland, Science 329, 1630 (2010) | checked against Physics Today's report (authors, citation, 33 cm) |
| **c G** | The gravitational redshift across one millimetre | One cloud of about 100,000 ultracold strontium atoms: the top and bottom, a millimetre apart, tick at rates that differ by about 10⁻¹⁹. | Bothwell et al., Nature (2022), doi 10.1038/s41586-021-04349-7 | checked against NIST's announcement (authors, journal, DOI, the millimetre and 10⁻¹⁹); volume 602, page 420 is unconfirmed |
| **none** | Work turns into heat at a fixed rate | A falling weight stirs water and warms it by a fixed amount per unit of work: energy conservation (C1) measured in the everyday cell, where the list has only C3 today. | Joule, Philosophical Transactions 140, 61 (1850) | checked against a scan of the paper (title, journal, volume, year, pages 61 to 82) |
| **many** | Grains in water jiggle as molecules of a definite number require | The spread of Brownian grains with height and time gives Avogadro's number, in agreement with other routes: heat is the motion of countable parts. | Perrin, Annales de Chimie et de Physique (1909) | unconfirmed: cited from memory, not re-opened |

If only one were added, the neutron interferometer result (Colella, Overhauser and Werner) is the natural first: it is raw, it is the oldest, and its phase needs ħ and g together and nothing else. A window would have to be taken from the paper itself, which has not been done here.

## A first target for Root Composition

[Root Composition](https://github.com/BrennanRPope/root-composition) is the owner's own theory, built on one operation, a ∘ₖ b = a + b + k·ab, read as lines y = mx + b. It claims to unify, so it is graded on all 62 targets, and on Dec 5, 2026 it has met none. The owner's question was which regime it can claim first: "I'm trying to cover both the small and the large, but we have 0 right now." What follows is read from its answer sheet and its own status page on that day. It is advice, not a score.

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

**Where small and large would first meet.** The empty ħ G cell is worth the owner's eye for this theory in particular. Its gravity is a clock rate at each place and its quantum side is a turning rate, and the neutron interferometer phase is exactly a difference of clock rates read as a turn. That is a pointer, not a claim: today it would need the energy-as-turning-rate reading (labelled adapted) and the hand-added coupling of energy to clocks (labelled unproven), so it is further off than L1. But it is the only measured place where the theory's two halves could be tested together, and the list does not ask about it yet.

## What is a judgment here

- The placements are a first pass by one reader, under the rule above. The reasons are in the table so each can be argued with.
- "Claimed by" is worked out from declared domains. It is not a statement by any theory about regimes.
- The proposals are not audited the way targets are. Each needs its source re-opened and a window taken from it before it could be a target.
- The Root Composition section reads that theory's own pages as they stood on Dec 5, 2026, and will go stale as its work moves.
