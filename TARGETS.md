# The targets

Written by `scripts/targets_md.py` from [RealityCheck/Targets.lean](RealityCheck/Targets.lean); edit that file, not this one.

60 targets. Each has a goal a theory can prove in Lean: **To pass** says it in words, and [RealityCheck/Goals.lean](RealityCheck/Goals.lean) states it exactly, about the pieces a theory hands over ([RealityCheck/Model.lean](RealityCheck/Model.lean)). A target counts as met only with a proof of that goal, which Lean checks.

**Raw** means read off the experiment; **fitted** means the number passed through another theory's model on the way, so a different theory should refit the raw data before claiming a match. A **range** is a number the theory must predict, in the unit given.

## Matter and particles

| Id | What is observed | Measured | How it was got | To pass | Range |
|---|---|---|---|---|---|
| M1 | Some particles last indefinitely: the electron and the proton have never been seen to decay. | Electron lifetime over 6.6 × 10²⁸ years; proton over 10³⁴ years. | raw: Borexino 2015; Super-Kamiokande | Decays conserve charge and baryon number, and some kind carries charge and some kind carries baryon number. |  |
| M2 | Unstable particles decay at random, each kind with its own fixed half-life, so a sample falls off exponentially. | Free neutron lifetime about 878 s in bottles and 888 s in beams, a disagreement still open. | raw: UCNtau 2021 and beam experiments | Some kind decays, and every kind that can decay has a survival chance with S(0) = 1, S(t + s) = S(t)·S(s) and S(t) < 1 for some t: exponential decay with one rate per kind. |  |
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Particle Data Group tables; every electron 0.51099895 MeV. | raw | Rest mass depends only on kind, and not every kind has the same mass. |  |
| M4 | Charge comes in whole steps of the electron's charge; quarks carry thirds and are never seen alone. | No free fractional charge in any search. | raw: Millikan 1913; Perl et al. 2009 | There is a unit charge e: every charge is a whole multiple of e/3, every kind that can exist alone has a whole multiple of e, and some kind's charge is not a whole multiple of e. |  |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | Neutron interferometry sees the sign flip at 360° and the return at 720°. | raw: Rauch et al. 1975; Werner et al. 1975 | A full turn multiplies every half-odd-spin state by −1, two full turns bring it back, and such a state exists that −1 changes. |  |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | Atomic shells and white dwarfs; Hanbury Brown–Twiss bunching of photons. | raw: Pauli 1925; Hanbury Brown and Twiss 1956 | Two identical half-odd-spin particles can't share a state (the pair state is zero), and two particles of one whole-spin kind have a symmetric pair state. |  |
| M7 | Particles of one kind are exactly identical: swapping two changes nothing measurable. | Bose–Einstein condensates and Fermi gases follow counting for indistinguishable particles. | raw: Anderson et al. 1995; DeMarco and Jin 1999 | Every observable gives the same value after swapping two particles, and observables are not all constant. |  |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | Proton and antiproton charge-to-mass ratios agree to 16 parts per trillion. | raw: BASE, Borchert et al. 2022 | Every kind has an antikind of equal mass and opposite charge (and the antikind's antikind is itself), the photon is massless and neutral, and some charged particle and its antiparticle can turn into two photons. |  |
| M9 | Matter comes in three copies (generations) that differ only in mass. | The electron, muon and tau share charge, spin and every other quantum number and weigh 0.511, 105.66 and 1776.9 MeV; the Z boson's width allows 2.984 ± 0.008 light neutrino kinds. | raw: Particle Data Group masses; the neutrino count is fitted through the Standard Model's Z line shape (LEP 2006) | Three charged kinds share charge, spin ½, baryon number 0, no colour and weak charge, with three different masses, and every kind with that charge, spin, baryon number and no colour is one of them. |  |
| M10 | Quarks are confined: they come in colourless threes and pairs, and pulling them apart makes new particles, not free quarks. | No free quark seen; collisions make jets. | raw | Every kind that can exist alone is colourless, some quark kind is not, and the energy to pull a quark pair apart passes any bound. |  |
| M11 | Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the proton's charge radius is about 0.84 fm. | Electron: colliders and g − 2; proton: muonic hydrogen. | fitted: radius extracted with QED bound-state theory (Pohl et al. 2010) | Predict the electron's size bound and the proton's charge radius: the electron's size in zeptometres (10⁻²¹ m) in 0 to 1000, and the proton's radius in units of 10⁻⁴ fm in 8400 to 8417. |  |
| M12 | The universe holds far more matter than antimatter. | About 6.1 baryons per 10¹⁰ photons. | fitted: CMB and light elements, through ΛCDM | Predict the number of baryons per 10¹² photons in the measured range. | 604 to 620 (baryons per 10¹² photons) |

## Forces

| Id | What is observed | Measured | How it was got | To pass | Range |
|---|---|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is a wave of the same field. | Coulomb's exponent is 2 to within (2.7 ± 3.1) × 10⁻¹⁶. | raw: Williams, Faller and Hill 1971 | At long range the electric force goes as k·q₁q₂/r² for some k > 0, and the field's waves exist and all move at c. |  |
| F2 | The weak force acts only on left-handed matter (parity is broken). | Cobalt-60 electrons come out preferentially against the nuclear spin. | raw: Wu et al. 1957 | The weak force acts only on left-handed states: right-handed kinds have no weak charge, and some left-handed kind has one. |  |
| F3 | The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range. | Deep inelastic scattering; the hadron spectrum. | fitted: through QCD | The strong coupling is positive and shrinks as the energy grows (so it is weak at short distance and strong at long distance). |  |
| F4 | Forces are carried by whole-spin particles: the photon, the W and Z, and gluons. | All four kinds observed, with spin 1. | raw | Force carriers exist, the photon is one, and every carrier has spin 1. |  |
| F5 | Particles get their masses from a field whose quantum is a spin-0 boson. | A Higgs boson near 125 GeV, couplings growing with mass. | fitted: ATLAS and CMS 2012 onward, through the Standard Model | A spin-0 kind exists, its predicted mass lies in the measured range (in units of 10 MeV), and every spin-½ kind's mass is its coupling times one shared value v > 0. | 12491 to 12559 (units of 10 MeV) |

## Gravity

| Id | What is observed | Measured | How it was got | To pass | Range |
|---|---|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | Equal to about 1 part in 10¹⁵. | raw: MICROSCOPE 2022 | Bodies of different makeup exist, and every body falls along the same path from the same start. |  |
| G2 | Gravity pulls as 1/r² at long range, grows with mass and never cancels. | Planetary orbits and lunar laser ranging; lab tests down to about 50 µm. | raw: Lee et al. 2020 and others | At long range the pull goes as G·m₁m₂/r² for some G > 0. |  |
| G3 | Light grazing the Sun bends. | About 1.7511 arcseconds at the limb. | fitted: VLBI deflections reported as the PPN parameter γ | Predict the bending of light at the Sun's limb in the measured range. | 1750800 to 1751500 (microarcseconds) |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | 42.98 ± 0.04 arcseconds per century. | fitted: residual from planetary ephemerides, which are fitted in the PPN framework | Predict Mercury's extra turn in the measured range. | 4290 to 4306 (hundredths of an arcsecond per century) |
| G5 | Clocks run slower lower down in a gravitational field. | Seen over 22.5 m (Pound–Rebka 1960) and 33 cm (optical clocks, Chou et al. 2010); GPS corrects for it. | raw | Clock rates at two places differ by the potential difference over c², up to second order in the potentials, and the potential is not the same everywhere. |  |
| G6 | Orbiting pairs lose energy to gravitational waves, which travel at light speed with two polarizations. | PSR B1913+16's orbit shrinks: its period changes by −2.398 ± 0.004 × 10⁻¹² s/s once the galaxy's pull is taken out; GW170817's waves matched light speed to about 10⁻¹⁵; detector networks see the two tensor polarizations. | fitted: the pulsar's masses come from general relativity's timing parameters | Gravitational waves move at c; for a direction of travel there are exactly two modes, and a turn about that direction turns them by twice its angle (spin 2); and the predicted orbit decay of the binary pulsar PSR B1913+16 lies in the measured range (units of 10⁻¹⁵ s/s). | -2406 to -2390 (units of 10⁻¹⁵ s/s) |
| G7 | Black holes exist: they merge, ring down and cast shadows, and a merger never shrinks the horizon. | LIGO–Virgo signals; Event Horizon Telescope images of M87* and Sgr A*; in GW250114 the final horizon's area came out larger than the two starting ones together. | fitted: signals and horizon areas matched to general relativity's templates | Solutions with horizons exist and two of them merge into a third; every horizon has a positive area, and the final area is at least the two starting areas together. |  |
| G8 | A spinning mass drags the space round it. | Gravity Probe B: 37.2 ± 7.2 milliarcseconds per year. | raw: Everitt et al. 2011 | Predict Gravity Probe B's frame-dragging rate in the measured range. | 228 to 516 (tenths of a milliarcsecond per year) |
| G9 | Galaxies spin faster at their edges than their visible matter explains. | NGC 3198 turns at about 150 km/s out to 30 kpc, far past most of its light. | raw: H I rotation curve (Begeman 1989); the visible mass given as data uses a fitted mass-to-light ratio; the ±6 km/s window is a round figure, not yet checked against the printed error bars | Given NGC 3198's visible mass as data, predict its rotation speed far out in the measured range. | 144 to 156 (km/s) |

## Light, the speed limit and moving frames

| Id | What is observed | Measured | How it was got | To pass | Range |
|---|---|---|---|---|---|
| L1 | There is one top speed, the same for every observer. | Light speed doesn't depend on the source or the observer's motion. | raw: Michelson–Morley 1887 and successors | There is a speed c > 0 that some velocity has; adding a slower velocity to it gives c again; adding two slower velocities stays slower; and slower nonzero speeds exist. |  |
| L2 | The laws are the same in every moving frame: there is no preferred frame. | Lorentz violation limited to below about 10⁻¹⁸ in clock and spin tests. | raw | Boosting an allowed history by any slower-than-light velocity gives an allowed history, and some boost changes some allowed history (so the boosts are real). |  |
| L3 | Space has three directions and time has one. | Everyday and orbital physics; 1/r² forces. | raw | Spacetime has signature (3, 1): four displacements give every displacement exactly one way, and in them the interval is −a₀² + a₁² + a₂² + a₃². |  |
| L4 | Nothing outruns light, and causes come before their effects. | No faster-than-light signal ever seen. | raw | Every influence goes forward in time and no farther than light goes in that time, and some influence exists. |  |
| L5 | Moving clocks run slow and moving rulers shorten. | Muons in a storage ring live longer by their speed's factor. | raw: Bailey et al. 1977 | A clock moving at speed v below c runs at a rate r > 0 with r²c² = c² − v² (slower by γ). |  |
| L6 | Two boosts in different directions leave a rotation (Thomas precession). | The factor ½ in atomic fine structure. | raw | Two boosts make a boost followed by a rotation (a map keeping time and interval), and for some pair the rotation can't be left out. |  |

## Quantum behaviour

| Id | What is observed | Measured | How it was got | To pass | Range |
|---|---|---|---|---|---|
| Q1 | Order matters: measuring position then momentum is not the same as measuring them the other way round. | Sequential measurements of non-commuting quantities. | raw | i² = −1, and position and momentum don't commute: xp − px = iħ, which is not zero. |  |
| Q2 | Single particles interfere with themselves, even sent one at a time. | Electron double slit built up one dot at a time. | raw: Tonomura et al. 1989 | Two paths interfere: for some detector and two path states, the squared amplitude of the sum is not the sum of the squared amplitudes. |  |
| Q3 | Odds are the squared size of an amplitude (the Born rule). | Three-slit tests limit any extra interference term to about 10⁻². | raw: Sinha et al. 2010 | A unit state exists, and for a unit state each outcome's probability is the squared size of its amplitude. |  |
| Q4 | Amplitudes need complex numbers; real ones are not enough. | In the network game of Renou et al. (2021) real amplitudes reach at most about 7.66 and complex ones 6√2 ≈ 8.485. Experiments scored 8.09 ± 0.01 (superconducting qubits) and 7.83 ± 0.03 (photons). The 7.66 bound assumes the two sources are independent (Hoffreumon and Woods 2026). | raw: Chen et al. 2022; Wu et al. 2022 | Amplitudes have an i with i² = −1, and the theory's best score in the three-party network game of Renou et al. (2021) lies above the best real-amplitude score, 7.66, and at most quantum theory's 6√2 (thousandths). | 7661 to 8486 (thousandths of a point) |
| Q5 | Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal. | Loophole-free Bell tests. | raw: Hensen et al. 2015; Giustina et al. 2015; Shalm et al. 2015 | The CHSH sum never passes 2√2 (its square is at most 8), reaches it, and Alice's odds don't depend on Bob's setting. |  |
| Q6 | A measurement gives one definite result. | Every detector click. | raw | Measuring again at once gives the same result: some outcome can occur, and an outcome that can occur has probability 1 in the state it leaves. |  |
| Q7 | Energy comes in quanta set by Planck's constant, and bound systems have discrete levels. | Hydrogen's ionization energy is 13.598434 eV, and its spectral lines are sharp. | raw | Hydrogen's bound levels rise in steps and are its only bound energies, and its predicted ionization energy lies in the measured range (meV). | 13598 to 13599 (meV) |
| Q8 | The electron's magnetic moment is g/2 = 1.00115965218059(13). | Measured in a Penning trap. | raw: Fan et al. 2023 | Predict the electron's g/2 in the measured range. | 100115965218033 to 100115965218085 (units of 10⁻¹⁴) |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | Every test of the uncertainty relation. | raw | ħ > 0, a unit state exists, and in every unit state the spreads of position and momentum multiply to at least ħ/2. |  |

## Time, heat and information

| Id | What is observed | Measured | How it was got | To pass | Range |
|---|---|---|---|---|---|
| T1 | Time has a direction: we remember the past, not the future. | Everyday experience; every record. | raw | Records point one way: from the starting condition, a history holds records only of earlier steps, and some record forms. |  |
| T2 | The entropy of a closed system never falls (the second law). | No exception ever seen. | raw | From the starting condition, entropy never falls along a history, and it rises somewhere. |  |
| T3 | Erasing a bit of information costs at least kT ln 2 of heat. | Landauer's bound reached in a colloidal bit. | raw: Bérut et al. 2012 | Boltzmann's constant is positive, and erasing a bit at temperature T > 0 releases at least kT·ln 2 of heat, with ln 2 between 0.6931 and 0.6932, and the bound is reached to that accuracy. |  |
| T4 | Closed quantum systems lose no information: their evolution can be undone. | Spin echoes and reversed evolutions. | raw | The evolution can be undone exactly. |  |

## What is conserved

| Id | What is observed | Measured | How it was got | To pass | Range |
|---|---|---|---|---|---|
| C1 | Energy is conserved. | In every closed process measured. | raw | The total energy stays the same under evolution and isn't the same for every state, and some evolution moves energy between the two parts. |  |
| C2 | Momentum is conserved. | In every collision measured. | raw | The total momentum stays the same under evolution and isn't the same for every state, and some evolution moves momentum between the two parts. |  |
| C3 | Angular momentum is conserved. | In every closed process measured. | raw | The total angular momentum stays the same under evolution and isn't the same for every state, and some evolution moves angular momentum between the two parts. |  |
| C4 | Electric charge is conserved. | The electron's stability (M1) is its sharpest test. | raw: Borexino 2015 | The total charge stays the same under evolution and isn't the same for every state, and some evolution moves charge between the two parts. |  |

## The universe as a whole

| Id | What is observed | Measured | How it was got | To pass | Range |
|---|---|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster. | Hubble's constant 67 to 73 km/s/Mpc, two methods in tension. | fitted: distance ladder, or CMB through ΛCDM | The scale factor is growing now, and nearby galaxies recede at H times their distance for some H > 0. |  |
| K2 | The expansion is speeding up. | Distant supernovae fainter than a slowing universe allows. | fitted: Riess et al. 1998; Perlmutter et al. 1999, through Friedmann models | The expansion is speeding up now: near now the scale factor bends upward. |  |
| K3 | Space is filled with light from a hot, even early universe, the same in every direction to 1 part in 10⁵. | The CMB's temperature is 2.72548 ± 0.00057 K. | raw: COBE FIRAS, Fixsen 2009 | The afterglow is a blackbody (photons per mode n(ν) with 1 + 1/n multiplying when frequencies add, which is n = 1/(e^(hν/kT) − 1)), even in every direction to 2 parts in 10⁴, and not perfectly even. Its temperature is data, not a goal. |  |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | Helium-4 about 24.5% by mass. | fitted: through Big Bang nucleosynthesis | Given the baryon density as data, predict the helium-4 mass fraction in the measured range. | 2390 to 2510 (parts in 10⁴ by mass) |
| K5 | Galaxies and clusters grew from small early ripples. | Galaxy surveys and the CMB's spots. | fitted: through ΛCDM | In the matter era a small positive ripple keeps growing. |  |
| K6 | Space is close to flat on the largest scales. | Ω_k = 0.0007 ± 0.0019. | fitted: CMB and galaxy clustering, through ΛCDM | Predict the spatial curvature Ω_k in the measured range. | -40 to 45 (parts in 10⁴) |

## The numbers nature picked

| Id | What is observed | Measured | How it was got | To pass | Range |
|---|---|---|---|---|---|
| N1 | Electromagnetism's strength, the fine-structure constant α. | 1/α = 137.035999 to nine figures; the caesium and rubidium measurements disagree in the tenth. | fitted: atom recoil with QED | Predict 1/α in the measured range. | 137035999000 to 137035999300 (units of 10⁻⁹ in 1/α) |
| N2 | The proton is 1836.15267343 times as heavy as the electron. | CODATA 2018 and 2022. | fitted: Penning traps with bound-state QED | Predict the proton-to-electron mass ratio in the measured range. | 183615267321 to 183615267365 (units of 10⁻⁸) |
| N3 | The muon is 206.7682830 times as heavy as the electron. | CODATA 2018 and 2022. | fitted: muonium spectroscopy with QED | Predict the muon-to-electron mass ratio in the measured range. | 2067682738 to 2067682922 (units of 10⁻⁷) |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | About 8.09 × 10⁻³⁷, from G, the proton's mass and its charge. | raw | Predict the ratio of gravity's pull to the electric push between two protons in the measured range. | 8090 to 8096 (units of 10⁻⁴⁰) |
| N5 | The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units. | About 2.9 × 10⁻¹²² in Planck units, from the speeding-up expansion (K2). | fitted: through ΛCDM | Predict the cosmological constant in Planck units (Λ times the Planck length squared) in the measured range. | 200 to 400 (units of 10⁻¹²⁴) |
