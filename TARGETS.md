# The targets

Written by `scripts/targets_md.py` from [RealityCheck/Targets.lean](RealityCheck/Targets.lean); edit that file, not this one.

60 targets. **Raw** means read off the experiment; **fitted** means the number passed through another theory's model on the way, so a different theory should refit the raw data before claiming a match. A **range** is a number the theory must predict, in the unit given.

## Matter and particles

| Id | What is observed | Measured | How it was got | Range |
|---|---|---|---|---|
| M1 | Some particles last indefinitely: the electron and the proton have never been seen to decay. | Electron lifetime over 6.6 × 10²⁸ years; proton over 10³⁴ years. | raw: Borexino 2015; Super-Kamiokande |  |
| M2 | Unstable particles decay at random, each kind with its own fixed half-life, so a sample falls off exponentially. | Free neutron lifetime about 878 s in bottles and 888 s in beams, a disagreement still open. | raw: UCNtau 2021 and beam experiments |  |
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Particle Data Group tables; every electron 0.51099895 MeV. | raw |  |
| M4 | Charge comes in whole steps of the electron's charge; quarks carry thirds and are never seen alone. | No free fractional charge in any search. | raw: Millikan 1913; Perl et al. 2009 |  |
| M5 | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | Neutron interferometry sees the sign flip at 360° and the return at 720°. | raw: Rauch et al. 1975; Werner et al. 1975 |  |
| M6 | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | Atomic shells and white dwarfs; Hanbury Brown–Twiss bunching of photons. | raw: Pauli 1925; Hanbury Brown and Twiss 1956 |  |
| M7 | Particles of one kind are exactly identical: swapping two changes nothing measurable. | Bose–Einstein condensates and Fermi gases follow counting for indistinguishable particles. | raw: Anderson et al. 1995; DeMarco and Jin 1999 |  |
| M8 | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | Proton and antiproton charge-to-mass ratios agree to 16 parts per trillion. | raw: BASE, Borchert et al. 2022 |  |
| M9 | Matter comes in three copies (generations) that differ only in mass. | The Z boson's width allows 2.984 ± 0.008 light neutrino kinds. | fitted: LEP 2006, through the Standard Model's Z line shape |  |
| M10 | Quarks are confined: they come in colourless threes and pairs, and pulling them apart makes new particles, not free quarks. | No free quark seen; collisions make jets. | raw |  |
| M11 | Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the proton's charge radius is about 0.84 fm. | Electron: colliders and g − 2; proton: muonic hydrogen. | fitted: radius extracted with QED bound-state theory (Pohl et al. 2010) |  |
| M12 | The universe holds far more matter than antimatter. | About 6 baryons per 10¹⁰ photons. | fitted: CMB and light elements, through ΛCDM |  |

## Forces

| Id | What is observed | Measured | How it was got | Range |
|---|---|---|---|---|
| F1 | Charges pull or push as 1/r², and light is a wave of the same field. | Coulomb's exponent is 2 to within (2.7 ± 3.1) × 10⁻¹⁶. | raw: Williams, Faller and Hill 1971 |  |
| F2 | The weak force acts only on left-handed matter (parity is broken). | Cobalt-60 electrons come out preferentially against the nuclear spin. | raw: Wu et al. 1957 |  |
| F3 | The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range. | Deep inelastic scattering; the hadron spectrum. | fitted: through QCD |  |
| F4 | Forces are carried by whole-spin particles: the photon, the W and Z, and gluons. | All four kinds observed, with spin 1. | raw |  |
| F5 | Particles get their masses from a field whose quantum is a spin-0 boson. | A Higgs boson near 125 GeV, couplings growing with mass. | fitted: ATLAS and CMS 2012 onward, through the Standard Model |  |

## Gravity

| Id | What is observed | Measured | How it was got | Range |
|---|---|---|---|---|
| G1 | Everything falls the same way, whatever it is made of. | Equal to about 1 part in 10¹⁵. | raw: MICROSCOPE 2022 |  |
| G2 | Gravity pulls as 1/r² at long range, grows with mass and never cancels. | Planetary orbits and lunar laser ranging; lab tests down to about 50 µm. | raw: Lee et al. 2020 and others |  |
| G3 | Light grazing the Sun bends. | About 1.7511 arcseconds at the limb. | fitted: VLBI deflections reported as the PPN parameter γ | 1750800 to 1751500 (microarcseconds) |
| G4 | Mercury's orbit turns faster than Newton's pull from the other planets explains. | 42.98 ± 0.04 arcseconds per century. | fitted: residual from planetary ephemerides, which are fitted in the PPN framework | 4290 to 4306 (hundredths of an arcsecond per century) |
| G5 | Clocks run slower lower down in a gravitational field. | Seen over 22.5 m (Pound–Rebka 1960) and 33 cm (optical clocks, Chou et al. 2010); GPS corrects for it. | raw |  |
| G6 | Orbiting pairs lose energy to gravitational waves, which travel at light speed with two polarizations. | Binary pulsar orbits shrink; GW170817's waves matched light speed to about 10⁻¹⁵. | fitted: orbit decay compared through general relativity's quadrupole formula |  |
| G7 | Black holes exist: they merge, ring down and cast shadows. | LIGO–Virgo signals; Event Horizon Telescope images of M87* and Sgr A*. | fitted: signals matched to general relativity's templates |  |
| G8 | A spinning mass drags the space round it. | Gravity Probe B: 37.2 ± 7.2 milliarcseconds per year. | raw: Everitt et al. 2011 |  |
| G9 | Galaxies spin faster at their edges than their visible matter explains. | Flat rotation curves. | raw: Rubin and Ford 1970 onward |  |

## Light, the speed limit and moving frames

| Id | What is observed | Measured | How it was got | Range |
|---|---|---|---|---|
| L1 | There is one top speed, the same for every observer. | Light speed doesn't depend on the source or the observer's motion. | raw: Michelson–Morley 1887 and successors |  |
| L2 | The laws are the same in every moving frame: there is no preferred frame. | Lorentz violation limited to below about 10⁻¹⁸ in clock and spin tests. | raw |  |
| L3 | Space has three directions and time has one. | Everyday and orbital physics; 1/r² forces. | raw |  |
| L4 | Nothing outruns light, and causes come before their effects. | No faster-than-light signal ever seen. | raw |  |
| L5 | Moving clocks run slow and moving rulers shorten. | Muons in a storage ring live longer by their speed's factor. | raw: Bailey et al. 1977 |  |
| L6 | Two boosts in different directions leave a rotation (Thomas precession). | The factor ½ in atomic fine structure. | raw |  |

## Quantum behaviour

| Id | What is observed | Measured | How it was got | Range |
|---|---|---|---|---|
| Q1 | Order matters: measuring position then momentum is not the same as measuring them the other way round. | Sequential measurements of non-commuting quantities. | raw |  |
| Q2 | Single particles interfere with themselves, even sent one at a time. | Electron double slit built up one dot at a time. | raw: Tonomura et al. 1989 |  |
| Q3 | Odds are the squared size of an amplitude (the Born rule). | Three-slit tests limit any extra interference term to about 10⁻². | raw: Sinha et al. 2010 |  |
| Q4 | Amplitudes need complex numbers; real ones are not enough. | Network experiments rule out real-number quantum theory. | raw: Li et al. 2022; Chen et al. 2022 |  |
| Q5 | Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal. | Loophole-free Bell tests. | raw: Hensen et al. 2015; Giustina et al. 2015; Shalm et al. 2015 |  |
| Q6 | A measurement gives one definite result. | Every detector click. | raw |  |
| Q7 | Energy comes in quanta set by Planck's constant, and bound systems have discrete levels. | Atomic spectra; the photoelectric effect. | raw |  |
| Q8 | The electron's magnetic moment is g/2 = 1.00115965218059(13). | Measured in a Penning trap. | raw: Fan et al. 2023 | 100115965218033 to 100115965218085 (units of 10⁻¹⁴) |
| Q9 | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | Every test of the uncertainty relation. | raw |  |

## Time, heat and information

| Id | What is observed | Measured | How it was got | Range |
|---|---|---|---|---|
| T1 | Time has a direction: we remember the past, not the future. | Everyday experience; every record. | raw |  |
| T2 | The entropy of a closed system never falls (the second law). | No exception ever seen. | raw |  |
| T3 | Erasing a bit of information costs at least kT ln 2 of heat. | Landauer's bound reached in a colloidal bit. | raw: Bérut et al. 2012 |  |
| T4 | Closed quantum systems lose no information: their evolution can be undone. | Spin echoes and reversed evolutions. | raw |  |

## What is conserved

| Id | What is observed | Measured | How it was got | Range |
|---|---|---|---|---|
| C1 | Energy is conserved. | In every closed process measured. | raw |  |
| C2 | Momentum is conserved. | In every collision measured. | raw |  |
| C3 | Angular momentum is conserved. | In every closed process measured. | raw |  |
| C4 | Electric charge is conserved. | The electron's stability (M1) is its sharpest test. | raw: Borexino 2015 |  |

## The universe as a whole

| Id | What is observed | Measured | How it was got | Range |
|---|---|---|---|---|
| K1 | The universe expands: farther galaxies recede faster. | Hubble's constant 67 to 73 km/s/Mpc, two methods in tension. | fitted: distance ladder, or CMB through ΛCDM |  |
| K2 | The expansion is speeding up. | Distant supernovae fainter than a slowing universe allows. | fitted: Riess et al. 1998; Perlmutter et al. 1999, through Friedmann models |  |
| K3 | Space is filled with light from a hot, even early universe, the same in every direction to 1 part in 10⁵. | The CMB's temperature is 2.72548 ± 0.00057 K. | raw: COBE FIRAS, Fixsen 2009 | 2724910 to 2726050 (microkelvin) |
| K4 | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | Helium-4 about 24.5% by mass. | fitted: through Big Bang nucleosynthesis |  |
| K5 | Galaxies and clusters grew from small early ripples. | Galaxy surveys and the CMB's spots. | fitted: through ΛCDM |  |
| K6 | Space is close to flat on the largest scales. | Curvature consistent with zero to about 0.2%. | fitted: CMB and galaxy clustering, through ΛCDM |  |

## The numbers nature picked

| Id | What is observed | Measured | How it was got | Range |
|---|---|---|---|---|
| N1 | Electromagnetism's strength, the fine-structure constant α. | 1/α = 137.035999 to nine figures; the caesium and rubidium measurements disagree in the tenth. | fitted: atom recoil with QED | 137035999000 to 137035999300 (units of 10⁻⁹ in 1/α) |
| N2 | The proton is 1836.15267343 times as heavy as the electron. | CODATA 2018 and 2022. | fitted: Penning traps with bound-state QED | 183615267321 to 183615267365 (units of 10⁻⁸) |
| N3 | The muon is 206.7682830 times as heavy as the electron. | CODATA 2018 and 2022. | fitted: muonium spectroscopy with QED | 2067682738 to 2067682922 (units of 10⁻⁷) |
| N4 | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | From G, the proton's mass and its charge. | raw |  |
| N5 | The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units. | From the speeding-up expansion (K2). | fitted: through ΛCDM |  |
