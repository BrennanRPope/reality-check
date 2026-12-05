import RealityCheck.Basic

/-!
# Reality Check: the targets

One line per target: `t id area observed measured via goal`. Each target is stated about what is
observed, never about a theory. `via` says how the number was got: **raw** means read off the
experiment; **fitted** means it passed through another theory's model on the way (for example the PPN
framework of metric gravity, ΛCDM or QED), so a theory that isn't that one should refit the raw data
before claiming a match. Intervals are about two standard deviations, rounded outward; tighten them
against the source.

Ids are permanent: a retired target keeps its id and is never reused.
-/

namespace RealityCheck

def targets : List Target := [
  -- Matter and particles
  t "M1" .matter "Some particles last indefinitely: the electron and the proton have never been seen to decay." "Electron lifetime over 6.6 × 10²⁸ years; proton over 10³⁴ years." "raw: Borexino 2015; Super-Kamiokande"
    "Decays conserve charge and baryon number and go downhill in mass (the products together weigh less than what decayed), and some charged kind and some baryon-carrying kind do decay. So the lightest charged kind has nothing to decay into.",
  t "M2" .matter "Unstable particles decay at random, each kind with its own fixed half-life, so a sample falls off exponentially." "Free neutron lifetime about 878 s in bottles and 888 s in beams, a disagreement still open." "raw: UCNtau 2021 and beam experiments"
    "Some kind decays, and every kind that can decay has a survival chance S with S(0) = 1, never zero and never rising, and memoryless over some time step τ > 0: S(t + τ) = S(τ)·S(t) with S(τ) < 1 (exponential decay, read every τ).",
  t "M3" .matter "Particles come in a few discrete kinds, and every particle of a kind has the same mass." "Particle Data Group tables; every electron 0.51099895 MeV." "raw"
    "A state's rest mass is its kind's mass, two different states share a kind, and not every state has the same mass.",
  t "M4" .matter "Charge comes in whole steps of the electron's charge; quarks carry thirds and are never seen alone." "No free fractional charge in any search." "raw: Millikan 1913; Perl et al. 2009"
    "There is a unit charge e: every charge is a whole multiple of e/3, every kind that can exist alone has a whole multiple of e, some charged kind can exist alone, and some kind's charge is not a whole multiple of e.",
  t "M5" .matter "Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back." "Neutron interferometry sees the sign flip at 360° and the return at 720°." "raw: Rauch et al. 1975; Werner et al. 1975"
    "A full turn multiplies every half-odd-spin state by −1, two full turns bring it back, such a state exists that −1 changes, and a full turn leaves every whole-spin state alone.",
  t "M6" .matter "Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch." "Atomic shells and white dwarfs; Hanbury Brown–Twiss bunching of photons." "raw: Pauli 1925; Hanbury Brown and Twiss 1956"
    "Two identical half-odd-spin particles can't share a state (the pair state is zero) though two of one kind in different states can coexist, and two particles of one whole-spin kind have a symmetric pair state and can share a state.",
  t "M7" .matter "Particles of one kind are exactly identical: swapping two changes nothing measurable." "Bose–Einstein condensates and Fermi gases follow counting for indistinguishable particles." "raw: Anderson et al. 1995; DeMarco and Jin 1999"
    "Every observable gives the same value after swapping two particles, swapping twice is doing nothing, some swap changes the pair state, and observables are not all constant.",
  t "M8" .matter "Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light." "Proton and antiproton charge-to-mass ratios agree to 16 parts per trillion." "raw: BASE, Borchert et al. 2022"
    "Every kind has an antikind of equal mass and opposite charge (and the antikind's antikind is itself), the photon is massless and neutral, whatever turns into whatever keeps the total charge, and some massive charged particle and its antiparticle can turn into two photons.",
  t "M9" .matter "Matter comes in three copies (generations) that differ only in mass." "The electron, muon and tau share charge, spin and every other quantum number and weigh 0.511, 105.66 and 1776.9 MeV; the Z boson's width allows 2.984 ± 0.008 light neutrino kinds." "raw: Particle Data Group masses; the neutrino count is fitted through the Standard Model's Z line shape (LEP 2006)"
    "Three charged kinds share charge, spin ½, baryon number 0, no colour and weak charge, with three different masses, and every kind with that charge, spin, baryon number and no colour is one of them.",
  t "M10" .matter "Quarks are confined: they come in colourless threes and pairs, and pulling them apart makes new particles, not free quarks." "No free quark seen; collisions make jets." "raw"
    "Some kind can exist alone, every kind that can is colourless, some quark kind is not, and the energy to pull a quark pair apart passes any bound.",
  t "M11" .matter "Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the proton's charge radius is about 0.84 fm." "Electron: colliders and g − 2; proton: muonic hydrogen." "fitted: radius extracted with QED bound-state theory (Pohl et al. 2010)"
    "Predict the electron's size bound and the proton's charge radius: the electron's size in zeptometres (10⁻²¹ m) in 0 to 1000, and the proton's radius in the measured range." (.interval "units of 10⁻⁴ fm, the proton's radius" 8400 8417),
  t "M12" .matter "The universe holds far more matter than antimatter." "About 6.1 baryons per 10¹⁰ photons." "fitted: CMB and light elements, through ΛCDM"
    "Predict the number of baryons per 10¹² photons in the measured range." (.interval "baryons per 10¹² photons" 604 620),
  -- Forces
  t "F1" .forces "Charges pull or push as 1/r², and light is a wave of the same field." "Coulomb's exponent is 2 to within (2.7 ± 3.1) × 10⁻¹⁶." "raw: Williams, Faller and Hill 1971"
    "At long range the electric force goes as k·q₁q₂/r² for some k > 0, and the field's waves exist and all move at c > 0.",
  t "F2" .forces "The weak force acts only on left-handed matter (parity is broken)." "Cobalt-60 electrons come out preferentially against the nuclear spin." "raw: Wu et al. 1957"
    "The weak force acts only on left-handed states: right-handed kinds exist and have no weak charge, no kind is both, and some left-handed kind has a weak charge.",
  t "F3" .forces "The strong force binds quarks into protons and neutrons, weakens at short range and strengthens at long range." "Deep inelastic scattering; the hadron spectrum." "fitted: through QCD"
    "The strong coupling is positive and shrinks as the energy grows (so it is weak at short distance and strong at long distance).",
  t "F4" .forces "Forces are carried by whole-spin particles: the photon, the W and Z, and gluons." "All four kinds observed, with spin 1." "raw"
    "The photon is a force carrier, a massive carrier exists too, every carrier has spin 1, and not every kind is a carrier.",
  t "F5" .forces "Particles get their masses from a field whose quantum is a spin-0 boson." "A Higgs boson near 125 GeV, couplings growing with mass." "fitted: ATLAS and CMS 2012 onward, through the Standard Model"
    "A spin-0 kind exists, its predicted mass lies in the measured range (in units of 10 MeV), and every spin-½ kind's mass is its coupling times one shared value v > 0." (.interval "units of 10 MeV" 12491 12559),
  -- Gravity
  t "G1" .gravity "Everything falls the same way, whatever it is made of." "Equal to about 1 part in 10¹⁵." "raw: MICROSCOPE 2022"
    "Bodies of different makeup exist, every body falls along the same path from the same start, and the path does depend on the start.",
  t "G2" .gravity "Gravity pulls as 1/r² at long range, grows with mass and never cancels." "Planetary orbits and lunar laser ranging; lab tests down to about 50 µm." "raw: Lee et al. 2020 and others"
    "At long range the pull goes as G·m₁m₂/r² for some G > 0.",
  t "G3" .gravity "Light grazing the Sun bends." "About 1.7511 arcseconds at the limb." "fitted: VLBI deflections reported as the PPN parameter γ"
    "Predict the bending of light at the Sun's limb in the measured range." (.interval "microarcseconds" 1750800 1751500),
  t "G4" .gravity "Mercury's orbit turns faster than Newton's pull from the other planets explains." "42.98 ± 0.04 arcseconds per century." "fitted: residual from planetary ephemerides, which are fitted in the PPN framework"
    "Predict Mercury's extra turn in the measured range." (.interval "hundredths of an arcsecond per century" 4290 4306),
  t "G5" .gravity "Clocks run slower lower down in a gravitational field." "Seen over 22.5 m (Pound–Rebka 1960) and 33 cm (optical clocks, Chou et al. 2010); GPS corrects for it." "raw"
    "With c > 0, clock rates at two places differ by the potential difference over c², up to second order in the potentials; some place has potential 0 and there are places with a potential as weak as you like but not 0.",
  t "G6" .gravity "Orbiting pairs lose energy to gravitational waves, which travel at light speed with two polarizations." "PSR B1913+16's orbit shrinks: its period changes by −2.398 ± 0.004 × 10⁻¹² s/s once the galaxy's pull is taken out; GW170817's waves matched light speed to about 10⁻¹⁵; detector networks see the two tensor polarizations." "fitted: the pulsar's masses come from general relativity's timing parameters"
    "Gravitational waves move at c > 0; for a direction of travel there are exactly two modes, and a turn about that direction turns them by twice its angle (spin 2); and the predicted orbit decay of the binary pulsar PSR B1913+16 lies in the measured range (units of 10⁻¹⁵ s/s)." (.interval "units of 10⁻¹⁵ s/s" (-2406) (-2390)),
  t "G7" .gravity "Black holes exist: they merge, ring down and cast shadows, and a merger never shrinks the horizon." "LIGO–Virgo signals; Event Horizon Telescope images of M87* and Sgr A*; in GW250114 the final horizon's area came out larger than the two starting ones together." "fitted: signals and horizon areas matched to general relativity's templates"
    "Solutions with horizons exist and two of them merge into a third; every horizon has a positive area, and the final area is at least the two starting areas together.",
  t "G8" .gravity "A spinning mass drags the space round it." "Gravity Probe B: 37.2 ± 7.2 milliarcseconds per year." "raw: Everitt et al. 2011"
    "Predict Gravity Probe B's frame-dragging rate in the measured range." (.interval "tenths of a milliarcsecond per year" 228 516),
  t "G9" .gravity "Galaxies spin faster at their edges than their visible matter explains." "NGC 3198 turns at about 150 km/s out to 30 kpc, far past most of its light." "raw: H I rotation curve (Begeman 1989); the visible mass given as data uses a fitted mass-to-light ratio; the ±6 km/s window is a round figure, not yet checked against the printed error bars"
    "Given NGC 3198's visible mass as data, predict its rotation speed far out in the measured range." (.interval "km/s" 144 156),
  -- Light, the speed limit and moving frames
  t "L1" .light "There is one top speed, the same for every observer." "Light speed doesn't depend on the source or the observer's motion." "raw: Michelson–Morley 1887 and successors"
    "There is a speed c > 0 that some velocity has; adding a slower velocity to it gives c again; adding two slower velocities stays slower; slower nonzero speeds exist; and some two slower velocities compose to one faster than either.",
  t "L2" .light "The laws are the same in every moving frame: there is no preferred frame." "Lorentz violation limited to below about 10⁻¹⁸ in clock and spin tests." "raw"
    "Boosting an allowed history by any slower-than-light velocity gives an allowed history; every such boost is undone by another; the laws rule some history out; and some boost changes some allowed history (so the boosts are real).",
  t "L3" .light "Space has three directions and time has one." "Everyday and orbital physics; 1/r² forces." "raw"
    "Spacetime has signature (3, 1): four displacements give every displacement exactly one way, and in them the interval is −a₀² + a₁² + a₂² + a₃².",
  t "L4" .light "Nothing outruns light, and causes come before their effects." "No faster-than-light signal ever seen." "raw"
    "With c > 0, every influence goes forward in time and no farther than light goes in that time, and some influence does travel (it takes time and covers distance).",
  t "L5" .light "Moving clocks run slow and moving rulers shorten." "Muons in a storage ring live longer by their speed's factor." "raw: Bailey et al. 1977"
    "With c > 0, a clock moving at speed v below c runs at a rate r > 0 with r²c² = c² − v² (slower by γ), and some velocity is moving and below c.",
  t "L6" .light "Two boosts in different directions leave a rotation (Thomas precession)." "The factor ½ in atomic fine structure." "raw"
    "With c > 0 and the interval being distance² − c²·time²: every boost below light keeps the interval and some boost changes a time; two boosts make a boost followed by a rotation (a map keeping time and distance); and for some pair the rotation can't be left out.",
  -- Quantum behaviour
  t "Q1" .quantum "Order matters: measuring position then momentum is not the same as measuring them the other way round." "Sequential measurements of non-commuting quantities." "raw"
    "ħ > 0, i² = −1, and position and momentum don't commute: xp − px = iħ, which is not zero (though anything minus itself is).",
  t "Q2" .quantum "Single particles interfere with themselves, even sent one at a time." "Electron double slit built up one dot at a time." "raw: Tonomura et al. 1989"
    "Amplitudes add, and for some detector and two path states each path alone gives clicks but both together give none (a dark fringe).",
  t "Q3" .quantum "Odds are the squared size of an amplitude (the Born rule)." "Three-slit tests limit any extra interference term to about 10⁻²." "raw: Sinha et al. 2010"
    "For a unit state each outcome's probability is the squared size of its amplitude, and some outcome of some unit state is a real chance, neither certain nor impossible.",
  t "Q4" .quantum "Amplitudes need complex numbers; real ones are not enough." "In the network game of Renou et al. (2021) real amplitudes reach at most about 7.66 and complex ones 6√2 ≈ 8.485. Experiments scored 8.09 ± 0.01 (superconducting qubits) and 7.83 ± 0.03 (photons). The 7.66 bound assumes the two sources are independent (Hoffreumon and Woods 2026)." "raw: Chen et al. 2022; Wu et al. 2022"
    "Amplitudes have an i with i² = −1, and the theory's best score in the three-party network game of Renou et al. (2021) lies above the best real-amplitude score, 7.66, and at most quantum theory's 6√2 (thousandths)." (.interval "thousandths of a point" 7661 8486),
  t "Q5" .quantum "Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal." "Loophole-free Bell tests; the sharpest photon test reads 2.8276 ± 0.0005." "raw: Hensen et al. 2015; Giustina et al. 2015; Shalm et al. 2015; Poh et al. 2015"
    "Every correlation lies between −1 and 1; the CHSH sum never passes 2√2 (its square is at most 8); some settings reach at least 2.8, well past Bell's limit of 2; and Alice's odds are odds and don't depend on Bob's setting.",
  t "Q6" .quantum "A measurement gives one definite result." "Every detector click." "raw"
    "Measuring again at once gives the same result: an outcome that can occur has probability 1 in the state it leaves, and some outcome is a real chance, neither certain nor impossible, before the first measurement.",
  t "Q7" .quantum "Energy comes in quanta set by Planck's constant, and bound systems have discrete levels." "Hydrogen's ionization energy is 13.598434 eV, and its spectral lines are sharp." "raw"
    "Hydrogen's bound levels rise in steps, are all below zero (the ionized atom) and crowd up to it, and are its only bound energies; and its predicted ionization energy lies in the measured range (meV)." (.interval "meV" 13598 13599),
  t "Q8" .quantum "The electron's magnetic moment is g/2 = 1.00115965218059(13)." "Measured in a Penning trap." "raw: Fan et al. 2023"
    "Predict the electron's g/2 in the measured range." (.interval "units of 10⁻¹⁴" 100115965218033 100115965218085),
  t "Q9" .quantum "Position and momentum can't both be sharp: the product of their spreads is at least ħ/2." "Every test of the uncertainty relation." "raw"
    "ħ > 0, in every unit state the spreads of position and momentum multiply to at least ħ/2, and position alone can be made as sharp as you like.",
  -- Time, heat and information
  t "T1" .time "Time has a direction: we remember the past, not the future." "Everyday experience; every record." "raw"
    "Records point one way: from the starting condition, a history holds records only of earlier steps, and some record forms.",
  t "T2" .time "The entropy of a closed system never falls (the second law)." "No exception ever seen." "raw"
    "From the starting condition, entropy never falls along a history, and it rises somewhere.",
  t "T3" .time "Erasing a bit of information costs at least kT ln 2 of heat." "Landauer's bound reached in a colloidal bit." "raw: Bérut et al. 2012"
    "Boltzmann's constant is positive, and erasing a bit at temperature T > 0 releases at least kT·ln 2 of heat, with ln 2 between 0.6931 and 0.6932, and the bound is reached to that accuracy.",
  t "T4" .time "Closed quantum systems lose no information: their evolution can be undone." "Spin echoes and reversed evolutions." "raw"
    "The evolution can be undone exactly, and some state changes in a step.",
  -- What is conserved
  t "C1" .conservation "Energy is conserved." "In every closed process measured." "raw"
    "Evolving for no time changes nothing, the total energy stays the same under evolution and isn't the same for every state, and some evolution moves energy between the two parts.",
  t "C2" .conservation "Momentum is conserved." "In every collision measured." "raw"
    "Evolving for no time changes nothing, the total momentum stays the same under evolution and isn't the same for every state, and some evolution moves momentum between the two parts.",
  t "C3" .conservation "Angular momentum is conserved." "In every closed process measured." "raw"
    "Evolving for no time changes nothing, the total angular momentum stays the same under evolution and isn't the same for every state, and some evolution moves angular momentum between the two parts.",
  t "C4" .conservation "Electric charge is conserved." "The electron's stability (M1) is its sharpest test." "raw: Borexino 2015"
    "Evolving for no time changes nothing, the total charge stays the same under evolution and isn't the same for every state, and some evolution moves charge between the two parts.",
  -- The universe as a whole
  t "K1" .cosmos "The universe expands: farther galaxies recede faster." "Hubble's constant 67 to 73 km/s/Mpc, two methods in tension." "fitted: distance ladder, or CMB through ΛCDM"
    "The scale factor is positive and growing now, and nearby galaxies recede at H times their distance for some H > 0.",
  t "K2" .cosmos "The expansion is speeding up." "Distant supernovae fainter than a slowing universe allows." "fitted: Riess et al. 1998; Perlmutter et al. 1999, through Friedmann models"
    "The expansion is speeding up now: near now the scale factor bends upward.",
  t "K3" .cosmos "Space is filled with light from a hot, even early universe, the same in every direction to 1 part in 10⁵." "The CMB's temperature is 2.72548 ± 0.00057 K." "raw: COBE FIRAS, Fixsen 2009"
    "The afterglow is a blackbody (photons per mode n(ν) positive, never rising with frequency, with 1 + 1/n multiplying when a frequency step ν₀ is added, which is n = 1/(e^(hν/kT) − 1) read every ν₀), even in every direction to 2 parts in 10⁴, and not perfectly even. Its temperature is data, not a goal.",
  t "K4" .cosmos "The light elements formed in the first minutes: about a quarter of ordinary matter is helium." "Helium-4 about 24.5% by mass." "fitted: through Big Bang nucleosynthesis"
    "Given the baryon density as data, predict the helium-4 mass fraction in the measured range." (.interval "parts in 10⁴ by mass" 2390 2510),
  t "K5" .cosmos "Galaxies and clusters grew from small early ripples." "Galaxy surveys and the CMB's spots." "fitted: through ΛCDM"
    "In the matter era a small positive ripple keeps growing.",
  t "K6" .cosmos "Space is close to flat on the largest scales." "Ω_k = 0.0007 ± 0.0019." "fitted: CMB and galaxy clustering, through ΛCDM"
    "Predict the spatial curvature Ω_k in the measured range." (.interval "parts in 10⁴" (-40) 45),
  -- The numbers nature picked
  t "N1" .numbers "Electromagnetism's strength, the fine-structure constant α." "1/α = 137.035999 to nine figures; the caesium and rubidium measurements disagree in the tenth." "fitted: atom recoil with QED"
    "Predict 1/α in the measured range." (.interval "units of 10⁻⁹ in 1/α" 137035999000 137035999300),
  t "N2" .numbers "The proton is 1836.15267343 times as heavy as the electron." "CODATA 2018 and 2022." "fitted: Penning traps with bound-state QED"
    "Predict the proton-to-electron mass ratio in the measured range." (.interval "units of 10⁻⁸" 183615267321 183615267365),
  t "N3" .numbers "The muon is 206.7682830 times as heavy as the electron." "CODATA 2018 and 2022." "fitted: muonium spectroscopy with QED"
    "Predict the muon-to-electron mass ratio in the measured range." (.interval "units of 10⁻⁷" 2067682738 2067682922),
  t "N4" .numbers "Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push." "About 8.09 × 10⁻³⁷, from G, the proton's mass and its charge." "raw"
    "Predict the ratio of gravity's pull to the electric push between two protons in the measured range." (.interval "units of 10⁻⁴⁰" 8090 8096),
  t "N5" .numbers "The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units." "About 2.9 × 10⁻¹²² in Planck units, from the speeding-up expansion (K2)." "fitted: through ΛCDM"
    "Predict the cosmological constant in Planck units (Λ times the Planck length squared) in the measured range." (.interval "units of 10⁻¹²⁴" 200 400)
]

end RealityCheck
