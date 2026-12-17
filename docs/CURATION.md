# Why each observation is here, and what was left out

**What this is.** The reasons behind the Dec 17, 2026 additions to [TARGETS.md](../TARGETS.md): one line on what
each new target lets a theory prove, side notes on where the older targets came from, and the observations that were
looked at and left out, each with its reason. The list itself lives in [RealityCheck/Targets.lean](../RealityCheck/Targets.lean);
this page changes no target, goal or score. Parent: [README.md](../README.md).

## The ask

The owner, Dec 17, 2026, on a call: "I want to add anything to reality check that is a strong observation that
physicists actually use. To check their theories", because "there's not enough data in our observations to really
give it enough information." The bar he set: "Only those things that we think would help ... systems to actually
prove something about physics." He wants the list to be "a playground where they can go and figure out the laws of
the universe", so the data had to be easy for an agent to load, and history kept to side notes.

## How a new target was chosen

1. It is a measurement physicists use to accept or reject theories, not a number kept for its own sake.
2. It tests something the list did not already test, or tests it in a new regime ([REGIMES.md](REGIMES.md)).
3. The number is the measurement itself where possible (`raw:`), a limit (`bound:`), or says which theory it was
   read through (`inferred through ...:`). A theory meeting an `inferred` target is checked against another theory's
   reading, and the target says so.
4. The window is the measured value ±2σ, rounded outward; where two routes disagree it takes the hull of both. A
   target whose source wasn't re-opened for the window is marked **provisional**.

## The new targets, and what each lets a theory prove

**Matter and chemistry.** Brennan: "if we are able to derive the periodic table from observational data only ...
we've done a good job." [PERIODIC-TABLE.md](PERIODIC-TABLE.md) says how these fit that test.

- **M13** Three light neutrino kinds: a theory has to say how many families there are. Read through the Standard
  Model's Z line shape, as the audit advised (the rawer width ratios conflict).
- **M15** The free neutron's lifetime: weak decay at low energy, and the clock for the first elements.
- **M16** Nickel-62 binds hardest: the peak of nuclear binding, which sets what stars can burn.
- **M17** Gold foil (Geiger and Marsden 1913): the atom has a tiny charged centre. Any atomic theory starts here.
- **M18** Moseley's X-ray step: elements are counted by a whole number, the nuclear charge.
- **M19** The periods: ionization energy drops by more than half after each noble gas, so the table repeats.
- **M20** Gay-Lussac's whole-number volumes: matter combines in fixed small ratios, the first sign of atoms.
- **M21** Helium's ionization energy, the largest of any atom: a sharp test of two-electron atoms.
- **M22** The hydrogen molecule's bond, 4.478 eV: chemistry's simplest bond, to be derived, not fitted.
- **M23** Water's triple point: three phases at one pressure, a fixed point of matter.
- **M24** Silicon's lattice spacing: the size of a crystal's repeat, from first principles.
- **M25** Silicon's bulk modulus: how hard matter resists squeezing. This is the materials-strength target
  Brennan asked for, in the one form that is a property of the material and not of a sample.
- **M26** Silicon's cohesive energy: what holds a solid together. Inferred through classical thermodynamics.
- **M27** One gas constant for every dilute gas: the ideal gas holds whatever the atom.

**Forces.**

- **F7** No neutron electric dipole: CP symmetry holds in the strong force to a striking degree.
- **F8** No electron electric dipole: a tight limit on new physics that breaks time reversal.
- **F9** The Casimir pull between bare plates: empty space between conductors pushes back.

**Gravity, from probes and telescopes.**

- **G12** The geodetic turn of a gyroscope (Gravity Probe B): space is curved, measured on a spinning body. The
  audit had held it as redundant with G3 and G11 for general relativity; it is added because a theory other than
  general relativity can pass those and fail this.
- **G15** The Earth and the Moon fall alike toward the Sun (lunar laser ranging): gravitational binding energy falls
  like any other mass, the strong equivalence principle.
- **G16** The same for a neutron star in a triple system: the strong equivalence principle where gravity is strong.
- **G17** S2's orbit turns each time round: the precession that failed clock-rate gravity at Mercury, now near a
  black hole.
- **G18** S2's light is redder near the black hole: the gravitational redshift in strong gravity.
- **G19** M87's shadow and ring: the size of the dark centre, in units of its mass.
- **G20** Sgr A* has no hard surface: matter falling in doesn't glow on landing (Broderick and Narayan's argument).
- **G21** No extra tidal pull in the solar system: a limit on any added long-range field.
- **G22** The ringdown's cycle count after GW250114: how many cycles the new black hole rings before it fades. The
  mass cancels, so this is the cleanest strong-gravity number on the list.
- **G23, G24** The ringdown's tone and fading time, as the LIGO, Virgo and KAGRA team reports them. Both need the
  remnant's mass, which comes from general relativity's waveforms, so a theory meeting them is checked against general
  relativity's reading; they count as derived only if the mass comes out of the theory's own inspiral.
- **G25** One curve for disc galaxies (the radial acceleration relation): the visible matter alone fixes the pull.

**Light.**

- **L8** Light's speed is the same in every direction, to 1 part in 10¹⁸.

**Quantum.**

- **Q13** The photoelectric effect (Millikan): energy comes in packets set by frequency.
- **Q14** The Compton shift: light carries momentum in packets.
- **Q15** Stern and Gerlach: a magnet splits a beam in two, so the spin is quantized.
- **Q16** One photon goes one way (Grangier, Roger and Aspect): light's packets don't split.
- **Q17** The Lamb shift: the empty field moves atomic levels.
- **Q18** Hydrogen's 1S to 2S line to 15 digits: the best-measured line in an atom.
- **Q19** The quantum Hall resistance is the same in every material: a universal step set by e and h. Covers the
  Hall entry that [REGIMES.md](REGIMES.md) had proposed.

**Heat.**

- **T6** The Stefan–Boltzmann constant measured directly: the blackbody's fourth-power law and its size. With T1's
  spectrum, the blackbody Brennan asked for.

**Cosmos.**

- **K8** The local expansion rate, from nearby galaxies: measured, not fitted through a cosmology. The two
  distance ladders disagree a little, so the window covers both.

## Already on the list, with their lineage

These were asked for and were already targets. History stays here, not in the goals.

- **Thomson's e/m (1897).** The electron as a particle with a fixed charge to mass ratio. The list tests the charge
  in whole units (M4) and the electron's mass through ratios (N2, N3).
- **The double slit.** Q2: single particles build up an interference pattern.
- **Decay laws and half-lives.** M2: exponential decay with a fixed half-life, the same whatever the chemistry around
  the atom (Rutherford 1900). M15 adds the neutron's own lifetime.
- **g − 2.** Q8: the electron's magnetic moment beyond Dirac's 2.
- **The cosmic background.** K3 and its earlier heat (K7).
- **Dark energy.** K2 (the expansion speeds up) and N5 (its size). The gap between that size and field theory's
  estimate is on [PREDICTIONS.md](PREDICTIONS.md) under N5.
- **Michelson and Morley.** L1 and L2; L8 is the modern limit.
- **Cassini.** G11, the light-time delay by the Sun.
- **Gravity Probe B.** G8, frame dragging; G12 now adds its geodetic turn.
- **Rotation curves.** G9; G25 adds the single curve.
- **Sgr A*.** G7, the shadow; G17, G18 and G20 add S2 and the missing surface.
- **Supernovae.** K1 and K2.
- **The Hulse–Taylor pulsar.** G10, the orbit shrinking as waves carry energy away.
- **Blackbody, Rydberg, CMB.** T1 (the spectrum), Q7 (hydrogen's lines), K3 (the background).

## Looked at and left out

Each fails one of the tests at the top: it doesn't test a theory, a target already covers it, or its number is
another theory's reading with nothing measured left.

- **Engineering strengths** (concrete, steel): they belong to a sample and its making, not to matter. M25 is the
  material property.
- **Water's critical point, silicon's density**: no new test beyond M23 and M24.
- **CODATA's R_K and K_J values, the Josephson effect**: fixed by definition since 2019, so not a measurement now.
  Q19 keeps the measured part, that every material gives the same step.
- **Ohm's and Faraday's laws**: they describe materials and circuits; the charge they rest on is M4.
- **Franck and Hertz, Davisson and Germer**: covered by Q7 (atomic levels) and Q2 (matter waves).
- **Gallium and germanium, the noble gases' inertness**: checks on the periodic table, kept on
  [PERIODIC-TABLE.md](PERIODIC-TABLE.md) as tests of a derivation, not targets.
- **The double pulsar**: G10 already tests orbital decay; its other numbers are read through general relativity.
- **GW150914's masses**: read through general relativity's waveforms; G6 and G22 to G24 keep what was measured.
- **Gravitational-wave echoes**: searched for and not found at a level that tests anything yet.
- **Pioneer's anomaly**: explained by the craft's own heat (Turyshev 2012). Nothing left to test.
- **Earth flybys' anomaly**: not seen again on later flybys (Juno 2013), so not a firm observation.
- **Juno, Voyager**: their gravity results are planetary interiors and boundaries, not tests of a theory of gravity.
- **The planets' masses from the JPL ephemeris (DE440)**: fitted inside general relativity's equations of motion;
  G21 keeps the limit that tests a theory.
- **Lagrange points and Trojans**: Newton's three-body motion, already tested by G2.
- **JWST's early galaxies**: their masses and ages are read through stellar models and a cosmology, and the debate is
  open.
- **The Bullet Cluster**: its mass map is read through lensing models; G9 and G25 keep the measured galaxy data.
- **DESI's baryon acoustic scale**: read through a cosmological fit; K8 keeps the direct expansion rate.
- **Pitjeva's ephemeris limits**: G21 uses the INPOP limit that states its method.
- **δf₂₂₀ for GW250114** (0.02 ± 0.02): a fractional shift from general relativity's own prediction, so it asks a
  theory about general relativity rather than about the black hole. Left out on the owner's word.
- **GW250114's pSEOBNR fit** (f = 251.7 Hz, τ = 4.09 ms): a second model's reading of the same ringdown. Noted, not
  used, since G23 and G24 take the reported damped-sinusoid fit.

## Assumptions

- The windows are ±2σ of what each source reports; sources marked provisional were not re-opened for the window.
- G22's cycle count is worked out from the reported 90% intervals of f and τ, treated as Gaussian and independent.
- Where a target is `inferred through` a theory, meeting it checks a theory against that reading, not against a raw
  measurement.

## Known vs new

All of these observations are known physics, from the sources named on each target. What is new here is only the
choice of what goes on the list, and why.
