# Why each observation is here, and what was left out

**What this is.** The reasons behind the Dec 17 and Dec 18, 2026 additions to [TARGETS.md](../TARGETS.md): one line
on what each new target lets a theory prove, side notes on where the older targets came from, and the observations that were
looked at and left out, each with its reason. The list itself lives in [RealityCheck/Targets.lean](../RealityCheck/Targets.lean);
this page changes no target, goal or score. Parent: [README.md](../README.md).

## The ask

The owner, Dec 17, 2026, on a call: "I want to add anything to reality check that is a strong observation that
physicists actually use. To check their theories", because "there's not enough data in our observations to really
give it enough information." The bar he set: "Only those things that we think would help ... systems to actually
prove something about physics." He wants the list to be "a playground where they can go and figure out the laws of
the universe", so the data had to be easy for an agent to load, and history kept to side notes.

Dec 18, 2026, after a review of this page, on a call: "I just want to make sure we have as much coverage as possible of
the natural world ... I think we should err on the side of having too much data as opposed to not enough", because "if
you take it to the extreme of not having any data, then obviously you could not infer anything." And: "As far as the
hidden assumptions, I want to avoid those. That's why we're going through all this trouble with the constructive reals.
The same problem, really." Inclusion was left to judgment. So the bar moved: a strong observation read through another
theory now goes in, with that theory named on the target, and only what isn't an observation stays out.

## How a new target was chosen

1. It is a measurement physicists use to accept or reject theories, not a number kept for its own sake.
2. It adds coverage of the natural world: something the list did not test, a new regime ([REGIMES.md](REGIMES.md)),
   or the same law read a different way. When in doubt, it goes in (Dec 18).
3. No hidden assumption: the number is the measurement itself where possible (`raw:`), a limit (`bound:`), or names
   the theory or model it was read through (`inferred through ...:`). Being read through a theory is not a reason to
   leave a strong observation out; it is a reason to say so on the target. A theory meeting an `inferred` target is
   checked against that theory's reading, and the target says so.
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
- **M25** Silicon's bulk modulus: how hard matter resists squeezing. This is stiffness, not strength; M28 is the
  strength target.
- **M26** Silicon's cohesive energy: what holds a solid together. Inferred through classical thermodynamics.
- **M27** One gas constant for every dilute gas: the ideal gas holds whatever the atom.
- **M28** (Dec 18) Graphene's breaking strength: the strength of a crystal with no flaws, the materials-strength
  target Brennan asked for. A sample's flaws and making set the strength of steel or concrete; a perfect sheet's is a
  property of the bonds. Read through a nonlinear elastic model of the pressed sheet.
- **M29** (Dec 18) Water's critical point: where liquid and vapour stop being two things. It tests the forces between
  molecules at high density, which the triple point (M23) does not. Partly read through fitted equations of state.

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
- **G26** (Dec 18) The Trojan asteroids at Jupiter's 60° points: a stable three-body arrangement that Newton's
  mechanics predicts and G2's two-body orbits don't test. Read through Newtonian many-body integration; no observed
  centre with an error bar was found, so it is provisional. As a test of the equivalence principle the Trojans are
  far weaker than G15 (a limit near 8 × 10⁻⁷, arXiv:1307.1202), so that use is not taken.
- **G27, G28** (Dec 18) MESSENGER's ranging to Mercury: the Sun falls like any body (Nordtvedt's η for the Sun, as G15
  is for the Earth), and G does not drift. Both read through the post-Newtonian many-body fit; G28 also through a
  model of the Sun's mass loss. MESSENGER supersedes Viking's ranging for both.
- **G29** (Dec 18) The double pulsar's shrinking orbit: the tightest test of gravitational-wave energy loss, with
  both pulsars seen. Read through the timing model and a model of the galaxy's pull; the masses come through general
  relativity's relations, which the target names.
- **G30, G31** (Dec 18) GW150914's chirp mass and radiated energy: the first black-hole merger's size and output.
  Read through general relativity's waveforms, as the targets say. The chirp mass at leading order comes from the
  rise in pitch alone.
- **G32** (Dec 18) The Bullet Cluster: in a collision the lensing mass follows the galaxies, not the gas that holds
  most of the visible mass. Any theory of gravity at cluster scale has to say why. Read through lensing in general
  relativity.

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
- **Q20** (Dec 18) The Josephson voltage is the same in every junction: the partner of Q19. The value 2e/h is fixed
  by definition since 2019; that every junction gives it is still measured.
- **Q21** (Dec 18) Franck and Hertz: electrons lose energy to atoms only in steps. Q7 reads levels from light; this
  reads them from collisions.
- **Q22** (Dec 18) Davisson and Germer: electrons diffract off a crystal at the wavelength h/p. Q2 shows single
  particles build fringes; this gives the wavelength's size.

**Heat.**

- **T6** The Stefan–Boltzmann constant measured directly: the blackbody's fourth-power law and its size. With T1's
  spectrum, the blackbody Brennan asked for.

**Cosmos.**

- **K8** The local expansion rate, from nearby galaxies: measured, not fitted through a cosmology. The two
  distance ladders disagree a little, so the window covers both. The CCHP ladder already uses JWST data (Freedman
  2025).
- **K9** (Dec 18) The fine-structure constant at redshifts 2.5 to 9.5, from JWST spectra: a constant of nature the
  same across most of the universe's age. Read through atomic physics only (the line pair's split goes as α²).
- **K10** (Dec 18) DESI's baryon acoustic scale at redshift 0.93: the sound spacing left in the early universe, as a
  ratio that needs no ruler length. Read through a fiducial ΛCDM used to turn angles and redshifts into distances.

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

Since Dec 18 the only reasons to leave an observation out are that it isn't one (fixed by definition, retracted or
never reproduced), that a target already holds the same number, or that it measures a thing (a sample, a planet, a
galaxy population) rather than a law. Being read through another theory is no longer a reason; see the rule above.

- **Engineering strengths** (concrete, steel): no single number; a sample's flaws and making decide it. M28 is the
  strength of flawless matter, M25 its stiffness.
- **Silicon's density**: follows from M24's spacing and the atom's mass, so no new number.
- **CODATA's R_K and K_J values**: fixed by definition since 2019. The measured parts are Q19 and Q20, that every
  material and every junction gives the same step.
- **Ohm's law**: a property of each sample. **Faraday's constant**: fixed by definition since 2019; the charge it
  rests on is M4.
- **Gallium and germanium, the noble gases' inertness**: checks on the periodic table, kept on
  [PERIODIC-TABLE.md](PERIODIC-TABLE.md); M19 holds the periods.
- **Gravitational-wave echoes**: claimed, and not reproduced by later searches.
- **Pioneer's anomaly**: explained by the craft's own heat (Turyshev 2012). Nothing left to test.
- **Earth flybys' anomaly**: speed changes reported at Galileo (1990), NEAR (1998) and Rosetta (2005) but not at
  Rosetta's later passes, Juno (2013) or BepiColombo (2020); unexplained and not reproducible. Source read: Wikipedia
  only.
- **Juno, Voyager**: their gravity results are planetary interiors and the heliosphere's edge, things rather than laws.
- **The planets' masses from the JPL ephemeris (DE440)**: fitted parameters of the solar system, not laws; G21 keeps
  the limit that tests a theory.
- **Pitjeva's ephemeris limits**: the same test as G21, which uses the INPOP limit that states its method.
- **JWST's early galaxies**: their masses and ages test models of how galaxies form, read through stellar models and
  a cosmology, rather than a law. K9 is the JWST test of a law, and K8 already uses JWST data.
- **Viking's ranging to Mars**: γ = 1.000 ± 0.002 (Reasenberg 1979) is superseded by Cassini (G11), and the Mars limit
  on Ġ/G, (0.1 ± 1.6) × 10⁻¹³ per year (Will 2014), by MESSENGER (G28).
- **Parker Solar Probe**: no published test of gravity was found.
- **New Horizons**: no test of gravity. Its dark-sky reading, 11.16 ± 1.65 nW m⁻² sr⁻¹ (Postman et al.,
  arXiv:2407.06273), of which known galaxies give 8.17 ± 1.18, is a count of galaxies, not a law.
- **δf₂₂₀ for GW250114** (0.02 ± 0.02): a fractional shift from general relativity's own prediction, so it asks a
  theory about general relativity rather than about the black hole. Left out on the owner's earlier word.
- **GW250114's pSEOBNR fit** (f = 251.7 Hz, τ = 4.09 ms): a second model's reading of the same ringdown, so the same
  numbers twice. Noted, not used, since G23 and G24 take the reported damped-sinusoid fit.

Brought in on Dec 18 from this list: water's critical point (M29), the Josephson effect (Q20), Franck and Hertz (Q21),
Davisson and Germer (Q22), the Trojans (G26), the double pulsar (G29), GW150914 (G30, G31), the Bullet Cluster
(G32) and DESI (K10).

## Assumptions

- The windows are ±2σ of what each source reports, or a stated tolerance or hull where the target says so; sources
  marked provisional were not re-opened for the window, or their uncertainty isn't defined.
- 90% credible intervals (G30, G31) are treated as Gaussian to make a ±2σ window.
- G22's cycle count is worked out from the reported 90% intervals of f and τ, treated as Gaussian and independent.
- Where a target is `inferred through` a theory, meeting it checks a theory against that reading, not against a raw
  measurement.

## Known vs new

All of these observations are known physics, from the sources named on each target. What is new here is only the
choice of what goes on the list, and why.
