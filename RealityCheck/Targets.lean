import RealityCheck.Basic

/-!
# Reality Check: the targets

One entry per target: `t id area domains form observed measured via test (goal) (own) (provisional) (weak)`. Each target
is stated about what is observed, never about a theory.

- `domains` lists the domains of physics the target belongs to (docs/DOMAINS.md has the rule). A theory is graded
  on a target only when it declares one of them. Every target has at least one, and every domain has a target:
  both are proved at the end of this file.

- `form` is S (a statement), W (a windowed statement) or D (a derived number); see docs/TARGET-AUDIT.md.
- `via` says how the measured value was got and opens one of three ways: `raw:` (read off the experiment),
  `inferred through <theory>:` (it passed through another theory's model on the way, so a theory that isn't
  that one should refit the raw data, and may answer "does not apply (refit)"), or `bound:` (a published limit).
- A window is the published value ± 2 standard deviations, rounded outward; a published bound for a one-sided
  result; the hull of both where two routes disagree. `provisional` says when a tolerance's source has not been
  re-opened.
- `own` lists the quantities that are a derived-number target's own measurement: a formula for it can't use them.
- `weak` (review of Dec 8, 2026) says how a goal can be passed by writing the observed answer into a piece that
  only it reads. A met answer to a weak target, or to a derived number, counts as Derived only when the answer says
  where its pieces are built (`Answer.built`); otherwise it shows as partly derived, "met, pieces written in".
  `examples/Cheater.lean` is a lookup table with no physics in it: CI checks that every goal it meets is weak or a
  derived number.

Ids are permanent: a merged or retired target keeps its id, is still listed, and no longer counts.
The list was audited target by target in December 2026 (docs/TARGET-AUDIT.md, docs/audit/).
-/

namespace RealityCheck

def targets : List Target := [
  t "M1" .matter [.particles] .W "Ordinary matter lasts. The proton has never been seen to decay."
    "No proton decay seen: its partial lifetime to a positron and a pion is above 2.4 × 10³⁴ years, and to anything invisible above 9 × 10²⁹ years (90% confidence)."
    "bound: Super-Kamiokande 2020; Particle Data Group"
    "Masses are not negative and decays go downhill in mass; every kind's survival chance starts at 1; a kind with no decay survives for certain and one with a decay is at some time less than certain to; some baryon-carrying kind does decay; and some baryon-carrying kind that exists alone survives a time t with chance at least 1 − t/(9 × 10²⁹ years). An exponential with a longer lifetime passes, and so does \"never decays\"."
    (weak := "The survival chances can be typed in as a table (1 for every kind with no decay); nothing asks that they come from the theory's own evolution."),
  t "M2" .matter [.particles, .quantum] .W "Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed."
    "Manganese-56 decays exponentially from about 0.3 to about 45 half-lives. Departures are known very early and very late, and quantum theory predicts them."
    "raw: Norman et al. 1988"
    "Some kind decays with a survival chance that starts at 1, never rises, and is exponential within 1 part in 20 over 40 steps of some time τ: S((n+1)τ) is S(τ)·S(nτ) within a twentieth."
    (provisional := "The tolerance 1/20 is looser than every limit Norman et al. list for manganese-56 (their Table II, read on Dec 7, 2026 in the Berkeley preprint of the letter, LBL-24562: bounds of 0.0068 to 0.035 over 0.3 to 45 half-lives). The scan loses the form of their Eq. 2, which those bounds are stated in, and the published letter (Phys. Rev. Lett. 60, 2246) was not opened, so the tolerance is not yet set by the rule.")
    (weak := "The survival curve can be typed in as an exponential; nothing asks that it come from the theory's own evolution."),
  (t "M3" .matter [.particles] .S "Particles come in a few discrete kinds, and every particle of a kind has the same mass."
    "Particle Data Group tables; every electron 0.51099895 MeV."
    "raw: Particle Data Group"
    "(Merged.)").retire
    "Merged into M7: its main clause was true by definition. \"A state's rest mass is its kind's mass\" is now part of M7, and the measured masses are N2 and N3.",
  t "M4" .matter [.particles] .W "Every particle that exists alone carries a whole number of electron charges."
    "The proton's and electron's charges cancel to within 10⁻²¹ e; the neutron's charge is (−0.2 ± 0.8) × 10⁻²¹ e; no free fractional charge above 1.17 × 10⁻²² per nucleon."
    "raw: Bressi et al. 2011; Baumann et al. 1988; Particle Data Group"
    "There is a unit charge e: every kind that exists alone carries a whole multiple of e to within e/10²¹, and some such kind is charged.",
  t "M5" .matter [.quantum, .particles] .S "Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back."
    "Neutron interferometry sees the sign flip at 360° and the return at 720° (the 4π period at 62 ± 2 gauss)."
    "raw: Werner et al. 1975; Rauch et al. 1975"
    "A full turn multiplies every half-odd-spin state by −1, two full turns bring it back, such a state exists that −1 changes, and a full turn leaves every whole-spin state alone."
    (weak := "The full turn can be written in as multiplying half-odd-spin states by −1; nothing asks that it come from the theory's own rotations."),
  t "M6" .matter [.quantum, .particles] .S "Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch."
    "In one apparatus helium-4 atoms (whole spin) bunch and helium-3 atoms (half spin) antibunch; searches for exclusion-breaking transitions see none."
    "raw: Jeltes et al. 2007; VIP-2"
    "Two identical half-odd-spin particles can't share a state (the pair state is zero) though two of one kind in different states can coexist, and two particles of one whole-spin kind have a symmetric pair state and can share a state.",
  t "M7" .matter [.quantum, .particles] .S "Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass."
    "Two identical photons at a beam splitter never leave by different ports; Bose–Einstein condensates and Fermi gases."
    "raw: Hong, Ou and Mandel 1987; Anderson et al. 1995; DeMarco and Jin 1999"
    "Swapping a pair exchanges the two particles; for two of one kind no observable tells the two orders apart; a state's rest mass is its kind's mass; two different states of one kind can coexist; and observables are not all constant.",
  t "M8" .matter [.particles] .W "Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light."
    "The antiproton's and proton's charge-to-mass ratios agree to 16 parts in 10¹²."
    "raw: BASE 2022"
    "Every kind has an antikind (whose antikind is itself) with opposite charge and baryon number and the same spin; for kinds that exist alone the masses agree to 1 part in 10⁸ (a loose round figure), and for charged baryon-carrying ones to 32 parts in 10¹² (the measured window); the photon is neutral; and some massive charged particle and its antiparticle can turn into two photons.",
  t "M9" .matter [.particles] .S "Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV."
    "The electron, muon and tau at 0.51099895, 105.6583755 and 1776.93 MeV; equal weak couplings (W → τν over W → μν = 0.992 ± 0.013); no further charged lepton below 100.8 GeV (95% confidence); the electron shows no size down to 2.8 × 10⁻¹⁹ m (that last through a form-factor model)."
    "raw: Particle Data Group; LEP"
    "Three charged kinds that are not made of others differ only in mass: same nonzero charge, spin ½, baryon number 0, colourless, the same weak strength to 13 parts in 1000, three different masses; and every such kind lighter than 56 tau masses is one of them.",
  t "M10" .matter [.particles] .S "Quarks are never seen alone: everything that exists alone is colourless, and quarks carry thirds of the electron's charge."
    "No free fractional charge (below 1.17 × 10⁻²² per nucleon); collisions make jets. \"Three colours, charges in thirds\" is read through the quark model."
    "raw: Particle Data Group searches"
    "Some kind exists alone, every kind that does carries a whole number of a unit e of charge, quark kinds exist, none exists alone, and quark charges come in thirds of e, some of them not a whole multiple.",
  t "M11" .matter [.particles, .quantum] .D "The proton has a size: its charge radius is 0.841 fm."
    "0.84075 ± 0.00064 fm. Raw data to refit: the muonic hydrogen 2S–2P frequencies."
    "inferred through QED bound-state theory: muonic hydrogen Lamb shift (CREMA 2010, 2013), CODATA 2022"
    "Derive the proton's charge radius, in units of 10⁻⁴ fm, from declared inputs, inside the measured window."
    (goal := .interval "units of 10⁻⁴ fm" 8394 8421)
    (own := ["r_p", "muonic_H_Lamb_shift"]),
  t "M12" .matter [.particles, .cosmology] .D "The universe holds far more matter than antimatter."
    "6.12 ± 0.04 (CMB through ΛCDM) and 6.040 ± 0.118 (deuterium through nucleosynthesis) baryons per 10¹⁰ photons; the window covers both. Raw data to refit: D/H = (25.08 ± 0.29) × 10⁻⁶ and the CMB peak heights."
    "inferred through ΛCDM and through Big Bang nucleosynthesis: Planck 2018; Cooke et al. 2018"
    "Derive the number of baryons per 10¹² photons from declared inputs, inside the measured window."
    (goal := .interval "baryons per 10¹² photons" 580 628)
    (own := ["eta", "eta_CMB", "eta_BBN", "Omega_b"]),
  t "M14" .matter [.particles] .D "Neutrinos change kind in flight: only about a third of the neutrinos reaching us from the Sun are still the electron kind they were made as."
    "SNO counted the Sun's boron-8 neutrinos two ways in heavy water: (1.68 ± 0.06 +0.08/−0.09) × 10⁶ per cm² per second by a reaction only electron neutrinos cause, and (4.94 ± 0.21 +0.38/−0.34) × 10⁶ by one every kind causes. The ratio is 0.340 ± 0.023 (statistical) +0.029/−0.031 (systematic)."
    "raw: SNO Collaboration, Phys. Rev. C 72, 055502 (2005), the 391-day salt phase (fluxes from event counts and the deuteron cross sections)"
    "Derive the share of the Sun's boron-8 neutrinos that arrive as electron neutrinos (SNO's charged-current flux over its neutral-current flux), in units of 10⁻³, from declared inputs, inside the measured window."
    (goal := .interval "units of 10⁻³" 262 415)
    (own := ["SNO_CC_NC", "P_ee_solar", "theta12_solar"]),
  t "F1" .forces [.light] .W "Charges pull or push as 1/r², and light is the wave of the same field: its speed is fixed by the electric and magnetic force constants."
    "The force goes as 1/r^(2+q) with q = (2.7 ± 3.1) × 10⁻¹⁶; the photon's mass is below 10⁻¹⁸ eV; the ratio of the electric and magnetic units equals light's speed (Weber and Kohlrausch 1856): Rosa and Dorsey found 2.9971 × 10¹⁰ cm/s, which they give as right to 1 part in 10,000 \"barring any uncertainty in the value of the international ohm\"."
    "raw: Williams, Faller and Hill, Phys. Rev. Lett. 26, 721 (1971); Rosa and Dorsey, Bull. Bur. Stand. 3, 433 (1907); Particle Data Group"
    "With c > 0: for charges up to some size and distances over a band of at least a factor 10, the electric force is ke·q₁q₂/r² to 3 parts in 10¹⁵; the magnetic force per length between two currents is 2·km·i₁i₂/r; light waves exist, and their speed squared times km is ke to 1 part in 10⁴ and equals c to 1 part in 10⁸."
    (provisional := "The 3 × 10⁻¹⁵ is confirmed (Williams, Faller and Hill's q ± 2σ is −3.5 to +8.9 × 10⁻¹⁶, which over a factor 10 in distance moves the force by up to 2.0 × 10⁻¹⁵, rounded outward). The 10⁻⁴ is not: it is Rosa and Dorsey's own claimed accuracy, and their value lies 2.7 parts in 10⁴ below today's c, so the tolerance waits on a corrected figure for the ratio of the units.")
    (weak := "The electric and magnetic forces and the wave speed are pieces only this goal reads, so the known laws can be typed in."),
  t "F2" .forces [.particles] .S "The charged weak force tells left from right: it acts on left-handed particles and right-handed antiparticles only."
    "Electrons from polarized cobalt-60 come out against the spin; the shape of muon decay gives ρ = 0.74979 ± 0.00026 and δ = 0.75047 ± 0.00034 against 3/4 for pure left-handed coupling."
    "raw: Wu et al. 1957; TWIST"
    "A kind's antikind has the left and right weak strengths exchanged, no kind feels the charged weak force in both handednesses, and some massive kind feels it left-handed only.",
  t "F3" .forces [.particles] .W "The strong force weakens at short range: its strength falls as the energy rises, over every range measured."
    "The hadronic-to-electronic rate of τ decays is 3.6343 ± 0.0082 and of Z decays 20.77 ± 0.03; read through QCD these give a strength of about 0.31 at 1.78 GeV and 0.1180 ± 0.0009 at 91 GeV."
    "raw: the two rate ratios (Particle Data Group); the strengths are inferred through QCD"
    "Over a range of energies of a factor 1000 the strong coupling is positive and falls as the energy rises, and it at least halves over a factor 51."
    (weak := "The strong coupling is a piece only this goal reads, so a falling curve can be typed in."),
  t "F4" .forces [.particles] .S "Forces are carried by whole-spin particles. Seen: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons."
    "The W at 80.3692 ± 0.0133 GeV and the Z at 91.1880 ± 0.0020 GeV, spin 1 from decay angles; gluons with spin 1."
    "raw: Particle Data Group"
    "The photon is a spin-1 force carrier; there are two more spin-1 carriers, a charged one and a heavier neutral one; every carrier has whole spin; and not every kind is a carrier.",
  t "F5" .forces [.particles] .S "There is a spin-0 boson that couples to other particles in proportion to their mass."
    "Spin 0; couplings as mass/v to within 5% for fermions together (κ_F = 0.94 ± 0.05) and 2.6% for the W and Z (κ_V = 1.023 ± 0.026); seen for the W, Z, top, bottom, tau and (3σ) the muon. Its mass is its own target, N6. Raw data: event rates per channel."
    "inferred through the Standard Model's rate formulas: ATLAS and CMS 2022"
    "A neutral spin-0 kind that is not made of others exists, with a mass; there is a value v > 0 such that every charged spin-½ kind that is not made of others has mass equal to its coupling times v within 16%; and a charged carrier's mass is half the weak strength times v."
    (weak := "The couplings are a piece only this goal reads, so each mass over v can be typed in."),
  t "F6" .forces [.particles] .D "The weak force tells matter from antimatter: the long-lived neutral kaon decays to two pions, which an exact mirror symmetry between matter and antimatter forbids."
    "|ε| = (2.228 ± 0.011) × 10⁻³, the size of the symmetry-breaking mixing, from the measured ratios of the long-lived to the short-lived kaon's two-pion decay amplitudes. First seen in 1964 by Christenson, Cronin, Fitch and Turlay."
    "raw: Particle Data Group 2024, review of CP violation in K_L decays (a fit to the measured decay ratios)"
    "Derive |ε| for the neutral kaons, in units of 10⁻⁶, from declared inputs, inside the measured window."
    (goal := .interval "units of 10⁻⁶" 2206 2250)
    (own := ["epsilon_K", "eta_+-", "eta_00"]),
  t "G1" .gravity [.gravity] .W "Everything falls the same way, whatever it is made of."
    "Titanium and platinum fall toward Earth alike to (−1.5 ± 2.3 ± 1.5) × 10⁻¹⁵."
    "raw: MICROSCOPE 2022"
    "Bodies of different makeup exist, something does fall, and from the same start any two bodies' accelerations agree to 7 parts in 10¹⁵."
    (weak := "Free-fall acceleration is a piece only the gravity goals read, so one value for every body can be typed in."),
  t "G2" .gravity [.gravity] .W "Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system."
    "Newtonian gravity fits torsion-balance data at separations from 52 µm to 3 mm: a force as strong as gravity of Yukawa form is excluded for ranges above 38.6 µm (95% confidence), so the very shortest separations allow departures of order one and the tight limits start further out; planetary and lunar ranging bound departures between 10⁸ and 10¹² m (through ephemeris fits). The far limit is not measured, and the target doesn't ask for it."
    "raw: Lee et al., Phys. Rev. Lett. 124, 101101 (2020); ranging bounds are inferred through ephemeris fits"
    "Over a band of distances of a factor 10¹⁵ and a range of accelerations of a factor 1000, both chosen by the theory, the pull is G·m₁m₂/r² to 1 part in 100."
    (provisional := "The 1 part in 100 across the band is deliberately loose. Lee et al. 2020 was read on Dec 7, 2026 (abstract): it bounds a Yukawa force as strong as gravity, not a percentage at each distance, so the band tolerances still wait on the bounds over the whole range (Adelberger et al. 2003), which have not been re-opened.")
    (weak := "The pull is a piece only this goal reads, so G·m₁m₂/r² can be typed in."),
  t "G3" .gravity [.gravity] .D "Light passing the Sun bends, by twice what Newton's gravity would give a particle."
    "γ = 0.99984, known to 2 × 10⁻⁴: 1.75″ for a ray at the nominal solar radius, 695,700 km, which is given as data. Raw data: VLBI group delays."
    "inferred through the PPN delay model: VLBI of radio sources (Lambert and Le Poncin-Lafitte)"
    "Derive the bending of a ray grazing the Sun at the nominal solar radius, in microarcseconds, from declared inputs (the Sun's GM, c, the nominal radius), inside the measured window."
    (goal := .interval "microarcseconds" 1750750 1751450)
    (own := ["gamma_PPN", "light_deflection"]),
  t "G4" .gravity [.gravity] .D "Mercury's orbit turns faster than Newton's pull from the other planets explains."
    "Ranging to MESSENGER gives Mercury's perihelion a total turn of 575.3100 ± 0.0015 arcseconds per century, of which the ephemeris fit puts 42.9799 ± 0.0009 in the relativistic (Schwarzschild-like) term, with the PPN β − 1 = (−2.7 ± 3.9) × 10⁻⁵ and the Sun's flattening J₂ = (2.25 ± 0.09) × 10⁻⁷ fitted alongside. Givens: Mercury's semi-major axis, eccentricity and period, and the Sun's GM. Raw data: MESSENGER and radar ranges."
    "inferred through the PPN ephemeris fit: ranging to MESSENGER (Park et al., Astron. J. 153, 121, 2017, Table 3)"
    "Derive Mercury's extra turn, in hundredths of an arcsecond per century, from declared inputs, inside the measured window."
    (goal := .interval "hundredths of an arcsecond per century" 4297 4299)
    (own := ["perihelion_Mercury", "beta_PPN"]),
  t "G5" .gravity [.gravity] .W "Clocks run slower lower down in a gravitational field."
    "Galileo satellites 5 and 6: the shift is (1 + α)·ΔU/c² with α = (0.19 ± 2.48) × 10⁻⁵."
    "raw: Delva et al. 2018"
    "With c > 0, clock rates at two places differ by the potential difference over c², to 52 parts in 10⁶ of that difference plus an allowance of second order in the potentials; some place has potential 0 and there are places with a potential as weak as you like but not 0."
    (weak := "Clock rates and potentials are pieces only this goal reads, so the known relation can be typed in."),
  t "G6" .gravity [.gravity] .W "Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of a spin-2 wave."
    "GW170817 and its gamma-ray burst arrived 1.74 ± 0.05 s apart after 130 million years: the speeds are equal within −3 × 10⁻¹⁵ and +7 × 10⁻¹⁶ (an emission delay is assumed). Pure vector and pure scalar patterns are disfavoured, a bound and not a measurement of \"exactly two\". The binary pulsar's shrinking orbit is its own target, G10."
    "raw: LIGO, Virgo, Fermi and INTEGRAL 2017"
    "Gravitational waves move at c to within −3 parts in 10¹⁵ and +7 parts in 10¹⁶; for a direction of travel there are exactly two modes; and a turn about that direction turns them by twice its angle (spin 2).",
  t "G7" .gravity [.gravity] .D "There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy casts a shadow of the predicted size."
    "Sgr A*'s shadow is 48.7 ± 7.0 µas across (68% credible), read from its bright ring, 51.8 ± 2.3 µas, through a ring-to-shadow calibration. Against 6√3·GM/(c²D) that is δ = −0.08 ± 0.09 using the VLTI mass and distance and −0.04 +0.09/−0.10 using Keck's. Givens (inputs, not this target's measurement): the mass and distance from stellar orbits, M = (4.297 ± 0.012) × 10⁶ solar masses and D = 8277 ± 9 pc, statistical errors, with systematics of about 0.04 × 10⁶ solar masses and 30 pc (GRAVITY); Keck's are (3.975 ± 0.058 ± 0.026) × 10⁶ and 7959 ± 59 ± 32 pc (Do et al. 2019, as quoted in Paper VI). Black-hole mergers obeying the area theorem are a consistency check of general relativity, not counted."
    "inferred through general-relativistic simulations (the ring-to-shadow step): Event Horizon Telescope 2022, Paper I (Astrophys. J. Lett. 930, L12) and Paper VI (L17); the givens from GRAVITY Collaboration, Astron. Astrophys. 657, L12 (2022)"
    "Derive the diameter of Sgr A*'s shadow, in microarcseconds, from declared inputs (its mass and distance from stellar orbits, with G or the Sun's GM, and c), inside the measured window."
    (goal := .interval "microarcseconds" 34 63)
    (own := ["shadow_SgrA", "ring_SgrA"]),
  t "G8" .gravity [.gravity] .D "A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin."
    "Gravity Probe B: 37.2 ± 7.2 milliarcseconds per year. Givens: the satellite's orbit, Earth's mass and spin."
    "raw: Everitt et al. 2011"
    "Derive Gravity Probe B's frame-dragging rate, in tenths of a milliarcsecond per year, from declared inputs, inside the measured window."
    (goal := .interval "tenths of a milliarcsecond per year" 228 516)
    (own := ["frame_dragging_GPB"]),
  t "G9" .gravity [.gravity, .cosmology] .D "The outer parts of galaxies turn faster than the pull of their visible matter gives under Newton's law. Whether unseen matter or a different law is the cause is open."
    "NGC 3198's gas turns at 151.9 ± 7.7 km/s at 48 kpc (at a distance of 13.8 Mpc), far past its light. The visible mass given as data uses a fitted mass-to-light ratio."
    "raw: 21 cm Doppler shifts and an inclination (Karukes et al. 2015)"
    "Derive NGC 3198's rotation speed at 48 kpc, in km/s, from declared inputs, inside the measured window. A halo or any parameter fitted to this galaxy can't be an input; a universal constant fixed from other galaxies can."
    (goal := .interval "km/s" 137 167)
    (own := ["v_NGC3198", "halo_NGC3198"]),
  t "G10" .gravity [.gravity] .D "The orbit of the Hulse–Taylor pulsar shrinks, at the rate at which gravitational waves would carry its energy away."
    "PSR B1913+16: the orbital period falls by (2.398 ± 0.004) × 10⁻¹² seconds per second once the Galaxy's pull is taken out (2.423(1) × 10⁻¹² as observed). Givens: the orbital period 0.322997448918(3) days, the eccentricity 0.6171340(4), the advance of periastron 4.226585(4)° per year and the timing parameter γ = 4.307(4) ms."
    "raw: pulsar timing, with a modelled correction for the Galaxy's pull (Weisberg and Huang 2016)"
    "Derive the rate of change of the orbital period, in units of 10⁻¹⁵ seconds per second, from declared inputs (the orbital period, the eccentricity, the advance of periastron and γ), inside the measured window."
    (goal := .interval "units of 10⁻¹⁵ s/s" (-2406) (-2390))
    (own := ["Pb_dot_B1913"]),
  t "G11" .gravity [.gravity] .D "A radio signal passing the Sun is delayed, by twice what the slowing of clocks near the Sun alone would give."
    "Cassini's radio link behind the Sun in 2002: γ − 1 = (2.1 ± 2.3) × 10⁻⁵. The one-way delay is (1 + γ)·GM/c³ times the logarithm of a ratio of distances, so the coefficient (1 + γ)·GM/c³ is 9.851 microseconds for the Sun, whose GM is given as data. Raw data: the Doppler shift of the radio carrier."
    "inferred through the PPN delay model: Cassini radio tracking (Bertotti, Iess and Tortora 2003)"
    "Derive the delay coefficient (1 + γ)·GM/c³ for the Sun, in picoseconds, from declared inputs (the Sun's GM and c), inside the measured window."
    (goal := .interval "picoseconds" 9850858 9851312)
    (own := ["gamma_PPN", "shapiro_delay", "Cassini_gamma"]),
  t "G13" .gravity [.gravity, .quantum] .D "Earth's gravity shifts the phase of a neutron's wave: two paths at different heights arrive out of step, by an amount that holds both g and Planck's constant."
    "Tilting a silicon interferometer shifts the neutron fringes. At wavelength 1.8796(10) Å and enclosed area 30.26(1) cm², both given as data, two analyses of the same runs give 223.38 ± 0.30 and 221.85 ± 0.30 rad, against 223.80 ± 0.10 from 2π·λ·m²·g·A/h². The best runs sit up to 1% below the formula and the shortfall is not explained; the window covers both analyses. First seen by Colella, Overhauser and Werner in 1975 (54.3 ± 2.0 rad against 59.8)."
    "raw: Littrell, Allman and Werner, Phys. Rev. A 56, 1767 (1997), as tabulated in Abele and Leeb, New J. Phys. 14, 055010 (2012)"
    "Derive the gravity phase of the neutron wave for that wavelength and area, in units of 0.01 rad, from declared inputs (the neutron's mass, Planck's constant, local g, the wavelength and the area), inside the measured window."
    (goal := .interval "units of 0.01 rad" 22125 22398)
    (own := ["COW_phase", "neutron_gravity_phase"]),
  t "G14" .gravity [.gravity, .quantum] .D "A neutron held above a mirror by Earth's gravity has discrete states: none get through a slit lower than the lowest state, though a classical ball would."
    "Ultracold neutrons pass a slit between a mirror and an absorber only when it is higher than the lowest state. Its height is 12.2 ± 1.8 (systematic) ± 0.7 (statistical) µm, and the second state's is 21.6 ± 2.2 ± 0.7 µm, against 13.7 and 24.0 µm from quantum mechanics with g."
    "raw: Nesvizhevsky et al., Eur. Phys. J. C 40, 479 (2005); first seen in Nesvizhevsky et al., Nature 415, 297 (2002)"
    "Derive the height of a neutron's lowest state above a mirror in Earth's gravity (its classical turning point), in units of 0.1 µm, from declared inputs (the neutron's mass, Planck's constant and g), inside the measured window."
    (goal := .interval "units of 0.1 µm" 83 161)
    (own := ["neutron_gravity_state", "neutron_bounce_height"]),
  t "L1" .light [.motion, .light] .W "Light's speed is the same whatever the motion of its source, and slower speeds do not simply add."
    "Gamma rays from pions moving at 0.99975c travel at c to (−3 ± 13) × 10⁻⁵. Light in moving water is dragged by 0.434 ± 0.02 of the water's speed (Michelson and Morley 1886, not re-opened)."
    "raw: Alväger et al. 1964"
    "There is a speed c > 0 that some velocity has; adding a slower velocity to it gives c again; adding two slower velocities stays slower; slower nonzero speeds exist; and some two slower velocities compose to one faster than either. Speeds are compared through their squares."
    (provisional := "The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet. Its source, Michelson and Morley, Am. J. Sci. 31, 377 (1886), was found on Dec 7, 2026, but the final figure could not be read in the copies reached (the numbers are lost in the scans), and a number that is not confirmed may not decide a score."),
  t "L2" .light [.motion] .S "No experiment can tell a moving laboratory from one at rest."
    "No change in the beat of two crossed resonators as the apparatus turns and the Earth moves: 9.2 ± 10.7 × 10⁻¹⁹; Michelson and Morley 1887."
    "raw: Nagel et al. 2015"
    "With c > 0 and the interval being distance² − c²·time²: every boost below light keeps the interval, some boost changes a time, and every boost is undone by another, on displacements and on histories; boosting an allowed history gives an allowed history, made of the boosted displacements; the rules rule something out; and some boost changes some allowed history.",
  t "L3" .light [.motion] .S "Space has three directions and time one, and boosts in different directions don't commute."
    "Inverse-square laws (F1, G2) for three directions; the leftover rotation of two boosts shows up as the factor ½ in atomic spin–orbit splitting, read through atomic theory."
    "raw: the inverse-square measurements of F1 and G2; the rotation is inferred through atomic theory (Thomas 1926)"
    "Four displacements give every displacement exactly one way; the first is the time direction and the other three carry the distance; the interval is −a₀² + a₁² + a₂² + a₃², and boosts below light keep it and change times; two boosts make a boost (with the speed the composition rule gives) after a rotation; and for some pair the rotation can't be left out.",
  t "L4" .light [.motion] .W "Nothing outruns light, and causes come before their effects for every observer."
    "Neutrinos from supernova 1987A kept pace with light to 2 × 10⁻⁹ over 160,000 years; so did the gravitational waves of GW170817 (G6)."
    "raw: Kamiokande-II and IMB 1987"
    "With c > 0: every influence goes forward in time and no farther than light goes in that time, to 1 part in 10⁸; light itself is an influence; and what one observer sees as an influence, every slower-than-light observer does.",
  t "L5" .light [.motion] .W "Moving clocks run slow."
    "Lithium ions at 0.338c: the relativistic Doppler relation holds to ±2.3 × 10⁻⁹. Muons in a storage ring live 64.378 ± 0.026 µs against 2.197 µs at rest. Length contraction has not been measured directly, so rulers are not in the words."
    "raw: Botermann et al. 2014; Bailey et al. 1977"
    "With c > 0: a velocity between 0.32c and 0.35c exists; a clock moving below c runs at a positive rate r; for speeds between 0.33c and 0.35c, r²c² is c² − v² to 5 parts in 10⁹ of c²; and for a displacement with no space part, the boosted time times r is the time.",
  (t "L6" .light [.motion] .S "Two boosts in different directions leave a rotation behind (Thomas precession)."
    "Atomic fine structure; the factor ½ in spin–orbit coupling."
    "raw: atomic spectra"
    "(Merged.)").retire
    "Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3.",
  t "L7" .light [.motion, .particles] .W "Mass lost against energy given off: when a silicon or sulfur nucleus gives off gamma rays after taking in a neutron, the mass it loses (weighed in a Penning trap) times c² matches the gamma rays' energy (measured by crystal diffraction)."
    "1 − Δmc²/E = (−1.4 ± 4.4) × 10⁻⁷."
    "raw: Rainville et al., Nature 438, 1096 (2005)"
    "With c > 0: some system at rest gives off energy, and whenever one gives off an energy E > 0 and stays at rest, the mass it loses times c² is E to within −1.02 and +0.74 parts in 10⁶. (The masses and the energy are declared pieces for now.)"
    (weak := "The masses and the energy given off are declared pieces, so Δm·c² = E can be written in."),
  t "Q1" .quantum [.quantum] .S "Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does."
    "Sequential Stern–Gerlach and polarizer experiments; neutron-spin error and disturbance. No single number."
    "raw: Erhart et al. 2012"
    "An outcome r of a measurement A that can occur repeats for certain straight away, but after an outcome of another measurement B in between, r is no longer certain.",
  t "Q2" .quantum [.quantum] .S "Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks."
    "Single-electron build-up of fringes."
    "raw: Tonomura et al. 1989; Bach et al. 2013"
    "For some detector outcome each path alone gives clicks but both together give none (a dark fringe), while another outcome still gets clicks.",
  t "Q3" .quantum [.quantum] .W "Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns."
    "The third-order term is κ = (0.0 ± 1.8) × 10⁻³ with single photons."
    "raw: Kauten et al. 2017"
    "The three-path term is zero to within 36 parts in 10⁴ of the sizes of the three two-path terms added up, and pairs do interfere (Q2's clause).",
  (t "Q4" .quantum [.quantum] .S "Quantum amplitudes need complex numbers; real ones are not enough."
    "Network Bell tests scored 8.09 ± 0.01 and 7.83 ± 0.03; real-amplitude quantum theory with the usual composition rule tops out at 7.66."
    "raw: Chen et al. 2022; Li et al. 2022"
    "(Merged.)").retire
    "Merged into Q5: the reading \"amplitudes need complex numbers\" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here.",
  t "Q5" .quantum [.quantum] .W "Entangled pairs beat Bell's limit of 2 and still send no signal."
    "S = 2.82759 ± 0.00051 (fair sampling assumed); loophole-free: 2.42 ± 0.20 and the 2015 photon tests. 2√2 has never been seen exceeded."
    "raw: Poh et al. 2015; Hensen et al. 2015; Giustina et al. 2015; Shalm et al. 2015"
    "The table of joint chances is a table of chances; neither side's own odds depend on the other's setting; the CHSH sum's square is never above 8; and some settings reach at least 2.8266."
    (weak := "The table of joint chances is itself a piece, so sixteen chosen chances pass with no quantum theory behind them."),
  t "Q6" .quantum [.quantum] .S "An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance."
    "Repeated non-demolition readout: 99.94% repeatability."
    "raw: Hume et al. 2007; Guerlin et al. 2007"
    "An outcome that can occur has chance 1 in the state it leaves, and some outcome is a real chance, neither certain nor impossible, before the first measurement.",
  t "Q7" .quantum [.quantum] .W "Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n²."
    "The 1S–2S line is 2 466 061 413 187 035 ± 10 Hz. That absolute frequency is an input for every established theory (the Rydberg constant is fitted to it), so the goal tests the series, which has no free parameter. With the 1S–3S line, 2 922 743 278 665.79 (72) kHz, the measured ratio sits 1.31 parts in 10⁶ above the series' 32/27 (fine structure and the Lamb shift), so the window is 2 parts in 10⁶."
    "raw: Parthey et al. 2011; Grinin et al. 2020"
    "Hydrogen's bound levels rise in steps, are all below zero and crowd up to it, and are its only bound energies; and the gaps from the ground level follow 1 − 1/n² to 2 parts in 10⁶ for the first five lines."
    (weak := "Hydrogen's levels are a piece only this goal reads, so −1/(2n²) can be typed in."),
  t "Q8" .quantum [.quantum, .particles] .D "The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13)."
    "Measured in a Penning trap."
    "raw: Fan et al. 2023"
    "Derive the electron's g/2, in units of 10⁻¹⁴, from declared inputs (the fine-structure constant from atom recoil given as data), inside the measured window."
    (goal := .interval "units of 10⁻¹⁴" 100115965218033 100115965218085)
    (own := ["g_e", "a_e", "alpha_from_g2"]),
  t "Q9" .quantum [.quantum] .S "Position and momentum can't both be sharp: the product of their spreads is at least ħ/2."
    "Molecules of 70 carbon atoms behind a slit spread as the relation requires; neutron single-slit diffraction."
    "raw: Nairz et al. 2002; Shull 1969"
    "ħ > 0; the theory gives position and momentum acting on states, both symmetric and obeying x p − p x = iħ; the spreads are worked out from them, not handed over; in every unit state they multiply to at least ħ/2, and position alone can be made as sharp as you like.",
  t "Q10" .quantum [.quantum] .W "The results of nine yes-or-no measurements in a square can't all have been fixed in advance: their row and column products beat the limit of 4 that fixed values must keep (contextuality)."
    "Two trapped calcium ions: the three row products plus the first two column products, less the third column's, come to 5.46 ± 0.04. Values fixed in advance give at most 4; quantum theory gives 6."
    "raw: Kirchmair et al. 2009"
    "Every row and column of the square has a table of chances; a measurement's own odds are the same in its row as in its column; and the three row products plus the first two column products less the third column's come to at least 5.38. Fixed values, and any mix of them, stay within 4 (proved in the Contextual kit)."
    (weak := "The square's table of chances is itself a piece, so a chosen table passes."),
  t "Q11" .quantum [.particles] .D "The muon's magnetic anomaly, (g − 2)/2, is 0.001 165 920 715 (145)."
    "World average 1 165 920 715 (145) × 10⁻¹², set by Fermilab's final result from all its runs, 1 165 920 705 (148) × 10⁻¹². This is the measured value only. The Standard Model's own value depends on which hadronic input is used (measured electron–positron cross-sections or lattice calculations), so a gap between theory and experiment is not part of this target."
    "raw: muons in a storage ring (Fermilab Muon g − 2, final result)"
    "Derive the muon's anomaly, in units of 10⁻¹², from declared inputs, inside the measured window."
    (goal := .interval "units of 10⁻¹²" 1165920425 1165921005)
    (own := ["a_mu", "g_mu"]),
  t "Q12" .quantum [.quantum] .D "Magnetic flux through a superconducting ring comes in steps, and the step is h/2e: the current is carried by pairs of electrons."
    "Flux trapped in two hollow tin cylinders came in steps of hc/2e, half the step London had predicted: \"considering all sources of error\", the first step is hc/2e ± 20%, and 11% (larger cylinder) or 17% (smaller) more could arise if their correction for the copper proves invalid. h/2e is 2067.83 × 10⁻¹⁸ Wb. The window is h/2e ± 40%, the ± 20% with the possible further 17% added, rounded outward; it keeps London's h/e out."
    "raw: Deaver and Fairbank, Phys. Rev. Lett. 7, 43 (1961); seen independently by Doll and Näbauer (1961)"
    "Derive the flux step of a superconducting ring, in units of 10⁻¹⁸ Wb, from declared inputs, inside the measured window."
    (goal := .interval "units of 10⁻¹⁸ Wb" 1240 2895)
    (own := ["flux_quantum", "K_J"]),
  (t "T1" .time [.thermal] .S "Time has a direction: we remember the past and not the future."
    "Everyday records; no experiment isolates it."
    "raw: none"
    "(Merged.)").retire
    "Merged into T2: no measurement and no neutral definition of a record (it passed with \"record := earlier\"), and its explanation is T2's.",
  t "T2" .time [.thermal] .S "From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are."
    "No fall in any large system; in small ones entropy-consuming paths occur at the rate the fluctuation theorem gives. No number taken."
    "raw: Wang et al. 2002; Collin et al. 2005"
    "Starting from every listed state of one coarse cell, the states are never more bunched into cells than at the start, and at some step they are less (coarse entropy never below its start, and rising), under the same evolution T4 asks to be undoable.",
  t "T3" .time [.thermal] .W "Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached."
    "0.71 ± 0.03 kT against ln 2 = 0.693 (the work is computed from the bead's path)."
    "raw: Jun et al. 2014; Bérut et al. 2012"
    "Boltzmann's constant is positive, and erasing a bit at temperature T > 0 releases between 0.65 and 0.77 kT of heat."
    (weak := "The heat of erasing a bit is a piece only this goal reads, so 0.7·kT can be typed in."),
  t "T4" .time [.thermal, .quantum, .motion] .S "No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits."
    "Spin echoes; interference of molecules above 25,000 Da; entangled kaons give a loss parameter γ = (0.13 ± 0.94 ± 0.42) × 10⁻²¹ GeV, consistent with zero. A theory with a built-in loss inside −1.93 to +2.19 × 10⁻²¹ GeV may answer \"does not apply (refit)\" with its own rate."
    "inferred through a decoherence model (the kaon bound): KLOE-2 2022; raw: spin echoes"
    "From an ordered start (every listed state of one coarse cell) the states spread among cells, and the step can be undone exactly, as in a spin echo.",
  t "T5" .time [.thermal, .quantum] .D "A solid's heat capacity falls below the classical value as it cools, and for diamond it is far below already at room temperature: the atoms' vibrations freeze out."
    "Diamond at 298 K: 6.115 J/(mol·K) (DeSorbo 1953) and 6.117 (Victor 1962), a quarter of the classical 3R = 24.94; other samples between 295 and 300 K give 6.08 to 6.61."
    "raw: DeSorbo, J. Chem. Phys. 21 (1953); Victor, J. Chem. Phys. 36 (1962), as listed in the NIST Chemistry WebBook"
    "Derive diamond's molar heat capacity at 298 K, in mJ/(mol·K), from declared inputs (such as its measured vibration frequencies or sound speeds), inside the measured window."
    (goal := .interval "mJ/(mol·K)" 5900 6700)
    (own := ["Cp_diamond", "Debye_T_diamond_from_Cp"])
    (provisional := "The window is the spread of the samples the NIST Chemistry WebBook lists between 295 and 300 K (6.081 to 6.61 J/(mol·K), re-read Dec 7, 2026), rounded outward. The WebBook gives no uncertainties, DeSorbo's abstract gives one only for the entropy (0.568 ± 0.005 cal per g-atom per kelvin at 298.16 K), and the full papers have not been opened."),
  t "C1" .conservation [.motion] .S "Energy is conserved."
    "In every closed process measured, event by event in Compton scattering; mass and energy balance to 4 parts in 10⁷."
    "raw: Bothe and Geiger 1925; Compton and Simon 1925; Rainville et al. 2005"
    "The evolution is a flow (no time changes nothing; evolving for t then s is evolving for s + t). The two parts are things with motions of their own (not regions of space), and each keeps its energy when alone. The total energy, with what is held between them, stays the same and isn't the same for every state, and in some process the first part's energy has changed, measured while nothing is held between them.",
  t "C2" .conservation [.motion] .S "Momentum is conserved."
    "In every collision measured, event by event in Compton scattering."
    "raw: Compton and Simon 1925"
    "As C1, for momentum: the parts are things with motions of their own and each keeps its momentum when alone; the total stays the same and isn't the same for every state; and some process moves momentum from one part to the other.",
  t "C3" .conservation [.motion] .S "Angular momentum is conserved."
    "Magnetizing a rod makes it turn; circularly polarized light turns a plate."
    "raw: Einstein and de Haas 1915; Beth 1936"
    "As C1, for angular momentum: the parts are things with motions of their own and each keeps its angular momentum when alone; the total stays the same and isn't the same for every state; and some process moves angular momentum from one part to the other.",
  t "C4" .conservation [.particles, .light] .S "Electric charge is never made or lost: whatever turns into whatever, the total charge stays."
    "No electron decay to neutral particles: lifetime above 6.6 × 10²⁸ years."
    "bound: Borexino 2015"
    "Whatever turns into whatever keeps the total charge; every decay is such a turning; something charged does turn into something else; and some charged kind that exists alone has no decay at all.",
  t "K1" .cosmos [.cosmology] .W "The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light."
    "Redshift is proportional to distance; supernova light curves are slowed as (1 + z)^b with b = 1.003 ± 0.005 ± 0.010. No value of the Hubble constant is asked: 73.04 ± 1.04 locally against 67.4 ± 0.5 from the CMB through ΛCDM is an open dispute."
    "raw: Hubble 1929; the distance ladder (Riess et al. 2022); DES 2024"
    "The scale factor is positive and growing now at a rate H > 0, the same H at which nearby galaxies recede in proportion to distance; and an event seen from when the universe was up to 2.2 times smaller is seen slowed by the factor the universe has grown since, to 2%."
    (weak := "The scale factor and the slowing of distant events are pieces only the cosmology goals read, so a growing curve and its stretch can be typed in."),
  t "K2" .cosmos [.cosmology] .S "Over the last few billion years the expansion has been speeding up."
    "Distant supernovae are fainter than a coasting universe allows; a kinematic fit gives q₀ = −0.51 ± 0.024. Raw data to refit: the Pantheon+ distance table."
    "inferred through a kinematic fit that assumes an even universe: Riess et al. 1998; Perlmutter et al. 1999; Pantheon+"
    "The scale factor grows now at a rate H > 0, and near now it bends upward."
    (weak := "The scale factor can be typed in as any curve that bends upward now."),
  t "K3" .cosmos [.cosmology, .thermal, .light] .W "Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed."
    "Planck's curve; T = 2.72548 ± 0.00057 K (an input, not a goal); ripples of a few parts in 10⁵."
    "raw: COBE FIRAS; Fixsen 2009"
    "Heat radiation is a blackbody at every temperature (photons per mode positive, never rising with frequency, 1 + 1/n multiplying when a frequency step is added, and depending on frequency over temperature only); the afterglow's temperature is positive, even in every direction to 1 part in 10³, and not perfectly even."
    (provisional := "The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.")
    (weak := "Planck's occupancy and the afterglow's temperatures are pieces only this goal reads, so they can be typed in."),
  t "K4" .cosmos [.cosmology] .D "The light elements formed in the first minutes: about a quarter of ordinary matter is helium."
    "Helium-4 is 0.245 ± 0.003 by mass. The given input is the baryon-to-photon ratio from the CMB."
    "inferred through emission-line physics and an extrapolation to zero metals (nucleosynthesis is the prediction, not the measurement): Particle Data Group"
    "Given the baryon density from the CMB as data, derive the helium-4 mass fraction, in parts in 10⁴, inside the measured window."
    (goal := .interval "parts in 10⁴ by mass" 2390 2510)
    (own := ["Y_p", "eta_BBN"]),
  t "K5" .cosmos [.cosmology] .W "Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion."
    "CMB ripples against order-one clumping today; growth rates from galaxy surveys. Raw data to refit: redshift-space galaxy correlations and lensing shear."
    "inferred through ΛCDM: Planck 2018; galaxy surveys"
    "In the matter era a small positive ripple keeps growing, in step with the scale factor to 10%."
    (provisional := "The 10% is from growth-rate figures not re-opened.")
    (weak := "The ripples' contrast is a piece only this goal reads, so contrast in step with the scale factor can be typed in."),
  t "K6" .cosmos [.cosmology] .W "Space is flat on the largest scales, to within 1%."
    "The curvature fraction is below 0.01 in size once distances are added to the CMB. Raw data to refit: the acoustic scale 100θ* = 1.0411 ± 0.0003 and BAO distances."
    "inferred through Friedmann models: Planck 2018 with BAO"
    "With H > 0 the Hubble rate, a triangle of side L up to c/H has angles adding to 180° within 0.0044·(H·L/c)² radians (1% of its area in units of (c/H)²)."
    (weak := "The angle excess is a piece only this goal reads, so 0 passes."),
  t "K7" .cosmos [.cosmology] .D "The afterglow was hotter in the past: gas in a galaxy seen at redshift 0.89 sits in radiation at about 5.1 K, not today's 2.7 K."
    "Molecules in a galaxy in front of the quasar PKS 1830−211 are excited as by radiation at 5.08 ± 0.10 K at redshift 0.89, which is given as data. Today's 2.72548 K times 1.89 is 5.15 K (the paper quotes 5.14 K)."
    "inferred through a model of how the molecules are excited: Muller et al., Astron. Astrophys. 551, A109 (2013)"
    "Derive the afterglow's temperature at redshift 0.89, in millikelvin, from declared inputs (today's temperature and the redshift), inside the measured window."
    (goal := .interval "millikelvin" 4880 5280)
    (own := ["T_CMB_z089"]),
  t "N1" .numbers [.light, .quantum] .D "The fine-structure constant at low energy: 1/α."
    "137.035999206(11) from rubidium recoil and 137.035999046(27) from caesium recoil, which disagree by 5σ: the window covers both."
    "raw: Morel et al. 2020; Parker et al. 2018 (atom recoil, with a little QED)"
    "Derive 1/α, in units of 10⁻⁹, from declared inputs, inside the measured window."
    (goal := .interval "units of 10⁻⁹" 137035998992 137035999228)
    (own := ["alpha", "alpha_inv", "alpha_Rb", "alpha_Cs", "alpha_from_g2"]),
  t "N2" .numbers [.particles] .D "The proton is 1836.152673426 times as heavy as the electron."
    "CODATA 2022: 1836.152 673 426(32)."
    "raw: Penning traps, lightly inferred through bound-state QED (CODATA 2022)"
    "Derive the proton-to-electron mass ratio, in units of 10⁻⁹, from declared inputs, inside the measured window."
    (goal := .interval "units of 10⁻⁹" 1836152673362 1836152673490)
    (own := ["m_p/m_e", "m_e", "m_p"]),
  t "N3" .numbers [.particles] .D "The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9)."
    "CODATA 2022: 206.768 2827(46)."
    "inferred through QED: muonium spectroscopy (CODATA 2022)"
    "Derive the muon-to-electron mass ratio, in units of 10⁻⁷, from declared inputs, inside the measured window."
    (goal := .interval "units of 10⁻⁷" 2067682735 2067682919)
    (own := ["m_mu/m_e", "m_mu"]),
  t "N4" .numbers [.gravity, .particles] .D "Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push."
    "About 8.09 × 10⁻³⁷, from G, the proton's mass and its charge. Laboratory measurements of G scatter by 5 parts in 10⁴; the window covers them."
    "raw: laboratory measurements of G (CODATA 2022)"
    "Derive the ratio of gravity's pull to the electric push between two protons, in units of 10⁻⁴⁰, from declared inputs, inside the measured window."
    (goal := .interval "units of 10⁻⁴⁰" 8090 8096)
    (own := ["G"]),
  t "N5" .numbers [.cosmology] .D "The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation."
    "About 2.9 × 10⁻¹²²."
    "inferred through Friedmann models: Planck 2018; supernovae"
    "Derive Λ times the Planck length squared, in units of 10⁻¹²⁴, from declared inputs, inside the measured window."
    (goal := .interval "units of 10⁻¹²⁴" 200 400)
    (own := ["Lambda", "Omega_Lambda"]),
  t "N6" .numbers [.particles] .D "The Higgs boson is 1.373 times as heavy as the Z boson."
    "m_H = 125.20 ± 0.11 GeV and m_Z = 91.1880 ± 0.0020 GeV, so the ratio is 1.37299 ± 0.00121."
    "raw: invariant masses at ATLAS and CMS, and the Z's line shape at LEP (Particle Data Group 2025)"
    "Derive the Higgs-to-Z mass ratio, in units of 10⁻⁵, from declared inputs, inside the measured window."
    (goal := .interval "units of 10⁻⁵" 137057 137541)
    (own := ["m_H", "m_H/m_Z"])
]

/-- The targets that count: every target not merged or retired. -/
def liveTargets : List Target := targets.filter (fun tg => tg.retired.isEmpty)

/-- The merged and retired targets: listed, never deleted, never counted. -/
def retiredTargets : List Target := targets.filter (fun tg => !tg.retired.isEmpty)

/-- Every target, merged ones included, carries at least one domain. -/
theorem every_target_has_a_domain : targets.all (fun tg => !tg.domains.isEmpty) = true := by decide

set_option maxRecDepth 8192 in
/-- Every domain has a target that counts, so no theory can declare a domain with nothing in it. -/
theorem every_domain_has_a_target :
    Domain.all.all (fun d => targets.any (fun tg => tg.retired.isEmpty && tg.domains.contains d)) = true := by decide

/-- How many targets that count sit in a domain. -/
def Domain.count (d : Domain) : Nat := (liveTargets.filter (fun tg => tg.domains.contains d)).length

end RealityCheck
