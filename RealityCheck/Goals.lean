import RealityCheck.Model

/-!
# Reality Check: the goal behind each target

One Lean statement per target, about the pieces a theory hands over (`RealityCheck/Model.lean`). A theory meets a
target by proving its statement for its own model; the proof's type is checked by Lean, so a theorem about
anything else is rejected when the answer sheet compiles.

Every goal has one of three forms (docs/TARGET-AUDIT.md):

- **S, a statement** about the theory's pieces with no measured number in it, such as "c added to any slower
  speed gives c" (L1's core).
- **W, a windowed statement**: the theory's own function, at the experiment's setting, lies inside the measured
  window. The tolerance is inside the statement, so an exact theory proves it with room to spare.
- **D, a derived number**: a formula in declared inputs lands in the measured window
  (`RealityCheck/Derive.lean`). No goal mixes a derived number with anything else.

Three rules keep every goal within reach of numbers whose zero can't be decided (`RealityCheck/Numbers.lean`), and
change nothing on numbers whose zero can (`RealityCheck/Agreement.lean` proves it, goal by goal):

- **No dividing.** A tolerance of 32 parts in 10¹² is written `NearPart (10^12) x y (32 * y)`: 10¹² times the
  difference is at most 32 times the size.
- **Two numbers differ when they are `Apart`**, one below the other, not merely when they are "not equal". "Not equal"
  is still used between a theory's own things (two bodies, two states), where there is no order to use.
- **A piece that grows without limit somewhere is asked for only where it applies**, and gets the proof of it.

Lean checks that a proof proves the statement. It can't check that a theory's pieces are its real ones: readers
judge that from the theory's definitions.

Every goal for a kit the model leaves out is `False`. A merged target keeps its id and has no goal (`False`).
-/

namespace RealityCheck

/-- Target ids, one per target, for typed answers. -/
inductive TId where
  | M1 | M2 | M3 | M4 | M5 | M6 | M7 | M8 | M9 | M10 | M11 | M12 | M13 | M14 | M15 | M16 | M17 | M18 | M19 | M20 | M21 | M22 | M23 | M24 | M25 | M26 | M27 | M28 | M29
  | F1 | F2 | F3 | F4 | F5 | F6 | F7 | F8 | F9
  | G1 | G2 | G3 | G4 | G5 | G6 | G7 | G8 | G9 | G10 | G11 | G12 | G13 | G14 | G15 | G16 | G17 | G18 | G19 | G20 | G21 | G22 | G23 | G24 | G25 | G26 | G27 | G28 | G29 | G30 | G31 | G32
  | L1 | L2 | L3 | L4 | L5 | L6 | L7 | L8
  | Q1 | Q2 | Q3 | Q4 | Q5 | Q6 | Q7 | Q8 | Q9 | Q10 | Q11 | Q12 | Q13 | Q14 | Q15 | Q16 | Q17 | Q18 | Q19 | Q20 | Q21 | Q22
  | T1 | T2 | T3 | T4 | T5 | T6
  | C1 | C2 | C3 | C4
  | K1 | K2 | K3 | K4 | K5 | K6 | K7 | K8 | K9 | K10
  | N1 | N2 | N3 | N4 | N5 | N6
  deriving DecidableEq, Repr, Inhabited

def TId.name : TId → String
  | .M1 => "M1"
  | .M2 => "M2"
  | .M3 => "M3"
  | .M4 => "M4"
  | .M5 => "M5"
  | .M6 => "M6"
  | .M7 => "M7"
  | .M8 => "M8"
  | .M9 => "M9"
  | .M10 => "M10"
  | .M11 => "M11"
  | .M12 => "M12"
  | .M13 => "M13"
  | .M14 => "M14"
  | .M15 => "M15"
  | .M16 => "M16"
  | .M17 => "M17"
  | .M18 => "M18"
  | .M19 => "M19"
  | .M20 => "M20"
  | .M21 => "M21"
  | .M22 => "M22"
  | .M23 => "M23"
  | .M24 => "M24"
  | .M25 => "M25"
  | .M26 => "M26"
  | .M27 => "M27"
  | .M28 => "M28"
  | .M29 => "M29"
  | .F1 => "F1"
  | .F2 => "F2"
  | .F3 => "F3"
  | .F4 => "F4"
  | .F5 => "F5"
  | .F6 => "F6"
  | .F7 => "F7"
  | .F8 => "F8"
  | .F9 => "F9"
  | .G1 => "G1"
  | .G2 => "G2"
  | .G3 => "G3"
  | .G4 => "G4"
  | .G5 => "G5"
  | .G6 => "G6"
  | .G7 => "G7"
  | .G8 => "G8"
  | .G9 => "G9"
  | .G10 => "G10"
  | .G11 => "G11"
  | .G12 => "G12"
  | .G13 => "G13"
  | .G14 => "G14"
  | .G15 => "G15"
  | .G16 => "G16"
  | .G17 => "G17"
  | .G18 => "G18"
  | .G19 => "G19"
  | .G20 => "G20"
  | .G21 => "G21"
  | .G22 => "G22"
  | .G23 => "G23"
  | .G24 => "G24"
  | .G25 => "G25"
  | .G26 => "G26"
  | .G27 => "G27"
  | .G28 => "G28"
  | .G29 => "G29"
  | .G30 => "G30"
  | .G31 => "G31"
  | .G32 => "G32"
  | .L1 => "L1"
  | .L2 => "L2"
  | .L3 => "L3"
  | .L4 => "L4"
  | .L5 => "L5"
  | .L6 => "L6"
  | .L7 => "L7"
  | .L8 => "L8"
  | .Q1 => "Q1"
  | .Q2 => "Q2"
  | .Q3 => "Q3"
  | .Q4 => "Q4"
  | .Q5 => "Q5"
  | .Q6 => "Q6"
  | .Q7 => "Q7"
  | .Q8 => "Q8"
  | .Q9 => "Q9"
  | .Q10 => "Q10"
  | .Q11 => "Q11"
  | .Q12 => "Q12"
  | .Q13 => "Q13"
  | .Q14 => "Q14"
  | .Q15 => "Q15"
  | .Q16 => "Q16"
  | .Q17 => "Q17"
  | .Q18 => "Q18"
  | .Q19 => "Q19"
  | .Q20 => "Q20"
  | .Q21 => "Q21"
  | .Q22 => "Q22"
  | .T1 => "T1"
  | .T2 => "T2"
  | .T3 => "T3"
  | .T4 => "T4"
  | .T5 => "T5"
  | .T6 => "T6"
  | .C1 => "C1"
  | .C2 => "C2"
  | .C3 => "C3"
  | .C4 => "C4"
  | .K1 => "K1"
  | .K2 => "K2"
  | .K3 => "K3"
  | .K4 => "K4"
  | .K5 => "K5"
  | .K6 => "K6"
  | .K7 => "K7"
  | .K8 => "K8"
  | .K9 => "K9"
  | .K10 => "K10"
  | .N1 => "N1"
  | .N2 => "N2"
  | .N3 => "N3"
  | .N4 => "N4"
  | .N5 => "N5"
  | .N6 => "N6"

/-! ## Measured windows of the derived-number targets (whole numbers in the unit each target names) -/

def range : TId → Int × Int
  | .M11 => (8394, 8421)                         -- 10⁻⁴ fm, CODATA 2022 ± 2σ
  | .M12 => (580, 628)                           -- per 10¹² photons: hull of the CMB and deuterium routes
  | .M14 => (262, 415)                           -- 10⁻³: SNO's charged-current over neutral-current flux, ± 2σ
  | .F6 => (2206, 2250)                          -- 10⁻⁶: |ε| in neutral kaon decays, ± 2σ
  | .G3 => (1750750, 1751450)                    -- µas at the nominal solar radius
  | .G4 => (4297, 4299)                          -- 0.01″ per century: the MESSENGER fit's relativistic term ± 2σ
  | .G7 => (47, 57)                              -- µas: Sgr A*'s ring diameter (EHT 2022) ± 2σ
  | .G8 => (228, 516)                            -- 0.1 mas/yr
  | .G9 => (137, 167)                            -- km/s at 48 kpc in NGC 3198
  | .G10 => (-2406, -2390)                       -- 10⁻¹⁵ s/s: the binary pulsar's period change ± 2σ
  | .G11 => (9850858, 9851312)                   -- ps: (1 + γ)·GM/c³ for the Sun, Cassini's γ ± 2σ
  | .G13 => (22125, 22398)                       -- 0.01 rad: the neutron's gravity phase, hull of two analyses ± 2σ
  | .G14 => (83, 161)                            -- 0.1 µm: height of the neutron's lowest state over a mirror, ± 2σ
  | .Q8 => (100115965218033, 100115965218085)    -- g/2 in 10⁻¹⁴
  | .Q11 => (1165920425, 1165921005)             -- the muon's anomaly in 10⁻¹², world average ± 2σ
  | .Q12 => (1240, 2895)                         -- 10⁻¹⁸ Wb: the flux step in a superconducting ring, ± 40%
  | .T5 => (5900, 6700)                          -- mJ/(mol·K): diamond's heat capacity near room temperature
  | .K4 => (2390, 2510)                          -- 10⁻⁴
  | .K7 => (4880, 5280)                          -- mK: the afterglow's temperature at redshift 0.89, ± 2σ
  | .N1 => (137035998992, 137035999228)          -- 10⁻⁹: hull of the Rb and Cs recoil values
  | .N2 => (1836152673362, 1836152673490)        -- 10⁻⁹, CODATA 2022
  | .N3 => (2067682735, 2067682919)              -- 10⁻⁷, CODATA 2022
  | .N4 => (8090, 8096)                          -- 10⁻⁴⁰
  | .N5 => (200, 400)                            -- 10⁻¹²⁴
  | .N6 => (137057, 137541)                      -- the Higgs mass over the Z's, in 10⁻⁵, ± 2σ
  | .M13 => (2982, 3010)                         -- 10⁻³: light neutrino kinds from the Z line shape, ± 2σ
  | .M15 => (8770, 8922)                         -- 0.1 s: the neutron's lifetime, hull of the bottle and beam methods ± 2σ
  | .M16 => (8794541, 8794570)                   -- eV: nickel-62's binding energy per nucleon, ± 2σ
  | .M17 => (2390, 5590)                         -- the 15°-to-150° count ratio for gold (Geiger and Marsden 1913), ± 40%
  | .M18 => (98, 102)                            -- hundredths: the step in Moseley's Q per element, Ca to Zn
  | .M19 => (86, 86)                             -- the atomic number that closes the sixth period of the ionization energies
  | .M20 => (198, 202)                           -- hundredths: volumes of hydrogen per volume of oxygen in water
  | .M21 => (24587388, 24587390)                 -- µeV: helium's first ionization energy, ± 2σ
  | .M22 => (35999582812, 35999582856)           -- 10⁻⁶ cm⁻¹: H₂'s dissociation energy, ± 2σ
  | .M23 => (611647, 611667)                     -- mPa: water's triple-point pressure, 99% interval
  | .M24 => (543102033, 543102069)               -- am: silicon's lattice spacing at 22.5 °C, ± 2σ
  | .M25 => (960, 1000)                          -- 0.1 GPa: silicon's bulk modulus
  | .M26 => (434, 466)                           -- kJ/mol: silicon's sublimation enthalpy, ± 2σ
  | .M27 => (-4, 5)                              -- ppm: the gas constant in helium minus argon, ± 2σ
  | .M28 => (34, 50)                             -- N/m: graphene's intrinsic breaking strength, ± 2σ
  | .M29 => (64699, 64720)                       -- 0.01 K: water's critical temperature, the assessed tolerance ± 0.10 K
  | .F7 => (-180, 180)                           -- 10⁻²⁸ e·cm: the neutron's EDM, 90% bound
  | .F8 => (-410, 410)                           -- 10⁻³² e·cm: the electron's EDM, 90% bound
  | .F9 => (860, 1580)                           -- 10⁻³⁰ N·m²: the parallel-plate Casimir coefficient, ± 2σ
  | .G12 => (65652, 66384)                       -- 0.1 mas/yr: Gravity Probe B's geodetic drift, ± 2σ
  | .G15 => (-130, 70)                           -- 10⁻¹⁵: Earth minus Moon in falling over inertial mass, ± 2σ
  | .G16 => (-13, 23)                            -- 10⁻⁷: the triple pulsar's difference in fall, 95% interval
  | .G17 => (87, 180)                            -- 0.1 arcmin: S2's turning per orbit, ± 2σ
  | .G18 => (180, 230)                           -- km/s: S2's extra redshift at closest approach
  | .G19 => (36, 48)                             -- µas: M87*'s ring diameter, ± 2σ
  | .G20 => (0, 4)                               -- 0.1%: Sgr A*'s glow from a surface, as a share of the infall's power (bound)
  | .G21 => (-30, 90)                            -- 10⁻²⁸ s⁻²: the solar system's extra quadrupole, ± 2σ
  | .G22 => (28, 43)                             -- tenths: GW250114's ringdown cycles per e-fold
  | .G23 => (239, 255)                           -- Hz: GW250114's ringdown frequency, ± 2σ
  | .G24 => (37, 55)                             -- 0.1 ms: GW250114's ringdown damping time, ± 2σ
  | .G25 => (71, 169)                            -- 10⁻¹² m/s²: the radial acceleration relation's bend, ± 2σ
  | .G26 => (60, 74)                             -- degrees: the Trojans' leading point, hull of the families' mean angles
  | .G27 => (-211, 78)                           -- 10⁻⁶: the Sun's Nordtvedt η from MESSENGER, ± 2σ
  | .G28 => (-50, 40)                            -- 10⁻¹⁵ per year: Ġ/G from MESSENGER, the bound
  | .G29 => (-1247910, -1247594)                 -- 10⁻¹⁸: the double pulsar's intrinsic Ṗb, ± 2σ
  | .G30 => (280, 330)                           -- 0.1 solar mass: GW150914's detector-frame chirp mass, ± 2σ from the 90% interval
  | .G31 => (23, 37)                             -- 0.1 M☉c²: GW150914's radiated energy, ± 2σ from the 90% interval
  | .G32 => (0, 46)                              -- percent: the gas's share of lensing at the Bullet's main gas peak, ± 2σ
  | .L8 => (-15, 20)                             -- 10⁻¹⁹: light's speed, difference between directions, 95%
  | .Q13 => (4086, 4170)                         -- 10⁻¹⁸ V·s: the photoelectric slope, Millikan 1916, ± 1%
  | .Q14 => (17, 27)                             -- 0.001 Å: the Compton shift at 90°
  | .Q15 => (2, 2)                               -- beams: the Stern–Gerlach split for silver
  | .Q16 => (6, 30)                              -- hundredths: single-photon anticorrelation, ± 2σ
  | .Q17 => (909865, 909879)                     -- kHz: hydrogen's 2S–2P interval, ± 2σ
  | .Q18 => (2466061413186996, 2466061413187055) -- Hz: hydrogen's 1S–2S frequency, hull of two measurements ± 2σ
  | .Q19 => (-22, 13)                            -- 10⁻¹¹: graphene minus GaAs Hall resistance, ± 2σ
  | .Q20 => (-20, 20)                            -- 10⁻¹⁷: unlike Josephson junctions, the published bound
  | .Q21 => (459, 500)                           -- 0.01 eV: the Franck–Hertz step in mercury, hull of two readings
  | .Q22 => (162, 172)                           -- pm: 54 eV electrons off nickel, ± 3%
  | .T6 => (566815, 567119)                      -- 10⁻¹³ W m⁻² K⁻⁴: the Stefan–Boltzmann constant by radiometry, ± 2σ
  | .K8 => (665, 752)                            -- 0.1 km/s/Mpc: the local Hubble constant, hull of two ladders ± 2σ
  | .K9 => (-12, 16)                             -- 10⁻⁵: α in JWST galaxies against today, ± 2σ
  | .K10 => (1185, 1261)                         -- 10⁻³: DESI's D_M/D_H at z = 0.934, ± 2σ
  -- the targets with no measured window (listed, not `_`: Lean compiles a catch-all through a step that uses choice)
  | .M1 | .M2 | .M3 | .M4 | .M5 | .M6 | .M7 | .M8 | .M9 | .M10 | .F1 | .F2 | .F3 | .F4 | .F5 | .G1 | .G2 | .G5 |
    .G6 | .L1 | .L2 | .L3 | .L4 | .L5 | .L6 | .L7 | .Q1 | .Q2 | .Q3 | .Q4 | .Q5 | .Q6 | .Q7 | .Q9 | .Q10 | .T1 |
    .T2 | .T3 | .T4 | .C1 | .C2 | .C3 | .C4 | .K1 | .K2 | .K3 | .K5 | .K6 => (0, 0)

/-- The theory predicts, under `key`, a whole number inside `[lo, hi]`. -/
def Predicts (m : Model) (key : String) (r : Int × Int) : Prop :=
  match m.predict key with
  | some x => r.1 ≤ x ∧ x ≤ r.2
  | none => False

/-- The number goal of a derived-number target, keyed by its id. The runner counts it only with a derivation
(`RealityCheck/Derive.lean`). -/
def NumGoal (i : TId) (m : Model) : Prop := Predicts m i.name (range i)

/-- How to show a number goal: name the predicted number, then check it is what the model predicts and that it lies in
the window (`NumGoal.of 1751170 rfl (by decide)`). -/
theorem NumGoal.of {i : TId} {m : Model} (x : Int) (h : m.predict i.name = some x)
    (w : (range i).1 ≤ x ∧ x ≤ (range i).2) : NumGoal i m := by
  unfold NumGoal Predicts; rw [h]; exact w

namespace Goals

section
variable {sc : Scalars}

/-! ## Matter and particles -/

/-- M1 (W). Masses are not negative and decays go downhill in mass; every kind's survival chance starts at 1
(added Dec 8, 2026: a survival of 0 at time 0 used to pass); a kind with no decay survives for certain and
a kind with a decay is at some time less than certain to survive (tightened Dec 6, 2026, so survival is tied to
the decays); some baryon-carrying kind does decay; and some baryon-carrying kind that exists alone (the proton) survives a
time `t` with chance at least `1 − t/(9 × 10²⁹ years)`, the measured bound (written multiplied out). An exponential with a longer
lifetime meets the last clause, and so does "never decays". -/
def M1 (cs : Constants sc) (q : Quanta sc) : Prop :=
  0 < cs.year ∧ (∀ k, 0 ≤ q.mass k) ∧
  (∀ k ch, ch ∈ q.decays k → (ch.map q.mass).sum < q.mass k) ∧
  (∀ k, q.survival k 0 = 1) ∧
  (∀ k, q.decays k = [] → ∀ t, q.survival k t = 1) ∧
  (∀ k, q.decays k ≠ [] → ∃ t, 0 ≤ t ∧ q.survival k t < 1) ∧
  (∃ k ch, ch ∈ q.decays k ∧ q.baryon k ≠ 0) ∧
  ∃ p, q.free p ∧ q.baryon p ≠ 0 ∧
    ∀ t, 0 ≤ t → ofInt (9 * 10^29) * cs.year * (1 - q.survival p t) ≤ t

/-- M2 (W, provisional tolerance). Some kind decays with a survival chance that starts at 1, never rises, and is
exponential within 1 part in 20 over 40 steps of some time τ: S((n+1)τ) is S(τ)·S(nτ) within a twentieth. -/
def M2 (q : Quanta sc) : Prop :=
  ∃ k τ, q.decays k ≠ [] ∧ 0 < τ ∧ q.survival k 0 = 1 ∧ q.survival k τ < 1 ∧ 0 < q.survival k τ ∧
    (∀ t s, 0 ≤ t → t ≤ s → q.survival k s ≤ q.survival k t) ∧
    ∀ n : Nat, n ≤ 40 → NearPart 20 (q.survival k (ofInt (n + 1) * τ)) (q.survival k τ * q.survival k (ofInt n * τ))
      (q.survival k τ * q.survival k (ofInt n * τ))

/-- M4 (W). There is a unit charge e: every kind that exists alone carries a whole multiple of e to within
e/10²¹, and some such kind is charged. -/
def M4 (q : Quanta sc) : Prop :=
  ∃ e : sc.S, 0 < e ∧ (∀ k, q.free k → ∃ n : Int, NearPart (10^21) (q.charge k) (ofInt n * e) e) ∧
    ∃ k, q.free k ∧ Apart (q.charge k) 0

/-- M5 (S). A full turn multiplies every half-odd-spin state by −1, two full turns bring it back, such a state exists
that −1 changes, and a full turn leaves every whole-spin state alone. -/
def M5 (q : Quanta sc) : Prop :=
  (∃ s, q.spin2 (q.kindOf s) % 2 = 1 ∧ q.ssmul (-1) s ≠ s) ∧
  (∀ s, q.spin2 (q.kindOf s) % 2 = 1 → q.fullTurn s = q.ssmul (-1) s ∧ q.fullTurn (q.fullTurn s) = s) ∧
  ∀ s, q.spin2 (q.kindOf s) % 2 = 0 → q.fullTurn s = s

/-- M6 (S). Two identical half-odd-spin particles can't share a state (the pair state is zero) though two of one kind
in different states can coexist, and two particles of one whole-spin kind have a symmetric pair state and can
share a state. -/
def M6 (q : Quanta sc) : Prop :=
  (∃ s, q.spin2 (q.kindOf s) % 2 = 1 ∧ s ≠ q.szero) ∧
  (∀ s, q.spin2 (q.kindOf s) % 2 = 1 → q.both s s = q.pzero) ∧
  (∃ s t, q.spin2 (q.kindOf s) % 2 = 1 ∧ q.kindOf s = q.kindOf t ∧ q.both s t ≠ q.pzero) ∧
  (∀ s t, q.kindOf s = q.kindOf t → q.spin2 (q.kindOf s) % 2 = 0 → q.swap (q.both s t) = q.both s t) ∧
  ∃ s, q.spin2 (q.kindOf s) % 2 = 0 ∧ q.both s s ≠ q.pzero

/-- M7 (S; takes M3's clause). Swapping a pair exchanges the two particles; for two of one kind no observable
tells the two orders apart; a state's rest mass is its kind's mass; two different states of one kind can
coexist; and observables are not all constant. -/
def M7 (q : Quanta sc) : Prop :=
  (∀ s t, q.swap (q.both s t) = q.both t s) ∧
  (∀ o s t, q.kindOf s = q.kindOf t → q.expect o (q.both t s) = q.expect o (q.both s t)) ∧
  (∀ s, q.restMass s = q.mass (q.kindOf s)) ∧
  (∃ s t, s ≠ t ∧ q.kindOf s = q.kindOf t ∧ q.both s t ≠ q.pzero) ∧
  ∃ o p p', Apart (q.expect o p) (q.expect o p')

/-- M8 (W). Every kind has an antikind (whose antikind is itself) with opposite charge and baryon number and the
same spin; for kinds that exist alone the masses agree to 1 part in 10⁸ (a loose round figure), and for charged
baryon-carrying ones to 32 parts in 10¹² (the measured window); the photon is neutral; and some massive charged
particle and its antiparticle can turn into two photons. -/
def M8 (q : Quanta sc) : Prop :=
  (∀ k, q.anti (q.anti k) = k ∧ q.charge (q.anti k) = -q.charge k ∧ q.baryon (q.anti k) = -q.baryon k ∧
    q.spin2 (q.anti k) = q.spin2 k) ∧
  (∀ k, q.free k → NearPart (10^8) (q.mass (q.anti k)) (q.mass k) (q.mass k)) ∧
  (∀ k, q.free k → q.baryon k ≠ 0 → Apart (q.charge k) 0 →
    NearPart (10^12) (q.mass (q.anti k)) (q.mass k) (32 * q.mass k)) ∧
  q.charge q.photon = 0 ∧
  ∃ k, Apart (q.charge k) 0 ∧ 0 < q.mass k ∧ q.becomes [k, q.anti k] [q.photon, q.photon]

/-- M9 (S). Three charged kinds that are not made of others differ only in mass (the electron, muon and tau):
same nonzero charge, spin ½, baryon number 0, colourless, the same weak strength to 13 parts in 1000, three
different masses; and every such kind lighter than 56 tau masses (the searched range) is one of them. -/
def M9 (q : Quanta sc) : Prop :=
  ∃ e μ τ : q.Kind,
    Apart (q.charge e) 0 ∧ q.charge μ = q.charge e ∧ q.charge τ = q.charge e ∧
    q.spin2 e = 1 ∧ q.spin2 μ = 1 ∧ q.spin2 τ = 1 ∧
    q.baryon e = 0 ∧ q.baryon μ = 0 ∧ q.baryon τ = 0 ∧
    q.colourless e ∧ q.colourless μ ∧ q.colourless τ ∧
    ¬ q.composite e ∧ ¬ q.composite μ ∧ ¬ q.composite τ ∧
    NearPart 1000 (q.weakL μ) (q.weakL e) (13 * q.weakL e) ∧ NearPart 1000 (q.weakL τ) (q.weakL e) (13 * q.weakL e) ∧
    Apart (q.mass e) (q.mass μ) ∧ Apart (q.mass μ) (q.mass τ) ∧ Apart (q.mass e) (q.mass τ) ∧
    ∀ k, ¬ q.composite k → q.charge k = q.charge e → q.spin2 k = 1 → q.baryon k = 0 → q.colourless k →
      q.mass k < 56 * q.mass τ → k = e ∨ k = μ ∨ k = τ

/-- M10 (S). No free fractional charge: some charged kind exists alone, and every kind that exists alone carries a
whole number of its charge. Tightened Dec 6, 2026: it asks for what the searches measure, not for the theory's
word "colourless". Reworded Dec 17, 2026 (Brennan: "Reword them"): it no longer asks for quark kinds with charges
in thirds, which are read through the quark model, not seen. -/
def M10 (q : Quanta sc) : Prop :=
  ∃ e, q.free e ∧ Apart (q.charge e) 0 ∧ ∀ k, q.free k → ∃ n : Int, q.charge k = ofInt n * q.charge e

/-! ## Forces -/

/-- F1 (W, provisional tolerance). With c > 0: for charges up to some size and distances over a band of at least
a factor 10, the electric force is ke·q₁q₂/r² to 3 parts in 10¹⁵; the magnetic force per length between two
currents is 2·km·i₁i₂/r; light waves exist, and their speed squared times km is ke to 1 part in 10⁴ (the ratio
of the electric and magnetic units is light's speed) and equals c to 1 part in 10⁸. -/
def F1 (cs : Constants sc) (q : Quanta sc) : Prop :=
  0 < cs.c ∧
  ∃ ke km Q R₁ R₂ : sc.S, 0 < ke ∧ 0 < km ∧ 0 < Q ∧ 0 < R₁ ∧ 10 * R₁ ≤ R₂ ∧
    (∀ q₁ q₂ r hr, q₁ * q₁ ≤ Q * Q → q₂ * q₂ ≤ Q * Q → R₁ ≤ r → r ≤ R₂ →
      NearPart (10^15) (q.coulomb q₁ q₂ r hr * (r * r)) (ke * q₁ * q₂) (3 * ke * (q₁ * q₁ + q₂ * q₂))) ∧
    (∀ i₁ i₂ r hr, R₁ ≤ r → r ≤ R₂ → q.ampere i₁ i₂ r hr * r = 2 * km * i₁ * i₂) ∧
    (∃ _w : q.Wave, True) ∧
    ∀ w, NearPart (10^4) (q.waveSpeed w * q.waveSpeed w * km) ke ke ∧ NearPart (10^8) (q.waveSpeed w) cs.c cs.c

/-- F2 (S). The charged weak force tells left from right: some massive kind feels it differently in its
left-handed and right-handed parts. Reworded Dec 17, 2026 (Brennan: "Reword them"): it no longer asks for the
exchange of strengths between a kind and its antikind, or for no kind to feel both handednesses, which are the
V − A theory's form, not what the decays measured. -/
def F2 (q : Quanta sc) : Prop :=
  ∃ k, 0 < q.mass k ∧ Apart (q.weakL k) (q.weakR k)

/-- F3 (W). Over a range of energies of a factor 1000 the strong coupling is positive and falls as the energy
rises, and it at least halves over a factor 51 (measured: a factor of about 2.6 from 1.78 to 91 GeV). -/
def F3 (q : Quanta sc) : Prop :=
  ∃ (μ₀ : sc.S) (h₀ : 0 < μ₀) (h₁ : 0 < 51 * μ₀),
    (∀ μ hμ, μ₀ ≤ μ → μ ≤ 1000 * μ₀ → 0 < q.strongCoupling μ hμ) ∧
    (∀ μ ν hμ hν, μ₀ ≤ μ → μ < ν → ν ≤ 1000 * μ₀ → q.strongCoupling ν hν < q.strongCoupling μ hμ) ∧
    2 * q.strongCoupling (51 * μ₀) h₁ ≤ q.strongCoupling μ₀ h₀

/-- F4 (S). The photon has spin 1, and there are two massive spin-1 kinds, a charged one and a heavier neutral
one (the W and Z). Reworded Dec 17, 2026 (Brennan: "Reword them"): it no longer asks which kinds are force
carriers, or that every carrier has whole spin, which is how the theory files these particles, not a
measurement. -/
def F4 (q : Quanta sc) : Prop :=
  q.spin2 q.photon = 2 ∧
  ∃ w z, q.spin2 w = 2 ∧ q.spin2 z = 2 ∧ Apart (q.charge w) 0 ∧ q.charge z = 0 ∧ 0 < q.mass w ∧ q.mass w < q.mass z

/-- F5 (S). A neutral spin-0 kind that is not made of others exists, with a mass; there is a value v > 0 such
that every charged spin-½ kind that is not made of others has mass equal to its coupling times v within 16%
(the measured spread); and a charged carrier's mass is half the weak strength times v. With the couplings and
the weak strength both declared this is close to a definition; it gains teeth when the kit has decay rates. -/
def F5 (q : Quanta sc) : Prop :=
  ∃ (h : q.Kind) (v : sc.S), q.spin2 h = 0 ∧ q.charge h = 0 ∧ ¬ q.composite h ∧ 0 < q.mass h ∧ 0 < v ∧
    (∀ k, ¬ q.composite k → Apart (q.charge k) 0 → q.spin2 k = 1 →
      NearPart 100 (q.yukawa k * v) (q.mass k) (16 * q.mass k)) ∧
    ∃ w, q.carrier w ∧ Apart (q.charge w) 0 ∧ 2 * q.mass w = q.weakStrength * v

/-! ## Gravity -/

/-- G1 (W). Bodies of different makeup exist, something does fall, and from the same start any two bodies'
accelerations agree to 7 parts in 10¹⁵ (written with squares). -/
def G1 (g : Gravity sc) : Prop :=
  (∃ b₁ b₂ : g.Body, b₁ ≠ b₂) ∧ (∃ b s, Apart (g.accel b s) 0) ∧
  ∀ b₁ b₂ s, (g.accel b₁ s - g.accel b₂ s) * (g.accel b₁ s - g.accel b₂ s) * ofInt (10^30)
    ≤ 49 * (g.accel b₁ s * g.accel b₁ s)

/-- G2 (W, provisional tolerance). Over a band of distances of a factor 10¹⁵ and a range of accelerations of a
factor 1000, both chosen by the theory, the pull is G·m₁m₂/r² to 1 part in 100. -/
def G2 (g : Gravity sc) : Prop :=
  ∃ G A₁ A₂ R₁ R₂ : sc.S, 0 < G ∧ 0 < A₁ ∧ 1000 * A₁ ≤ A₂ ∧ 0 < R₁ ∧ ofInt (10^15) * R₁ ≤ R₂ ∧
    ∀ m₁ m₂ r hr, R₁ ≤ r → r ≤ R₂ → A₁ * r * r ≤ m₁ → m₁ ≤ A₂ * r * r → A₁ * r * r ≤ m₂ → m₂ ≤ A₂ * r * r →
      NearPart 100 (g.pull m₁ m₂ r hr * (r * r)) (G * m₁ * m₂) (G * m₁ * m₂)

/-- G5 (W). With c > 0: clock rates at two places differ by the potential difference over c², to the measured
52 parts in 10⁶ of that difference, plus an allowance of second order in the potentials. Some place has
potential 0 and there are places with a potential as weak as you like but not 0, so the second-order allowance
can't swallow the first-order effect. (Written multiplied by c²; `d` is any number at least the size of the
difference.) -/
def G5 (cs : Constants sc) (g : Gravity sc) : Prop :=
  0 < cs.c ∧ (∃ p, g.potential p = 0) ∧
  (∀ ε, 0 < ε → ∃ p, Apart (g.potential p) 0 ∧ -ε ≤ g.potential p ∧ g.potential p ≤ ε) ∧
  ∃ K : sc.S, ∀ p p' d, g.potential p - g.potential p' ≤ d → g.potential p' - g.potential p ≤ d →
    NearPart (10^6) ((g.clockRate p - g.clockRate p') * (cs.c * cs.c)) (g.potential p - g.potential p')
      (52 * d + K * (g.potential p * g.potential p + g.potential p' * g.potential p'))

/-- A wave's mode a·e₀ + b·e₁. -/
def _root_.RealityCheck.Gravity.comb2 (g : Gravity sc) (e₀ e₁ : g.Mode) (a b : sc.S) : g.Mode :=
  g.madd (g.msmul a e₀) (g.msmul b e₁)

/-- G6 (W). Gravitational waves move at c to within −3 parts in 10¹⁵ and +7 parts in 10¹⁶, and their stretching
is neither purely scalar nor purely vector: some turn about the direction of travel (cos θ = c, sin θ = s)
changes some mode, so not every mode is left alone by turns; and some mode is not reversed by a half turn, as
every mode of a pure vector wave is. Reworded Dec 17, 2026 (Brennan: "Reword them"): it no longer asks for
exactly two modes turning by twice the angle (spin 2), which is general relativity's prediction; the detectors
measured only that the pure scalar and pure vector patterns are disfavoured. -/
def G6 (cs : Constants sc) (g : Gravity sc) : Prop :=
  0 < cs.c ∧ -(3 * cs.c) ≤ (g.waveSpeed - cs.c) * ofInt (10^15) ∧ (g.waveSpeed - cs.c) * ofInt (10^16) ≤ 7 * cs.c ∧
  (∃ c s w, c * c + s * s = 1 ∧ g.turnMode c s w ≠ w) ∧
  ∃ w, g.turnMode (-1) 0 w ≠ g.msmul (-1) w

/-! ## Light, the speed limit and moving frames -/

/-- L1 (S core; the measured composition window is not yet in the goal, see the target). There is a speed c > 0
that some velocity has; adding a slower velocity to it gives c again; adding two slower velocities stays
slower; slower nonzero speeds exist; and speeds do add up: some two slower velocities compose to one faster
than either. Speeds are compared through their squares. -/
def L1 (cs : Constants sc) (k : Kinematics sc) : Prop :=
  0 < cs.c ∧ (∃ v, k.speedSq v = cs.c * cs.c) ∧ (∃ v, 0 < k.speedSq v ∧ k.speedSq v < cs.c * cs.c) ∧
  (∀ u v, k.speedSq u < cs.c * cs.c → k.speedSq v = cs.c * cs.c → k.speedSq (k.add u v) = cs.c * cs.c) ∧
  (∀ u v, k.speedSq u < cs.c * cs.c → k.speedSq v < cs.c * cs.c → k.speedSq (k.add u v) < cs.c * cs.c) ∧
  ∃ u v, k.speedSq u < cs.c * cs.c ∧ k.speedSq v < cs.c * cs.c ∧
    k.speedSq u < k.speedSq (k.add u v) ∧ k.speedSq v < k.speedSq (k.add u v)

/-- L2 (S). With c > 0: light's path stays light's path in a moving laboratory (a displacement covering
distance c·time, boosted below light, still covers c times its time), and every boost is undone by another, on
displacements and on histories. Boosting an allowed history gives an allowed history, made of the boosted
displacements; the rules do rule something out; and some boost changes some allowed history. Reworded Dec 17,
2026 (Brennan: "Reword them"): it no longer fixes the interval as distance² − c²·time² or asks that boosts keep
it and change times, which is special relativity's form; Michelson and Morley's kind of experiment measures that
light's speed doesn't change with the laboratory's motion. -/
def L2 (cs : Constants sc) (k : Kinematics sc) : Prop :=
  0 < cs.c ∧
  (∀ v d, k.speedSq v < cs.c * cs.c → k.distSq d = cs.c * cs.c * (k.time d * k.time d) →
    k.distSq (k.boost v d) = cs.c * cs.c * (k.time (k.boost v d) * k.time (k.boost v d))) ∧
  (∀ v, k.speedSq v < cs.c * cs.c → ∃ w, k.speedSq w < cs.c * cs.c ∧
    (∀ d, k.boost w (k.boost v d) = d) ∧ ∀ h, k.boostHistory w (k.boostHistory v h) = h) ∧
  (∀ v h, k.speedSq v < cs.c * cs.c → k.allowed h → k.allowed (k.boostHistory v h)) ∧
  (∀ v h, k.speedSq v < cs.c * cs.c → k.steps (k.boostHistory v h) = (k.steps h).map (k.boost v)) ∧
  (∃ h, ¬ k.allowed h) ∧
  ∃ v h, k.speedSq v < cs.c * cs.c ∧ k.allowed h ∧ k.boostHistory v h ≠ h

/-- For a theory whose interval is distance² − c²·time² and kept by boosts below light: light's path stays
light's path, L2's light clause. A helper for answer sheets, not part of any goal. -/
theorem L2_light_of_interval {cs : Constants sc} {k : Kinematics sc}
    (hform : ∀ d, k.interval d = k.distSq d - cs.c * cs.c * (k.time d * k.time d))
    (hkeep : ∀ v d, k.speedSq v < cs.c * cs.c → k.interval (k.boost v d) = k.interval d) :
    ∀ v d, k.speedSq v < cs.c * cs.c → k.distSq d = cs.c * cs.c * (k.time d * k.time d) →
      k.distSq (k.boost v d) = cs.c * cs.c * (k.time (k.boost v d) * k.time (k.boost v d)) := by
  intro v d hv hd
  have h := hkeep v d hv
  rw [hform, hform, hd, show cs.c * cs.c * (k.time d * k.time d) - cs.c * cs.c * (k.time d * k.time d) = 0 by
    rw [Lean.Grind.Ring.sub_eq_add_neg]; exact Constructive.OrderedFieldFacts.add_neg_cancel _] at h
  rw [Lean.Grind.Ring.sub_eq_add_neg] at h
  exact Constructive.OrderedFieldFacts.eq_of_sub_eq_zero h

/-- A combination a₀e₀ + a₁e₁ + a₂e₂ + a₃e₃ of four displacements. -/
def _root_.RealityCheck.Kinematics.comb (k : Kinematics sc) (e : Fin 4 → k.Disp) (a : Fin 4 → sc.S) : k.Disp :=
  k.dadd (k.dadd (k.smul (a 0) (e 0)) (k.smul (a 1) (e 1))) (k.dadd (k.smul (a 2) (e 2)) (k.smul (a 3) (e 3)))

/-- L3 (S; takes L6's clause). Four displacements give every displacement exactly one way; the first is the
time direction (c·time is its coefficient) and the other three carry the distance. Two boosts make a boost (with
the speed the composition rule gives) after a rotation, a map keeping time and distance; and for some pair the
rotation can't be left out. Reworded Dec 17, 2026 (Brennan: "Reword them"): it no longer asks for the interval
−a₀² + a₁² + a₂² + a₃², or that boosts keep it and change times, which is special relativity's form. -/
def L3 (cs : Constants sc) (k : Kinematics sc) : Prop :=
  (∃ e : Fin 4 → k.Disp, (∀ d, ∃ a, k.comb e a = d) ∧ (∀ a b, k.comb e a = k.comb e b → a = b) ∧
    (∀ a, cs.c * cs.c * (k.time (k.comb e a) * k.time (k.comb e a)) = a 0 * a 0) ∧
    ∀ a, k.distSq (k.comb e a) = a 1 * a 1 + a 2 * a 2 + a 3 * a 3) ∧
  (∀ u v, k.speedSq u < cs.c * cs.c → k.speedSq v < cs.c * cs.c →
    ∃ w, k.speedSq w = k.speedSq (k.add u v) ∧ ∃ R : k.Disp → k.Disp,
      (∀ d, k.time (R d) = k.time d ∧ k.distSq (R d) = k.distSq d) ∧
      ∀ d, k.boost u (k.boost v d) = k.boost w (R d)) ∧
  ∃ u v, k.speedSq u < cs.c * cs.c ∧ k.speedSq v < cs.c * cs.c ∧ ∀ w, ∃ d, k.boost u (k.boost v d) ≠ k.boost w d

/-- L4 (W). With c > 0: every influence goes forward in time and no farther than light goes in that time, to
1 part in 10⁸ (the measured bound is tighter); light itself is an influence; and what one observer sees as an
influence, every slower-than-light observer does. -/
def L4 (cs : Constants sc) (k : Kinematics sc) : Prop :=
  0 < cs.c ∧
  (∀ d, k.influences d → 0 ≤ k.time d ∧
    k.distSq d * ofInt (10^8) ≤ (ofInt (10^8) + 1) * (cs.c * cs.c) * (k.time d * k.time d)) ∧
  (∃ d, k.influences d ∧ 0 < k.time d ∧ k.distSq d = cs.c * cs.c * (k.time d * k.time d)) ∧
  ∀ v d, k.speedSq v < cs.c * cs.c → k.influences d → k.influences (k.boost v d)

/-- L5 (W). With c > 0: a velocity between 0.32c and 0.35c exists; a clock moving below c runs at a positive
rate r; for speeds between 0.33c and 0.35c, r²c² is c² − v² to 5 parts in 10⁹ of c² (the lithium-ion
measurement at 0.338c); and the rate is the one boosts give: for a displacement with no space part, the
boosted time times r is the time. -/
def L5 (cs : Constants sc) (k : Kinematics sc) : Prop :=
  0 < cs.c ∧
  (∃ v, 1024 * (cs.c * cs.c) ≤ 10000 * k.speedSq v ∧ 10000 * k.speedSq v ≤ 1225 * (cs.c * cs.c)) ∧
  (∀ v, k.speedSq v < cs.c * cs.c → 0 < k.clockRate v) ∧
  (∀ v, 1089 * (cs.c * cs.c) ≤ 10000 * k.speedSq v → 10000 * k.speedSq v ≤ 1225 * (cs.c * cs.c) →
    NearPart (10^9) (k.clockRate v * k.clockRate v * (cs.c * cs.c)) (cs.c * cs.c - k.speedSq v)
      (5 * (cs.c * cs.c))) ∧
  ∀ v d, k.speedSq v < cs.c * cs.c → k.distSq d = 0 → k.time (k.boost v d) * k.clockRate v = k.time d

/-- L7 (W). With c > 0: some system gives off energy, and whenever a system at rest gives off an energy E > 0
and stays at rest, the mass it loses times c² equals E to within the measured window: 1 − Δm·c²/E lies between
−1.02 and +0.74 parts in 10⁶ (Rainville et al. 2005, (−1.4 ± 4.4) × 10⁻⁷, two standard deviations). An exact
relation proves it with room to spare. The masses and the energy are declared pieces. -/
def L7 (cs : Constants sc) (e : Emission sc) : Prop :=
  0 < cs.c ∧ (∃ p, 0 < e.energyOut p) ∧
  ∀ p, 0 < e.energyOut p →
    -(102 * e.energyOut p) ≤ (e.energyOut p - (e.massBefore p - e.massAfter p) * (cs.c * cs.c)) * ofInt (10^8) ∧
    (e.energyOut p - (e.massBefore p - e.massAfter p) * (cs.c * cs.c)) * ofInt (10^8) ≤ 74 * e.energyOut p

/-! ## Quantum behaviour -/

/-- Q1 (S). Some measurements disturb each other: an outcome r of A that can occur repeats for certain straight
away, but after an outcome of B in between, r is no longer certain. -/
def Q1 (q : Quanta sc) : Prop :=
  ∃ o o' r r' s h h', 0 < q.prob o r s ∧ q.prob o r (q.after o r s h) = 1 ∧
    0 < q.prob o' r' (q.after o r s h) ∧ q.prob o r (q.after o' r' (q.after o r s h) h') < 1

/-- Q2 (S). Two paths interfere: for some detector outcome each path alone gives clicks but both together give
none (a dark fringe), while another outcome still gets clicks. -/
def Q2 (q : Quanta sc) : Prop :=
  ∃ o r r' s t, 0 < q.prob o r s ∧ 0 < q.prob o r t ∧
    q.prob o r (q.sadd s t) = 0 ∧ 0 < q.prob o r' (q.sadd s t)

/-- The two-path interference term: what both paths together give beyond each alone. -/
def _root_.RealityCheck.Quanta.pairTerm (q : Quanta sc) (o : q.Obs) (r : q.Outcome) (a b : q.State) : sc.S :=
  q.prob o r (q.sadd a b) - q.prob o r a - q.prob o r b

/-- The three-path term: what three paths together give beyond what single paths and pairs account for. -/
def _root_.RealityCheck.Quanta.third (q : Quanta sc) (o : q.Obs) (r : q.Outcome) (a b c : q.State) : sc.S :=
  q.prob o r (q.sadd (q.sadd a b) c) - q.prob o r (q.sadd a b) - q.prob o r (q.sadd a c)
    - q.prob o r (q.sadd b c) + q.prob o r a + q.prob o r b + q.prob o r c

/-- Q3 (W). Paths interfere in pairs and no further: the three-path term is zero to within 36 parts in 10⁴ of
the sizes of the three two-path terms added up (x, y, z are those sizes), and pairs do interfere (Q2). -/
def Q3 (q : Quanta sc) : Prop :=
  (∀ o r a b c x y z, 0 ≤ x → x * x = q.pairTerm o r a b * q.pairTerm o r a b →
    0 ≤ y → y * y = q.pairTerm o r a c * q.pairTerm o r a c →
    0 ≤ z → z * z = q.pairTerm o r b c * q.pairTerm o r b c →
    NearPart 10000 (q.third o r a b c) 0 (36 * (x + y + z))) ∧
  Q2 q

/-- The correlation of the two results for settings a, b: the chance they agree minus the chance they differ. -/
def _root_.RealityCheck.Quanta.corr (q : Quanta sc) (a : q.SetA) (b : q.SetB) : sc.S :=
  q.joint a b true true + q.joint a b false false - q.joint a b true false - q.joint a b false true

/-- Alice's chance of +1, and Bob's. -/
def _root_.RealityCheck.Quanta.aliceProb (q : Quanta sc) (a : q.SetA) (b : q.SetB) : sc.S :=
  q.joint a b true true + q.joint a b true false
def _root_.RealityCheck.Quanta.bobProb (q : Quanta sc) (a : q.SetA) (b : q.SetB) : sc.S :=
  q.joint a b true true + q.joint a b false true

/-- The CHSH sum for settings a, c (Alice) and b, d (Bob). -/
def _root_.RealityCheck.Quanta.chsh (q : Quanta sc) (a c : q.SetA) (b d : q.SetB) : sc.S :=
  q.corr a b + q.corr a d + q.corr c b - q.corr c d

/-- Q5 (W). The table of joint chances is a table of chances (none negative, each setting pair's four add to 1);
neither side's own odds depend on the other's setting (no signal either way); and some settings reach at least
2.8266, the measured 2.82759 ± 0.00051 less two standard deviations, well past Bell's limit of 2. Reworded
Dec 17, 2026 (Brennan: "Reword them"): it no longer asks that the CHSH sum never pass 2√2 for any settings,
which is quantum theory's cap (Tsirelson's bound); experiments measure the sum at the settings they choose. -/
def Q5 (q : Quanta sc) : Prop :=
  (∀ a b x y, 0 ≤ q.joint a b x y) ∧
  (∀ a b, q.joint a b true true + q.joint a b true false + q.joint a b false true + q.joint a b false false = 1) ∧
  (∀ a b b', q.aliceProb a b = q.aliceProb a b') ∧ (∀ a a' b, q.bobProb a b = q.bobProb a' b) ∧
  ∃ a c b d, 28266 ≤ 10000 * q.chsh a c b d

/-- The average of the product of the three results in one row (`true`) or column (`false`) of the square. -/
def _root_.RealityCheck.Quanta.squareProd (q : Quanta sc) (row : Bool) (j : Fin 3) : sc.S :=
  q.square row j true true true - q.square row j true true false - q.square row j true false true
    + q.square row j true false false - q.square row j false true true + q.square row j false true false
    + q.square row j false false true - q.square row j false false false

/-- The chance that the `i`-th measurement of a row or column gives +1, whatever the other two give. -/
def _root_.RealityCheck.Quanta.squareOdds (q : Quanta sc) (row : Bool) (j : Fin 3) (i : Fin 3) : sc.S :=
  match i with
  | 0 => q.square row j true true true + q.square row j true true false + q.square row j true false true
      + q.square row j true false false
  | 1 => q.square row j true true true + q.square row j true true false + q.square row j false true true
      + q.square row j false true false
  | 2 => q.square row j true true true + q.square row j true false true + q.square row j false true true
      + q.square row j false false true

/-- The sum the contextuality test measures: the three row products and the first two column products, less
the third column's. -/
def _root_.RealityCheck.Quanta.squareSum (q : Quanta sc) : sc.S :=
  q.squareProd true 0 + q.squareProd true 1 + q.squareProd true 2
    + q.squareProd false 0 + q.squareProd false 1 - q.squareProd false 2

/-- Q10 (W). For a 3 × 3 square of yes-or-no measurements whose rows and columns can each be measured together:
every row and column has a table of chances (none negative, its eight add to 1); a measurement's own odds are
the same in its row as in its column (it is one measurement, whichever two others go with it); and the three
row products plus the first two column products less the third column's come to at least 5.38, the measured
5.46 ± 0.04 less two standard deviations. Results fixed in advance, and any mix of them, stay within 4
(`RealityCheck/Contextual.lean`). -/
def Q10 (q : Quanta sc) : Prop :=
  (∀ row j x y z, 0 ≤ q.square row j x y z) ∧
  (∀ row j, q.square row j true true true + q.square row j true true false + q.square row j true false true
    + q.square row j true false false + q.square row j false true true + q.square row j false true false
    + q.square row j false false true + q.square row j false false false = 1) ∧
  (∀ j k, q.squareOdds true j k = q.squareOdds false k j) ∧
  538 ≤ 100 * q.squareSum

/-- Q6 (S). An ideal measurement, repeated at once, gives the same result: an outcome that can occur has
chance 1 in the state it leaves, and some outcome is a real chance, neither certain nor impossible, before the
first measurement. -/
def Q6 (q : Quanta sc) : Prop :=
  (∃ o r s, 0 < q.prob o r s ∧ q.prob o r s < 1) ∧
  ∀ o r s h, q.prob o r (q.after o r s h) = 1

/-- Q7 (W). Hydrogen's bound levels rise in steps, are all below zero (the ionized atom) and crowd up to it, and
are its only bound energies; and the gaps from the ground level follow 1 − 1/n² to 2 parts in 10⁶ for the first
five lines: (Eₙ − E₁)·3n² is (E₂ − E₁)·4(n² − 1). (Level `i` here is n = i + 1.) -/
def Q7 (q : Quanta sc) : Prop :=
  (∀ n, q.hydrogenLevel n < q.hydrogenLevel (n + 1) ∧ q.hydrogenLevel n < 0) ∧
  (∀ ε, 0 < ε → ∃ n, -ε < q.hydrogenLevel n) ∧
  (∀ x, q.boundEnergy x ↔ ∃ n, x = q.hydrogenLevel n) ∧
  ∀ n : Nat, 1 ≤ n → n ≤ 5 →
    NearPart 500000 ((q.hydrogenLevel n - q.hydrogenLevel 0) * ofInt (3 * ((n + 1) * (n + 1))))
      ((q.hydrogenLevel 1 - q.hydrogenLevel 0) * ofInt (4 * ((n + 1) * (n + 1) - 1)))
      ((q.hydrogenLevel 1 - q.hydrogenLevel 0) * ofInt (4 * ((n + 1) * (n + 1) - 1)))

/-- The spread of an observable `op` in a state `s`, to the fourth power, worked out from the state: with
`w = op s − ⟨s|op s⟩ s`, the part of `op s` off the mean, it is `|⟨w|w⟩|²`. (The fourth power keeps square roots
out, since a theory's numbers needn't have them.) -/
def spread4 (q : Quanta sc) (op : q.State → q.State) (s : q.State) : sc.S :=
  let w := q.sadd (op s) (q.ssmul (-(q.inner s (op s))) s)
  q.normSq (q.inner w w)

/-- Q9 (S). The uncertainty principle, with the spreads worked out from the theory's own position and momentum.
ħ > 0; position and momentum are each symmetric (`⟨s|x t⟩ = ⟨x s|t⟩`, likewise for momentum, so both are
observables); position alone can be made as
sharp as you like (so the bound is a trade, not two fixed spreads); and in every unit state the spreads of
position and momentum multiply to at least ħ/2, written with fourth powers: `ħ⁴ ≤ 16 σₓ⁴ σₚ⁴`. Tightened Dec 7,
2026 (Brennan: "Tighten it"): until then the spreads were handed over by the theory, so they could be written to
fit. Reworded Dec 17, 2026 (Brennan: "Reword them"): it no longer asks for the canonical rule `x p − p x = i h`,
which is how quantum theory gets the bound, not something measured; the spreads are still worked out from the
theory's own position and momentum. -/
def Q9 (cs : Constants sc) (q : Quanta sc) : Prop :=
  0 < cs.hbar ∧
  (∀ s t, q.inner s (q.xOp t) = q.inner (q.xOp s) t) ∧
  (∀ s t, q.inner s (q.pOp t) = q.inner (q.pOp s) t) ∧
  (∀ ε, 0 < ε → ∃ s, q.inner s s = 1 ∧ spread4 q q.xOp s < ε) ∧
  ∀ s, q.inner s s = 1 →
    cs.hbar * cs.hbar * (cs.hbar * cs.hbar) ≤ 16 * (spread4 q q.xOp s * spread4 q q.pOp s)

/-! ## Time, heat and information -/

/-- The state after `n` steps. -/
def _root_.RealityCheck.Thermo.iter (t : Thermo sc) : Nat → t.Micro → t.Micro
  | 0, x => x
  | n + 1, x => t.step (t.iter n x)

/-- The listed states that sit in the starting cell. -/
def _root_.RealityCheck.Thermo.start (t : Thermo sc) : List t.Micro :=
  t.micros.filter fun x => t.cell x == t.startCell

/-- How bunched the starting cell's states are after `n` steps: the number of ordered pairs of them that sit
in one cell. Divided by the square of their number it is the sum over cells of the squared share, which is 1
when all sit in one cell (as at the start) and falls as they spread: coarse entropy rises as it falls. -/
def _root_.RealityCheck.Thermo.together (t : Thermo sc) (n : Nat) : Nat :=
  let now := t.start.map (t.iter n)
  (now.map fun x => (now.filter fun y => t.cell y == t.cell x).length).sum

/-- T2 (S). From an ordered start (every state of one coarse cell), coarse entropy is never below its starting
value, and it rises: the states are never more bunched than at the start, and at some step they are less. The
evolution is the same `step` T4 asks to be undoable. -/
def T2 (t : Thermo sc) : Prop :=
  t.start ≠ [] ∧ (∀ n, t.together n ≤ t.together 0) ∧ ∃ n, t.together n < t.together 0

/-- T3 (W). Boltzmann's constant is positive, and erasing a bit at temperature T > 0 releases between 0.65 and
0.77 kT of heat: the measured 0.71 ± 0.03 (ln 2 is 0.693). -/
def T3 (cs : Constants sc) (t : Thermo sc) : Prop :=
  0 < cs.kB ∧ ∀ T, 0 < T → 65 * (cs.kB * T) ≤ 100 * t.eraseHeat T ∧ 100 * t.eraseHeat T ≤ 77 * (cs.kB * T)

/-- T4 (S). An evolution that scrambles is undone exactly, as in a spin echo: from an ordered start (every listed
state of one coarse cell) the states spread among cells, and yet the step can be undone exactly, so running it
back brings the start back. Tightened Dec 6, 2026 (Brennan: "Tighten them"): before, any step that moved one
state passed. -/
def T4 (t : Thermo sc) : Prop :=
  t.start ≠ [] ∧ (∃ n, t.together n < t.together 0) ∧
  ∃ back : t.Micro → t.Micro, ∀ x, back (t.step x) = x ∧ t.step (back x) = x

/-! ## What is conserved -/

/-- Evolution is a flow: no time changes nothing, and evolving for `t` then `s` is evolving for `s + t`. -/
def _root_.RealityCheck.Conserved.flow (k : Conserved sc) : Prop :=
  (∀ x, k.evolve 0 x = x) ∧ ∀ s t x, 0 ≤ s → 0 ≤ t → k.evolve (s + t) x = k.evolve s (k.evolve t x)

/-- The parts are things with motions of their own: a part's motion alone is a flow, and for some state and some
time the two parts move as if each were alone (they have not met yet, or have parted), and the first one moves. -/
def _root_.RealityCheck.Conserved.parts (k : Conserved sc) : Prop :=
  ((∀ p, k.alone 0 p = p) ∧ ∀ s t p, 0 ≤ s → 0 ≤ t → k.alone (s + t) p = k.alone s (k.alone t p)) ∧
  ∃ t x, 0 ≤ t ∧ (∀ i, k.part i (k.evolve t x) = k.alone t (k.part i x)) ∧ k.alone t (k.part 0 x) ≠ k.part 0 x

/-- C1 (S). Energy passes from one part to the other while the total stays the same, as in Compton scattering
measured event by event. The evolution is a flow and the parts are things with motions of their own; a part alone
keeps its energy; the total (with what is held between them) never changes and isn't the same for every state;
and in some process the first part's energy, measured while nothing is held between them before and after, has
changed. A free body crossing from one region to another doesn't meet it. -/
def C1 (k : Conserved sc) : Prop :=
  k.flow ∧ k.parts ∧ (∀ t p, k.energyOf (k.alone t p) = k.energyOf p) ∧
  (∀ t x, k.energy (k.evolve t x) = k.energy x) ∧ (∃ x y, Apart (k.energy x) (k.energy y)) ∧
  ∃ t x, k.between x = 0 ∧ k.between (k.evolve t x) = 0 ∧
    Apart (k.energyOf (k.part 0 (k.evolve t x))) (k.energyOf (k.part 0 x))

/-- C2 (S). Momentum passes from one part to the other while the total stays the same: as C1, for momentum. -/
def C2 (k : Conserved sc) : Prop :=
  k.flow ∧ k.parts ∧ (∀ t p i, k.momentumOf (k.alone t p) i = k.momentumOf p i) ∧
  (∀ t x i, k.momentum (k.evolve t x) i = k.momentum x i) ∧ (∃ x y i, Apart (k.momentum x i) (k.momentum y i)) ∧
  ∃ t x i, Apart (k.momentumOf (k.part 0 (k.evolve t x)) i) (k.momentumOf (k.part 0 x) i)

/-- C3 (S). Angular momentum passes from one part to the other while the total stays the same: as C1, for angular
momentum. -/
def C3 (k : Conserved sc) : Prop :=
  k.flow ∧ k.parts ∧ (∀ t p i, k.angMomOf (k.alone t p) i = k.angMomOf p i) ∧
  (∀ t x i, k.angMom (k.evolve t x) i = k.angMom x i) ∧ (∃ x y i, Apart (k.angMom x i) (k.angMom y i)) ∧
  ∃ t x i, Apart (k.angMomOf (k.part 0 (k.evolve t x)) i) (k.angMomOf (k.part 0 x) i)

/-- C4 (S). Electric charge is never made or lost: whatever turns into whatever, the total charge stays; every
decay is such a turning; something charged does turn into something else; and some charged kind that exists
alone has no decay at all (the electron). -/
def C4 (q : Quanta sc) : Prop :=
  (∀ a b, q.becomes a b → (a.map q.charge).sum = (b.map q.charge).sum) ∧
  (∀ k ch, ch ∈ q.decays k → q.becomes [k] ch) ∧
  (∃ a b, q.becomes a b ∧ a ≠ b ∧ ∃ k, k ∈ a ∧ Apart (q.charge k) 0) ∧
  ∃ k, q.free k ∧ Apart (q.charge k) 0 ∧ q.decays k = []

/-! ## The universe as a whole -/

/-- The scale factor grows now at the rate `H`: over a short time `e` it changes by `H·scale·e`, as closely as
you like. -/
def _root_.RealityCheck.Cosmos.growsAt (u : Cosmos sc) (H : sc.S) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ e, 0 < e → e < δ →
    Near (u.scale (u.now + e) - u.scale u.now) (H * u.scale u.now * e) (ε * H * u.scale u.now * e) ∧
    Near (u.scale u.now - u.scale (u.now - e)) (H * u.scale u.now * e) (ε * H * u.scale u.now * e)

/-- Nearby galaxies recede at `H` times their distance, as closely as you like. -/
def _root_.RealityCheck.Cosmos.hubble (u : Cosmos sc) (H : sc.S) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ d, 0 < d → d < δ → Near (u.recession d) (H * d) (ε * H * d)

/-- K1 (W). The scale factor is positive and growing now at a rate H > 0, the same H at which nearby galaxies
recede in proportion to distance; and an event seen from when the universe was up to 2.2 times smaller is seen
slowed by the factor the universe has grown since, to 2%. No value of H is asked. -/
def K1 (u : Cosmos sc) : Prop :=
  0 < u.scale u.now ∧
  (∃ H : sc.S, 0 < H ∧ u.growsAt H ∧ u.hubble H) ∧
  ∀ t h, t ≤ u.now → 10 * u.scale u.now ≤ 22 * u.scale t →
    NearPart 100 (u.stretch t h * u.scale t) (u.scale u.now) (2 * u.scale u.now)

/-- K2 (S). The expansion has been speeding up: the scale factor grows now at a rate H > 0, and near now it
bends upward. -/
def K2 (u : Cosmos sc) : Prop :=
  ∃ H h : sc.S, 0 < H ∧ 0 < h ∧ u.growsAt H ∧
    ∀ e, 0 < e → e ≤ h → 2 * u.scale u.now < u.scale (u.now + e) + u.scale (u.now - e)

/-- K3 (W, provisional evenness bound). Heat radiation is a blackbody at every temperature T > 0: photons per
mode n(ν) is positive, never rises with frequency, and 1 + 1/n multiplies when a frequency step ν₀ > 0 is added
(which is n = 1/(e^(hν/kT) − 1) read every ν₀, and is written multiplied out; one step keeps the goal within reach
of the rationals); the spectrum depends on frequency over temperature only. The afterglow's temperature is positive, even in every
direction to 1 part in 10³, and not perfectly even. Its value is data, not a goal. -/
def K3 (u : Cosmos sc) : Prop :=
  (∀ T ν hT hν, 0 < u.occupancyT T ν hT hν) ∧
  (∀ T ν ν' hT hν hν', ν ≤ ν' → u.occupancyT T ν' hT hν' ≤ u.occupancyT T ν hT hν) ∧
  (∀ T hT, ∃ ν₀ h₀, ∀ ν hν h,
    u.occupancyT T ν₀ hT h₀ * u.occupancyT T ν hT hν * (u.occupancyT T (ν + ν₀) hT h + 1) =
      u.occupancyT T (ν + ν₀) hT h * (u.occupancyT T ν₀ hT h₀ + 1) * (u.occupancyT T ν hT hν + 1)) ∧
  (∀ l T ν hT hν hT' hν', 0 < l → u.occupancyT (l * T) (l * ν) hT' hν' = u.occupancyT T ν hT hν) ∧
  (∀ d d', 0 < u.afterglowTemp d ∧ NearPart 1000 (u.afterglowTemp d) (u.afterglowTemp d') (u.afterglowTemp d)) ∧
  ∃ d d', Apart (u.afterglowTemp d) (u.afterglowTemp d')

/-- K5 (W, provisional tolerance). In the matter era a small positive ripple keeps growing, in step with the
scale factor to 10%. -/
def K5 (u : Cosmos sc) : Prop :=
  u.matterStart < u.matterEnd ∧ 0 < u.contrast u.matterStart ∧ 0 < u.scale u.matterStart ∧
  (∀ t t', u.matterStart ≤ t → t < t' → t' ≤ u.matterEnd → u.contrast t < u.contrast t') ∧
  ∀ t, u.matterStart ≤ t → t ≤ u.matterEnd →
    NearPart 10 (u.contrast t * u.scale u.matterStart) (u.contrast u.matterStart * u.scale t)
      (u.contrast u.matterStart * u.scale t)

/-- K6 (W). Space is flat to 1%: with H > 0 the Hubble rate, a triangle of side L up to c/H has angles adding
to 180° within 0.0044·(H·L/c)² radians (1% of its area in units of (c/H)²). -/
def K6 (cs : Constants sc) (u : Cosmos sc) : Prop :=
  0 < cs.c ∧ ∃ H : sc.S, 0 < H ∧ u.hubble H ∧ ∀ L, 0 < L → H * L ≤ cs.c →
    NearPart 10000 (u.angleExcess L * (cs.c * cs.c)) 0 (44 * (H * L) * (H * L))

end

end Goals

open Goals in
/-- The Lean statement a theory must prove to meet each target. Merged targets (M3, L6, Q4, T1) keep their ids
and have no goal. -/
def Statement : TId → Model → Prop
  | .M1, m => match m.consts with | none => False | some c => match m.quanta with | none => False | some q => M1 c q
  | .M2, m => match m.quanta with | some q => M2 q | none => False
  | .M3, _ => False
  | .M4, m => match m.quanta with | some q => M4 q | none => False
  | .M5, m => match m.quanta with | some q => M5 q | none => False
  | .M6, m => match m.quanta with | some q => M6 q | none => False
  | .M7, m => match m.quanta with | some q => M7 q | none => False
  | .M8, m => match m.quanta with | some q => M8 q | none => False
  | .M9, m => match m.quanta with | some q => M9 q | none => False
  | .M10, m => match m.quanta with | some q => M10 q | none => False
  | .M11, m => NumGoal .M11 m
  | .M12, m => NumGoal .M12 m
  | .M13, m => NumGoal .M13 m
  | .M14, m => NumGoal .M14 m
  | .M15, m => NumGoal .M15 m
  | .M16, m => NumGoal .M16 m
  | .M17, m => NumGoal .M17 m
  | .M18, m => NumGoal .M18 m
  | .M19, m => NumGoal .M19 m
  | .M20, m => NumGoal .M20 m
  | .M21, m => NumGoal .M21 m
  | .M22, m => NumGoal .M22 m
  | .M23, m => NumGoal .M23 m
  | .M24, m => NumGoal .M24 m
  | .M25, m => NumGoal .M25 m
  | .M26, m => NumGoal .M26 m
  | .M27, m => NumGoal .M27 m
  | .M28, m => NumGoal .M28 m
  | .M29, m => NumGoal .M29 m
  | .F1, m => match m.consts with | none => False | some c => match m.quanta with | none => False | some q => F1 c q
  | .F2, m => match m.quanta with | some q => F2 q | none => False
  | .F3, m => match m.quanta with | some q => F3 q | none => False
  | .F4, m => match m.quanta with | some q => F4 q | none => False
  | .F5, m => match m.quanta with | some q => F5 q | none => False
  | .F6, m => NumGoal .F6 m
  | .F7, m => NumGoal .F7 m
  | .F8, m => NumGoal .F8 m
  | .F9, m => NumGoal .F9 m
  | .G1, m => match m.grav with | some g => G1 g | none => False
  | .G2, m => match m.grav with | some g => G2 g | none => False
  | .G3, m => NumGoal .G3 m
  | .G4, m => NumGoal .G4 m
  | .G5, m => match m.consts with | none => False | some c => match m.grav with | none => False | some g => G5 c g
  | .G6, m => match m.consts with | none => False | some c => match m.grav with | none => False | some g => G6 c g
  | .G7, m => NumGoal .G7 m
  | .G8, m => NumGoal .G8 m
  | .G9, m => NumGoal .G9 m
  | .G10, m => NumGoal .G10 m
  | .G11, m => NumGoal .G11 m
  | .G12, m => NumGoal .G12 m
  | .G13, m => NumGoal .G13 m
  | .G14, m => NumGoal .G14 m
  | .G15, m => NumGoal .G15 m
  | .G16, m => NumGoal .G16 m
  | .G17, m => NumGoal .G17 m
  | .G18, m => NumGoal .G18 m
  | .G19, m => NumGoal .G19 m
  | .G20, m => NumGoal .G20 m
  | .G21, m => NumGoal .G21 m
  | .G22, m => NumGoal .G22 m
  | .G23, m => NumGoal .G23 m
  | .G24, m => NumGoal .G24 m
  | .G25, m => NumGoal .G25 m
  | .G26, m => NumGoal .G26 m
  | .G27, m => NumGoal .G27 m
  | .G28, m => NumGoal .G28 m
  | .G29, m => NumGoal .G29 m
  | .G30, m => NumGoal .G30 m
  | .G31, m => NumGoal .G31 m
  | .G32, m => NumGoal .G32 m
  | .L1, m => match m.consts with | none => False | some c => match m.kin with | none => False | some k => L1 c k
  | .L2, m => match m.consts with | none => False | some c => match m.kin with | none => False | some k => L2 c k
  | .L3, m => match m.consts with | none => False | some c => match m.kin with | none => False | some k => L3 c k
  | .L4, m => match m.consts with | none => False | some c => match m.kin with | none => False | some k => L4 c k
  | .L5, m => match m.consts with | none => False | some c => match m.kin with | none => False | some k => L5 c k
  | .L6, _ => False
  | .L7, m => match m.consts with | none => False | some c => match m.emission with | none => False | some e => L7 c e
  | .L8, m => NumGoal .L8 m
  | .Q1, m => match m.quanta with | some q => Q1 q | none => False
  | .Q2, m => match m.quanta with | some q => Q2 q | none => False
  | .Q3, m => match m.quanta with | some q => Q3 q | none => False
  | .Q4, _ => False
  | .Q5, m => match m.quanta with | some q => Q5 q | none => False
  | .Q6, m => match m.quanta with | some q => Q6 q | none => False
  | .Q7, m => match m.quanta with | some q => Q7 q | none => False
  | .Q8, m => NumGoal .Q8 m
  | .Q9, m => match m.consts with | none => False | some c => match m.quanta with | none => False | some q => Q9 c q
  | .Q10, m => match m.quanta with | some q => Q10 q | none => False
  | .Q11, m => NumGoal .Q11 m
  | .Q12, m => NumGoal .Q12 m
  | .Q13, m => NumGoal .Q13 m
  | .Q14, m => NumGoal .Q14 m
  | .Q15, m => NumGoal .Q15 m
  | .Q16, m => NumGoal .Q16 m
  | .Q17, m => NumGoal .Q17 m
  | .Q18, m => NumGoal .Q18 m
  | .Q19, m => NumGoal .Q19 m
  | .Q20, m => NumGoal .Q20 m
  | .Q21, m => NumGoal .Q21 m
  | .Q22, m => NumGoal .Q22 m
  | .T1, _ => False
  | .T2, m => match m.thermo with | some t => T2 t | none => False
  | .T3, m => match m.consts with | none => False | some c => match m.thermo with | none => False | some t => T3 c t
  | .T4, m => match m.thermo with | some t => T4 t | none => False
  | .T5, m => NumGoal .T5 m
  | .T6, m => NumGoal .T6 m
  | .C1, m => (match m.conserved with | some k => C1 k | none => False) ∨ ∃ k ∈ m.moreConserved, C1 k
  | .C2, m => (match m.conserved with | some k => C2 k | none => False) ∨ ∃ k ∈ m.moreConserved, C2 k
  | .C3, m => (match m.conserved with | some k => C3 k | none => False) ∨ ∃ k ∈ m.moreConserved, C3 k
  | .C4, m => match m.quanta with | some q => C4 q | none => False
  | .K1, m => match m.cosmos with | some u => K1 u | none => False
  | .K2, m => match m.cosmos with | some u => K2 u | none => False
  | .K3, m => match m.cosmos with | some u => K3 u | none => False
  | .K4, m => NumGoal .K4 m
  | .K5, m => match m.cosmos with | some u => K5 u | none => False
  | .K6, m => match m.consts with | none => False | some c => match m.cosmos with | none => False | some u => K6 c u
  | .K7, m => NumGoal .K7 m
  | .K8, m => NumGoal .K8 m
  | .K9, m => NumGoal .K9 m
  | .K10, m => NumGoal .K10 m
  | .N1, m => NumGoal .N1 m
  | .N2, m => NumGoal .N2 m
  | .N3, m => NumGoal .N3 m
  | .N4, m => NumGoal .N4 m
  | .N5, m => NumGoal .N5 m
  | .N6, m => NumGoal .N6 m

/-- A proof that a theory's model meets one target. Lean checks the proof's type when the sheet compiles. -/
structure Meets (m : Model) where
  id : TId
  proof : Statement id m

end RealityCheck
