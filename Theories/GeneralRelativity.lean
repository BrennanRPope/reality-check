import RealityCheck.Basic
import RealityCheck.Derive
import RealityCheck.Lorentz
import RealityCheck.RoundMass
import RealityCheck.WaveEquation

/-!
# General relativity (1915): a first-pass answer sheet

Einstein's theory of gravity on its own: spacetime is curved by energy and momentum, and free bodies follow its
straightest paths. Matter is put in by hand; there are no quanta. Sources: Einstein (1915, 1916); Misner, Thorne
and Wheeler, Gravitation (1973); Wald, General Relativity (1984); Will, "The Confrontation between General
Relativity and Experiment", Living Reviews in Relativity (2014).

A first pass, written Dec 5, 2026; Dec 6, 2026: the gravity, clock, wave and local-frame targets proved in Lean.
Corrections welcome.
Only a target proved in Lean counts as met, and this sheet meets thirteen.

- **Numbers from declared inputs (G3, G4, G8, G11).** Light bending at the Sun's limb, 4GM/(c²R); Mercury's
  perihelion advance, 6πGM/(c²a(1 − e²)) an orbit; Gravity Probe B's frame dragging, GJ/(2c²a³); and the radar delay
  coefficient 2GM/c³. Each is worked out in Lean from measured constants that are not measurements of the effect,
  and proved to lie in the measured window. All four formulas are the theory's weak-field results, written in, not
  yet derived in Lean from the field equations.
- **The binary pulsar (G10).** The period change of PSR B1913+16, from its period, eccentricity, periastron advance
  and γ: the masses come from GR's timing formulas and go into the quadrupole formula. All written in; the square
  roots are taken at input values within 2σ of the declared ones where they are rational.
- **The theory's own pieces (G1, G2, G5, G6, L1, L2, L5, L7).** Free fall, clocks and waves outside one round mass,
  and the local frame at one event, built from Schwarzschild's metric. Free fall and clocks are read off one curve,
  f(r) = 1 − r_s/r (`RealityCheck.RoundMass`), and the waves' speed off the wave equation (`RealityCheck.WaveEquation`),
  both on the sheet's own fractions; this sheet proves its pieces are those expressions. It uses no Mathlib. Taken as
  given: the metric solves the vacuum field equations, the geodesic equation, and the linearized field equations being
  the wave equation. The flat-spacetime targets hold only locally, and the sheet
  proves them for the local frame of a static observer at one event of the curved spacetime, not for special
  relativity's flat model.

Black holes (G7) and the expanding universe need more than this: see their answers.

Domains: gravity, and spacetime and motion. General relativity on its own claims gravity and the spacetime
it curves (special relativity is its local limit). The universe as a whole is ΛCDM's sheet, so the cosmology
targets are outside this one's domain.
-/

namespace Theories

open RealityCheck

namespace GR

/-- PSR B1913+16's timing parameters (Weisberg and Huang 2016), named so proofs can point at them. -/
def iPb : Input :=
  { name := "Pb_B1913", quantity := "Pb_B1913", num := 322997448918, den := 1000000000000,
    unit := "days", sigmaNum := 3, source := "PSR B1913+16's orbital period (Weisberg and Huang 2016, from pulse timing)" }
def iE : Input :=
  { name := "e_B1913", quantity := "e_B1913", num := 6171340, den := 10000000, sigmaNum := 4,
    source := "PSR B1913+16's orbital eccentricity (Weisberg and Huang 2016)" }
def iOmegadot : Input :=
  { name := "omegadot_B1913", quantity := "omegadot_B1913", num := 4226585, den := 1000000,
    unit := "degrees per year", sigmaNum := 4, source := "PSR B1913+16's advance of periastron (Weisberg and Huang 2016)" }
def iGamma : Input :=
  { name := "gamma_B1913", quantity := "gamma_B1913", num := 4295, den := 1000000, unit := "s",
    sigmaNum := 2, source := "PSR B1913+16's time-dilation and redshift parameter γ (Weisberg and Huang 2016)" }

/-- The measured constants the five numbers are worked out from. None is a measurement of light bending, the
radar delay, Mercury's perihelion advance, frame dragging or the binary pulsar's period change. -/
def inputs : List Input := [
  { name := "GM_sun", quantity := "GM_sun", num := 132712440018, den := 1, unit := "10⁹ m³/s²",
    source := "Solar mass parameter from planetary ephemerides (IAU 2015 nominal value)" },
  { name := "c", quantity := "c", num := 299792458, unit := "m/s", source := "Exact by definition of the metre (SI, 1983)" },
  { name := "R_sun", quantity := "R_sun", num := 695700000, unit := "m",
    source := "Solar radius from helioseismology (IAU 2015 nominal value; Haberreiter et al. 2008)" },
  { name := "pi", quantity := "pi", num := 314159265358979, den := 100000000000000, source := "mathematics" },
  { name := "au", quantity := "au", num := 149597870700, unit := "m",
    source := "The astronomical unit, exact by definition (IAU 2012, Resolution B2)" },
  { name := "a_Mercury", quantity := "a_Mercury", num := 38709927, den := 100000000, unit := "au",
    source := "Mercury's semi-major axis, J2000 (Standish and Williams, JPL, Keplerian elements for approximate positions of the major planets)" },
  { name := "e_Mercury", quantity := "e_Mercury", num := 20563593, den := 100000000,
    source := "Mercury's orbital eccentricity, J2000 (Standish and Williams, JPL)" },
  { name := "P_Mercury", quantity := "P_Mercury", num := 879691, den := 10000, unit := "days",
    source := "Mercury's sidereal orbital period (NASA planetary fact sheet)" },
  { name := "GM_earth", quantity := "GM_earth", num := 3986004418, den := 10000, unit := "10⁹ m³/s²",
    source := "Earth's mass parameter (IERS Conventions 2010; from satellite laser ranging)" },
  { name := "k_earth", quantity := "C_over_MR2_earth", num := 3307144, den := 10000000,
    source := "Earth's polar moment of inertia over M·R² for the equatorial radius (Yoder 1995, Global Earth Physics; from precession and the gravity field)" },
  { name := "R_earth", quantity := "R_earth", num := 6378137, unit := "m",
    source := "Earth's equatorial radius (GRS 80 / WGS 84)" },
  { name := "omega_earth", quantity := "omega_earth", num := 7292115, den := 100000000000, unit := "rad/s",
    source := "Earth's rotation rate (IERS Conventions 2010)" },
  { name := "a_GPB", quantity := "a_GPB", num := 70274, den := 10, unit := "km",
    source := "Gravity Probe B's orbital radius, 642 km up in a polar orbit (Everitt et al. 2011)" },
  iPb, iE, iOmegadot, iGamma ]

/-! ## General relativity's own pieces

Units with G = c = 1, and lengths in units of the Schwarzschild radius `r_s = 2GM/c²` of one round,
non-spinning mass (the Sun, say). Everything below is a rational number, and `accel_from_metric`, `pull_from_metric` and
`clock_from_metric` prove that these numbers are the ones the metric gives. One curve does it, `f(r) = 1 − r_s/r`: half its
steepness is the fall and its height is a clock's rate squared (`RealityCheck.RoundMass`).

**Free fall (G1, G2).** A body released at radius `r` follows a geodesic of Schwarzschild's metric. Its radial
acceleration in its own time is `−r_s/(2r²)` (`RealityCheck.RoundMass.fall`, from the Christoffel
symbols of `g_tt = −f`, `g_rr = 1/f`), and nothing in the geodesic equation knows what the body is made of. The pull
of a mass `m₁` on a body of mass `m₂` is `m₂` times that acceleration toward `m₁`, whose `r_s` is `2m₁`: `m₂·m₁/r²`
exactly, in this time and this (areal) radius. That is the test-body limit; for two comparable masses the
corrections are of order `Gm/(c²r)`, which the band chosen for G2 keeps below 2 × 10⁻³.

**Clocks (G5).** A clock held at radius `r` runs at `√(1 − r_s/r)` against coordinate time, from `dτ² = f dt²` on
its worldline. A place is named by that rate `s`, with `0 ≤ s ≤ 1`: it is the radius `r_s/(1 − s²)`, where the
rate is exactly `s` (`RealityCheck.RoundMass.rate_unique`), and `s = 1` is far away. These radii come as close
as you like to any radius outside the horizon. The Newtonian potential there, `−GM/r`, is `−(1 − s²)/2`.

**Waves (G6).** Small ripples of the metric obey the wave equation with speed c (the linearized vacuum equations in
the Lorenz gauge, taken as given), and a plane wave solves it exactly when it moves at c
(`wave_speed_from_equation`, from `RealityCheck.WaveEquation.plane_solves_iff`). In the transverse traceless gauge a wave moving along z is a symmetric,
traceless 2 × 2 matrix `[[a, b], [b, −a]]` across its direction of travel; a turn `R` about the direction acts on it
as a tensor, `h ↦ R·h·Rᵀ`, worked out here by multiplying matrices.

**Local frames (L1, L2, L5, L7).** At one event, the place where a static clock runs at 4/5 (`r = 25 r_s/9`),
displacements are coordinate steps (dt, dr) and the interval is the metric there, `−f dt² + dr²/f` with `f = 16/25`.
In the static observer's frame (time `√f·dt`, distance `dr/√f`) this is the interval of special relativity, so the
light-cone coordinates `u = √f·dt + dr/√f`, `w = √f·dt − dr/√f` carry the shared kit RealityCheck.Lorentz's
algebra: velocities named by their Doppler factor, boosts `(u, w) ↦ (D·u, w/D)`. That is general relativity's local
Lorentz invariance at an event of a curved spacetime; curvature enters these steps only at second order in their
size, which the goals don't probe. Energy and momentum are conserved there too (the stress tensor has no
divergence), so a body at rest that gives off two equal flashes in opposite directions keeps the rest of its
four-momentum.

Handed over here, not in a shared kit. -/

open RealityCheck.Lorentz RealityCheck.Constructive

/-- The Schwarzschild radius of the central mass: the unit of length. -/
def rs : Fraction := 1

/-- c = 1. General relativity has no ħ and no Boltzmann constant (0 here, so nothing that needs them passes by
accident); the year isn't used by any goal this sheet claims. -/
def consts : Constants fractionScalars := { c := 1, hbar := 0, kB := 0, year := 0 }

/-- What a test body is made of (the makeups the torsion balances and MICROSCOPE compared). -/
inductive Makeup where
  | beryllium | titanium | aluminium | platinum
  deriving DecidableEq

/-- A start: released from rest at radius `r`, outside the horizon. -/
structure Start where
  r : Fraction
  outside : rs < r

/-- A body's radial acceleration in its own time, from the geodesic equation: `−r_s/(2r²)`, whatever the body. -/
def accel (_ : Makeup) (st : Start) : Fraction := -(rs / (2 * (st.r * st.r)))

/-- The pull of `m₁` on `m₂` a distance `r` apart: `m₂` times its free-fall acceleration toward `m₁`, whose
Schwarzschild radius is `2m₁` (G = c = 1). -/
def pull (m₁ m₂ r : Fraction) : Fraction := m₂ * ((2 * m₁) / (2 * (r * r)))

/-- A place, named by the rate `s` of a clock held there: the radius `r_s/(1 − s²)`, or far away at `s = 1`. -/
structure Place where
  s : Fraction
  nonneg : 0 ≤ s
  le_one : s ≤ 1

/-- The Newtonian potential `−GM/r` at a place: `−(1 − s²)/2`. -/
def potential (p : Place) : Fraction := -(1 - p.s * p.s) / 2

/-- A 2 × 2 matrix. -/
structure Mat2 where
  a : Fraction
  b : Fraction
  c : Fraction
  d : Fraction

def Mat2.mul (x y : Mat2) : Mat2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def Mat2.transpose (x : Mat2) : Mat2 := ⟨x.a, x.c, x.b, x.d⟩

/-- A gravitational wave's shape across its direction of travel, in the transverse traceless gauge: the
symmetric traceless matrix `[[plus, cross], [cross, −plus]]`. -/
structure TT where
  plus : Fraction
  cross : Fraction

def TT.toMat (h : TT) : Mat2 := ⟨h.plus, h.cross, h.cross, -h.plus⟩

/-- The turn by the angle with cosine `co` and sine `si` about the direction of travel. -/
def turnMat (co si : Fraction) : Mat2 := ⟨co, -si, si, co⟩

/-- A turn acts on the wave as a tensor, `h ↦ R·h·Rᵀ`; the result is again symmetric and traceless, and this reads
its two entries off. -/
def turnTT (co si : Fraction) (h : TT) : TT :=
  let m := ((turnMat co si).mul h.toMat).mul (turnMat co si).transpose
  ⟨m.a, m.b⟩

def grav : Gravity fractionScalars where
  Body := Makeup
  Start := Start
  accel := accel
  pull := fun m₁ m₂ r _ => pull m₁ m₂ r
  Place := Place
  potential := potential
  clockRate p := p.s
  waveSpeed := 1
  Mode := TT
  madd h k := ⟨h.plus + k.plus, h.cross + k.cross⟩
  msmul (r : Fraction) h := ⟨r * h.plus, r * h.cross⟩
  turnMode := turnTT

/-! ### The local frame at one event -/

/-- A coordinate step at the event. -/
structure Step where
  dt : Fraction
  dr : Fraction

/-- The rate of a static clock at the event, `√f` (f = 16/25 at `r = 25 r_s/9`). -/
def s₀ : Fraction := 4 / 5

/-- A step in the static observer's light-cone coordinates. -/
def toLC (d : Step) : LC Fraction := ⟨s₀ * d.dt + d.dr / s₀, s₀ * d.dt - d.dr / s₀⟩

/-- And back. -/
def ofLC (x : LC Fraction) : Step := ⟨(x.u + x.w) / (2 * s₀), s₀ * (x.u - x.w) / 2⟩

/-- A velocity in the local frame, named by its Doppler factor D ≥ 0. -/
structure Vel where
  D : Fraction
  nonneg : 0 ≤ D

def kin : Kinematics fractionScalars where
  Vel := Vel
  add u v := ⟨u.D * v.D, OrderedFieldFacts.mul_nonneg u.nonneg v.nonneg⟩
  speedSq v := speed v.D * speed v.D
  clockRate v := rate v.D
  Disp := Step
  dadd d e := ⟨d.dt + e.dt, d.dr + e.dr⟩
  smul (r : Fraction) d := ⟨r * d.dt, r * d.dr⟩
  time d := s₀ * d.dt
  distSq d := d.dr * d.dr / (s₀ * s₀)
  interval d := -(s₀ * s₀) * (d.dt * d.dt) + d.dr * d.dr / (s₀ * s₀)
  influences d := LC.forward (toLC d)
  boost v d := ofLC (LC.boost v.D (toLC d))
  History := Step
  steps h := [h]
  allowed d := LC.forward (toLC d)
  boostHistory v d := ofLC (LC.boost v.D (toLC d))

/-- A four-momentum along one line: energy and momentum (c = 1). -/
structure FourMom where
  E : Fraction
  p : Fraction

/-- A body of mass `M` at rest gives off energy `E` as two equal flashes in opposite directions. -/
structure Process where
  M : Fraction
  E : Fraction

/-- What is left after the flashes: the four-momentum before, less the two flashes', each of energy E/2 and
momentum ±E/2 (energy and momentum are conserved in the local frame). -/
def Process.left (pr : Process) : FourMom := ⟨pr.M - pr.E / 2 - pr.E / 2, 0 - pr.E / 2 + pr.E / 2⟩

/-- The rest of the body is left at rest (its momentum is 0), so its mass is its four-momentum's length, which is
its energy part. -/
theorem Process.left_at_rest (pr : Process) : pr.left.p = 0 := by
  show 0 - pr.E / 2 + pr.E / 2 = 0; constructive_ring

def emission : Emission fractionScalars where
  Process := Process
  massBefore pr := pr.M
  massAfter pr := pr.left.E
  energyOut pr := pr.E

def model : Model :=
  { consts := some consts, grav := some grav, kin := some kin, emission := some emission,
    predict := fun k => if k = "G3" then some 1751170 else if k = "G11" then some 9850982
      else if k = "G4" then some 4298 else if k = "G8" then some 408
      else if k = "G10" then some (-2402) else none }

/-! ### The pieces are the metric's own expressions -/

/-- The curve `1 − r_s/y`: the metric's time part is `g_tt = −timePart`. -/
def timePart (r_s y : Fraction) : Fraction := 1 - r_s / y

/-- The metric's distance part, `g_rr = 1/f`. -/
def spacePart (r_s y : Fraction) : Fraction := 1 / timePart r_s y

theorem timePart_is (r_s : Fraction) : RoundMass.IsTimePart r_s (timePart r_s) := fun y hy => by
  have hy0 : y ≠ 0 := OrderedFieldFacts.ne_of_gt hy
  show y * (1 - r_s / y) = y - r_s
  constructive_field

theorem spacePart_is {r_s : Fraction} (h0 : 0 ≤ r_s) : RoundMass.IsSpacePart r_s (timePart r_s) (spacePart r_s) :=
  fun y hy => by
    have e := timePart_is r_s y (OrderedFieldFacts.lt_of_le_of_lt h0 hy)
    have ne : timePart r_s y ≠ 0 := fun z => by
      rw [z, OrderedFieldFacts.mul_zero] at e
      exact OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.sub_pos_of_lt hy) e.symm
    show timePart r_s y * (1 / timePart r_s y) = 1
    rw [OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul, OrderedFieldFacts.mul_inv_cancel _ ne]

/-- The geodesic equation's acceleration for motion along a radius, `−Γʳ_tt·T − Γʳ_rr·R` with `T = ṫ²` and `R = ṙ²`, where
`Γʳ_tt = −½·f·∂g_tt` and `Γʳ_rr = ½·f·∂g_rr`. It takes the metric's height `f` and the two slopes at the body's place. -/
def radialAccel (f dtt drr T R : Fraction) : Fraction := (f * dtt * T - f * drr * R) / 2

/-- Free fall outside a mass whose horizon radius is `r_s`: whatever numbers are the slopes of `g_tt` and `g_rr` at `r`, and
however fast the body moves (`T`, `R` with a four-velocity of unit length), the geodesic equation gives `−r_s/(2r²)`. -/
theorem fall_from_metric {r_s r dtt drr T R : Fraction} (h0 : 0 ≤ r_s) (hr : r_s < r)
    (htt : Slope.HasSlope (fun y => -timePart r_s y) r dtt) (hrr : Slope.HasSlope (spacePart r_s) r drr)
    (unit : -timePart r_s r * T + spacePart r_s r * R = -1) :
    radialAccel (timePart r_s r) dtt drr T R = -(r_s / (2 * (r * r))) := by
  have hr0 : r ≠ 0 := OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.lt_of_le_of_lt h0 hr)
  have key := RoundMass.fall (A := radialAccel (timePart r_s r) dtt drr T R) h0 hr (timePart_is r_s) (spacePart_is h0)
    htt hrr unit (by unfold radialAccel; constructive_field)
  generalize radialAccel (timePart r_s r) dtt drr T R = A at key ⊢
  have e : r_s = -(2 * (r * r) * A) := by rw [key]; constructive_ring
  rw [e]
  constructive_field

/-- Those slopes exist, so `fall_from_metric` is about something: `−r_s/r²` and `−r_s/(r − r_s)²`. -/
theorem slopes_exist {r_s r : Fraction} (h0 : 0 ≤ r_s) (hr : r_s < r) :
    Slope.HasSlope (fun y => -timePart r_s y) r (-(r_s * (r⁻¹ * r⁻¹))) ∧
    Slope.HasSlope (spacePart r_s) r (-(r_s * ((r - r_s)⁻¹ * (r - r_s)⁻¹))) := by
  have hr0 := OrderedFieldFacts.lt_of_le_of_lt h0 hr
  exact ⟨RoundMass.slope_time (timePart_is r_s) hr0
      (OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hr0)),
    RoundMass.slope_space h0 (timePart_is r_s) (spacePart_is h0) hr
      (OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.sub_pos_of_lt hr)))⟩

/-- The model's acceleration is the geodesic equation's, for any body moving along the radius with a unit
four-velocity (at rest: `R = 0`). Here `T` and `R` are the sheet's fractions; `RoundMass.fall` says the same for any numbers
a theory brings, real ones included. -/
theorem accel_from_metric (b : Makeup) (st : Start) {dtt drr T R : Fraction}
    (htt : Slope.HasSlope (fun y => -timePart rs y) st.r dtt) (hrr : Slope.HasSlope (spacePart rs) st.r drr)
    (unit : -timePart rs st.r * T + spacePart rs st.r * R = -1) :
    radialAccel (timePart rs st.r) dtt drr T R = accel b st :=
  fall_from_metric (by decide +kernel) st.outside htt hrr unit

/-- The model's pull of `m₁` on `m₂` is `m₂` times the geodesic equation's acceleration toward `m₁`, whose horizon radius is
`2m₁`, at any distance beyond it. -/
theorem pull_from_metric {m₁ m₂ r dtt drr T R : Fraction} (h0 : 0 ≤ m₁) (hr : 2 * m₁ < r)
    (htt : Slope.HasSlope (fun y => -timePart (2 * m₁) y) r dtt) (hrr : Slope.HasSlope (spacePart (2 * m₁)) r drr)
    (unit : -timePart (2 * m₁) r * T + spacePart (2 * m₁) r * R = -1) :
    m₂ * -radialAccel (timePart (2 * m₁) r) dtt drr T R = pull m₁ m₂ r := by
  rw [fall_from_metric (OrderedFieldFacts.ofNat_mul_nonneg 2 h0) hr htt hrr unit, OrderedFieldFacts.neg_neg]
  rfl

/-! A body at rest at r = 2, where `T = 2`: the four-velocity has unit length, the two slopes there are −1/4 and −1, and the
acceleration comes out as the model's −1/8. A wrong slope is refused: −1/3 is not the slope of `g_tt` there. -/

example : -timePart rs 2 * 2 + spacePart rs 2 * 0 = -1 := by decide +kernel
example : -(rs * ((2 : Fraction)⁻¹ * 2⁻¹)) = -(1 / 4) ∧ -(rs * ((2 - rs)⁻¹ * (2 - rs)⁻¹)) = -1 := by decide +kernel
example : radialAccel (timePart rs 2) (-(1 / 4)) (-1) 2 0 = accel .beryllium ⟨2, by decide⟩ := by decide +kernel
example : ¬ Slope.HasSlope (fun y => -timePart rs y) 2 (-(1 / 3)) := fun h =>
  absurd (h.unique (slopes_exist (r_s := rs) (by decide +kernel) (by decide +kernel)).1) (by decide +kernel)

/-- The radius of a place nearer than far away: `r_s/(1 − s²)`. -/
def Place.radius (p : Place) : Fraction := rs / (1 - p.s * p.s)

/-- At a place nearer than far away the curve's height is the model's clock rate squared; the model's rate is the only one
not below zero of which that is true; and the model's potential is `−GM/r` there, with `GM = r_s/2`. -/
theorem clock_from_metric (p : Place) (h : p.s < 1) :
    timePart rs p.radius = p.s * p.s ∧ (∀ w, 0 ≤ w → w * w = timePart rs p.radius → w = p.s) ∧
    -(rs / 2) / p.radius = potential p := by
  have hd : 0 < 1 - p.s * p.s := by
    have := OrderedFieldFacts.mul_self_lt_mul_self p.nonneg h
    rw [OrderedFieldFacts.mul_one] at this
    exact OrderedFieldFacts.sub_pos_of_lt this
  have hd0 := OrderedFieldFacts.ne_of_gt hd
  have place : p.radius * (1 - p.s * p.s) = rs := by
    show rs / (1 - p.s * p.s) * (1 - p.s * p.s) = rs
    generalize 1 - p.s * p.s = d at hd0 ⊢
    constructive_field
  have hr : 0 < p.radius := by
    show 0 < rs / (1 - p.s * p.s)
    rw [OrderedFieldFacts.div_def]
    exact OrderedFieldFacts.mul_pos (by decide +kernel) (OrderedFieldFacts.inv_pos_of_pos hd)
  refine ⟨RoundMass.height_eq (timePart_is rs) hr place,
    fun w hw clock => RoundMass.rate_unique (timePart_is rs) hr place p.nonneg hw clock, ?_⟩
  show -(1 / 2) / (1 / (1 - p.s * p.s)) = -(1 - p.s * p.s) / 2
  generalize 1 - p.s * p.s = d at hd0 ⊢
  constructive_field

/-- The model's wave speed is the wave equation's: a ripple of any shape that bends somewhere, sliding along at a speed v not
below zero, solves the equation with speed c exactly when v is the model's wave speed. -/
theorem wave_speed_from_equation {F F'' : Fraction → Fraction} (hF : ∀ x, WaveEquation.Bends F x (F'' x))
    (bends : ∃ x, F'' x ≠ 0) {v n : Fraction} (hn : v * n = 1) (hv : 0 ≤ v) :
    (∀ t z, WaveEquation.SolvesAt consts.c (WaveEquation.plane F n) t z) ↔ v = grav.waveSpeed := by
  obtain ⟨x, hx⟩ := bends
  refine (WaveEquation.plane_solves_iff hF ⟨x, apart_iff_ne.mpr hx⟩ hn).trans ⟨fun e => ?_, fun e => ?_⟩
  · exact Slope.eq_of_mul_self_eq hv (by decide +kernel : (0 : Fraction) ≤ 1) e
  · rw [e]; rfl

/-- There is such a shape, so that says something: the parabola x². -/
example : ∀ x : Fraction, WaveEquation.Bends (fun y => y * y) x 2 := WaveEquation.bends_square

/-! ### The goals -/

/-- G1: four makeups; a body released at r = 2 falls; and the acceleration doesn't depend on the body. -/
theorem g1 : Statement .G1 model := by
  refine (Agreement.G1_iff (α := Fraction) grav).mpr ?_
  refine ⟨⟨Makeup.beryllium, Makeup.titanium, fun h => by cases h⟩, ⟨Makeup.titanium, ⟨2, by decide⟩, ?_⟩, ?_⟩
  · show accel Makeup.titanium ⟨2, _⟩ ≠ (0 : Fraction)
    decide +kernel
  · intro b₁ b₂ st
    show (accel b₁ st - accel b₂ st) * (accel b₁ st - accel b₂ st) * fracOfInt (10^30)
      ≤ 49 * (accel b₁ st * accel b₁ st)
    have e : accel b₁ st = accel b₂ st := rfl
    have := OrderedFieldFacts.mul_self_nonneg (accel b₂ st)
    rw [e]; constructive_arith

/-- G2: with G = 1, on distances from 1 to 10¹⁵ (in units of r_s) and masses between 10⁻²¹·r² and 10⁻¹⁸·r²
(so `2m/r ≤ 2 × 10⁻³` throughout), the pull is m₁m₂/r² exactly. -/
theorem g2 : Statement .G2 model := by
  refine (Agreement.G2_iff (α := Fraction) grav).mpr ?_
  refine ⟨(1 : Fraction), (1 / fracOfInt (10^21) : Fraction), (1 / fracOfInt (10^18) : Fraction), (1 : Fraction), fracOfInt (10^15),
    show (0 : Fraction) < 1 by decide +kernel,
    ?_, fracLe _ _ (by decide +kernel), show (0 : Fraction) < 1 by decide +kernel, fracLe _ _ (by decide +kernel),
    fun (m₁ m₂ r : Fraction) _ hr _ h1 _ h2 _ => ?_⟩
  · show (0 : Fraction) < 1 / fracOfInt (10^21)
    decide +kernel
  · have hr1 : (1 : Fraction) ≤ r := hr
    have hA : (0 : Fraction) < 1 / fracOfInt (10^21) := by decide +kernel
    have h1' : 1 / fracOfInt (10^21) * r * r ≤ m₁ := h1
    have h2' : 1 / fracOfInt (10^21) * r * r ≤ m₂ := h2
    have hr' : 0 < r := by constructive_arith
    have hr0 : r * r ≠ 0 := OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.mul_pos hr' hr')
    have hA' := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos hA hr') hr'
    have hm := OrderedFieldFacts.mul_pos (OrderedFieldFacts.lt_of_lt_of_le hA' h1') (OrderedFieldFacts.lt_of_lt_of_le hA' h2')
    show Near (sc := fractionScalars) (pull m₁ m₂ r * (r * r) : Fraction) (1 * m₁ * m₂ : Fraction) (1 * m₁ * m₂ / 100 : Fraction)
    refine Near.of_eq ?_ (show (0 : Fraction) ≤ 1 * m₁ * m₂ / 100 by constructive_arith)
    show m₂ * ((2 * m₁) / (2 * (r * r))) * (r * r) = 1 * m₁ * m₂
    constructive_field

/-- G5: c = 1; far away the potential is 0; places come with a potential as weak as you like; and with K = 2 the
difference of two clocks' rates is the difference of the potentials, up to the second-order allowance: a clock at
rate `s` sits at potential `a = −(1 − s²)/2`, and `s − (1 + a) = −(1 − s)²/2`, which is at most `2a²` in size. -/
theorem g5 : Statement .G5 model := by
  refine (Agreement.G5_iff (α := Fraction) consts grav).mpr ?_
  refine ⟨show (0 : Fraction) < 1 by decide +kernel, ⟨⟨1, by decide +kernel, by decide +kernel⟩, ?_⟩, ?_, ⟨(2 : Fraction), ?_⟩⟩
  · show potential ⟨1, _, _⟩ = (0 : Fraction)
    decide +kernel
  · intro (ε : Fraction) hε
    have hε' : (0 : Fraction) < ε := hε
    -- a place whose clock runs at 1 − t, with t half of ε or a half, whichever is less
    obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : Fraction, 0 < t ∧ t ≤ 1 / 2 ∧ t ≤ ε / 2 := by
      rcases OrderedFieldFacts.le_total (a := ε) (b := 1) with h | h
      · exact ⟨ε / 2, by constructive_arith, by constructive_arith, OrderedFieldFacts.le_refl⟩
      · exact ⟨1 / 2, by decide +kernel, OrderedFieldFacts.le_refl, by constructive_arith⟩
    have e : ∀ h h', potential ⟨1 - t, h, h'⟩ = -t + t * t / 2 := fun _ _ => by
      show -(1 - (1 - t) * (1 - t)) / 2 = _; constructive_field
    have tt := OrderedFieldFacts.mul_pos ht0 ht0
    have t2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left ht1 (OrderedFieldFacts.le_of_lt ht0)
    refine ⟨⟨1 - t, by constructive_arith, by constructive_arith⟩, ?_, ?_, ?_⟩
    · show potential ⟨1 - t, _, _⟩ ≠ (0 : Fraction)
      rw [e]; intro h; constructive_arith
    · show -ε ≤ potential ⟨1 - t, _, _⟩
      rw [e]; constructive_arith
    · show potential ⟨1 - t, _, _⟩ ≤ ε
      rw [e]; constructive_arith
  · intro (p : Place) (p' : Place) (d : Fraction) hd hd0
    -- one place: s − (1 + a) = −(1 − s)²/2, no bigger than 2a² = (1 − s)²(1 + s)²/2
    have key : ∀ q : Place, q.s - 1 - potential q ≤ 0 ∧ -(2 * (potential q * potential q)) ≤ q.s - 1 - potential q := by
      intro q
      have h0 := q.nonneg
      have e : q.s - 1 - potential q = -((1 - q.s) * (1 - q.s)) / 2 := by unfold potential; constructive_field
      have e2 : 2 * (potential q * potential q) = (1 - q.s) * (1 - q.s) / 2
          + (1 - q.s) * (1 - q.s) * q.s + (1 - q.s) * (1 - q.s) * (q.s * q.s) / 2 := by
        unfold potential; constructive_field
      have a := OrderedFieldFacts.mul_self_nonneg (1 - q.s)
      have b := OrderedFieldFacts.mul_nonneg a h0
      have c := OrderedFieldFacts.mul_nonneg a (OrderedFieldFacts.mul_nonneg h0 h0)
      rw [e, e2]
      generalize (1 - q.s) * (1 - q.s) = A at *
      constructor <;> constructive_linarith
    have hd0' : (0 : Fraction) ≤ d := hd0
    have k1 := key p
    have k2 := key p'
    have s1 := OrderedFieldFacts.mul_self_nonneg (potential p)
    have s2 := OrderedFieldFacts.mul_self_nonneg (potential p')
    have hdd : (0 : Fraction) ≤ 52 * d / (fracOfInt (10^6) * (1 * 1)) := by
      rw [OrderedFieldFacts.div_def]; exact OrderedFieldFacts.mul_nonneg (by constructive_arith) (by decide +kernel)
    show Near (sc := fractionScalars) (p.s - p'.s : Fraction) ((potential p - potential p') / (1 * 1) : Fraction)
      (52 * d / (fracOfInt (10^6) * (1 * 1)) + 2 * (potential p * potential p + potential p' * potential p') / (1 * 1 * 1 * 1) : Fraction)
    generalize 52 * d / (fracOfInt (10^6) * (1 * 1)) = w at hdd ⊢
    generalize potential p * potential p = P at k1 s1 ⊢; generalize potential p' * potential p' = P' at k2 s2 ⊢
    generalize potential p = a at k1 ⊢; generalize potential p' = a' at k2 ⊢
    rw [show (a - a') / (1 * 1) = a - a' by constructive_field,
      show 2 * (P + P') / (1 * 1 * 1 * 1) = 2 * (P + P') by constructive_field]
    constructor
    · show (p.s - p'.s) - (a - a') ≤ w + 2 * (P + P')
      constructive_linarith
    · show (a - a') - (p.s - p'.s) ≤ w + 2 * (P + P')
      constructive_linarith

theorem turnTT_eq (co si : Fraction) (h : TT) :
    turnTT co si h = ⟨(co * co - si * si) * h.plus - 2 * co * si * h.cross,
      2 * co * si * h.plus + (co * co - si * si) * h.cross⟩ := by
  simp only [turnTT, turnMat, TT.toMat, Mat2.mul, Mat2.transpose, TT.mk.injEq]
  constructor <;> constructive_ring

/-- G6: the waves move at c exactly; a quarter turn about the direction of travel changes the plus shape (it
becomes minus plus), so the waves aren't purely scalar; and a half turn leaves the plus shape as it is, where a
pure vector wave's shapes would all be reversed. -/
theorem g6 : Statement .G6 model := by
  show Goals.G6 consts grav
  refine ⟨show (0 : Fraction) < 1 by decide +kernel, ?_, ?_, ⟨0, 1, ⟨1, 0⟩, ?_, ?_⟩, ⟨⟨1, 0⟩, ?_⟩⟩
  · show -(3 * (1 : Fraction)) ≤ (1 - 1) * fracOfInt (10^15)
    decide +kernel
  · show (1 - 1 : Fraction) * fracOfInt (10^16) ≤ 7 * 1
    decide +kernel
  · show (0 : Fraction) * 0 + 1 * 1 = 1
    decide +kernel
  · show turnTT 0 1 ⟨1, 0⟩ ≠ ⟨1, 0⟩
    exact fun e => absurd (congrArg TT.plus e) (by decide +kernel)
  · show turnTT (-1) 0 ⟨1, 0⟩ ≠ ⟨-1 * 1, -1 * 0⟩
    exact fun e => absurd (congrArg TT.plus e) (by decide +kernel)

/-! ### The local frame: special relativity's algebra at one event of the curved spacetime -/

theorem s₀_pos : (0 : Fraction) < s₀ := by decide +kernel

theorem toLC_ofLC (x : LC Fraction) : toLC (ofLC x) = x := by
  cases x
  simp only [toLC, ofLC, LC.mk.injEq, s₀]
  constructor <;> constructive_field

theorem ofLC_toLC (d : Step) : ofLC (toLC d) = d := by
  cases d
  simp only [toLC, ofLC, Step.mk.injEq, s₀]
  constructor <;> constructive_field

theorem interval_LC (d : Step) : kin.interval d = LC.interval (toLC d) := by
  show -(s₀ * s₀) * (d.dt * d.dt) + d.dr * d.dr / (s₀ * s₀) = -((s₀ * d.dt + d.dr / s₀) * (s₀ * d.dt - d.dr / s₀))
  have h := OrderedFieldFacts.ne_of_gt s₀_pos
  constructive_field

theorem below {v : Vel} (h : kin.speedSq v < consts.c * consts.c) : 0 < v.D :=
  (speedSq_lt_iff v.D v.nonneg).mp h

theorem below_of {D : Fraction} (h0 : 0 ≤ D) (h : 0 < D) : speed D * speed D < 1 * 1 :=
  (speedSq_lt_iff D h0).mpr h

theorem light_of {v : Vel} (h : kin.speedSq v = consts.c * consts.c) : v.D = 0 :=
  (speedSq_eq_iff v.D v.nonneg).mp h

theorem speed_zero_sq : speed (0 : Fraction) * speed 0 = 1 * 1 := by decide +kernel

/-- L1: in the local frame light has one speed, slower speeds exist, composing keeps light at light and slow below
it, and two boosts by D = 2 compose to D = 4, faster than either (3/5 and 3/5 make 15/17). -/
theorem l1 : Statement .L1 model := by
  show Goals.L1 consts kin
  refine ⟨show (0 : Fraction) < 1 by decide +kernel, ⟨⟨0, by decide +kernel⟩, speed_zero_sq⟩, ⟨⟨2, by decide +kernel⟩, ?_, ?_⟩, ?_, ?_,
    ⟨⟨2, by decide +kernel⟩, ⟨2, by decide +kernel⟩, ?_, ?_, ?_, ?_⟩⟩
  · show (0 : Fraction) < speed 2 * speed 2; decide +kernel
  · exact below_of (by decide +kernel) (by decide +kernel)
  · intro u v _ hv
    have hv0 := light_of hv
    show speed (u.D * v.D) * speed (u.D * v.D) = 1 * 1
    rw [hv0, OrderedFieldFacts.mul_zero]; exact speed_zero_sq
  · intro u v hu hv
    exact below_of (OrderedFieldFacts.mul_nonneg u.nonneg v.nonneg) (OrderedFieldFacts.mul_pos (below hu) (below hv))
  · exact below_of (by decide +kernel) (by decide +kernel)
  · exact below_of (by decide +kernel) (by decide +kernel)
  · show speed 2 * speed 2 < speed (2 * 2) * speed (2 * 2); decide +kernel
  · show speed 2 * speed 2 < speed (2 * 2) * speed (2 * 2); decide +kernel

/-- L2: the interval is the metric at the event, distance² − c²·time² in the static frame, and a boost below light
keeps it, so light's path stays light's path; the boost by 1/D undoes the boost by D; a boost
keeps the forward light cone; a tick backward is not allowed; and a boost by D = 2 moves the tick (1, 0). -/
theorem l2 : Statement .L2 model := by
  show Goals.L2 consts kin
  refine ⟨show (0 : Fraction) < 1 by decide +kernel, Goals.L2_light_of_interval (fun d => ?_) ?_, ?_, ?_,
    fun _ _ _ => rfl, ⟨⟨-1, 0⟩, ?_⟩, ⟨⟨2, by decide +kernel⟩, ⟨1, 0⟩, ?_, ?_, ?_⟩⟩
  · show -(s₀ * s₀) * (d.dt * d.dt) + d.dr * d.dr / (s₀ * s₀) = d.dr * d.dr / (s₀ * s₀) - 1 * 1 * (s₀ * d.dt * (s₀ * d.dt))
    have h := OrderedFieldFacts.ne_of_gt s₀_pos
    constructive_field
  · intro (v : Vel) (d : Step) hv
    have e1 := interval_LC (ofLC (LC.boost v.D (toLC d)))
    have e2 := interval_LC d
    rw [toLC_ofLC] at e1
    show kin.interval (ofLC (LC.boost v.D (toLC d))) = kin.interval d
    rw [e1, e2]
    exact LC.boost_interval v.D (OrderedFieldFacts.ne_of_gt (below hv)) _
  · intro (v : Vel) hv
    have hD := below hv
    have hi := OrderedFieldFacts.one_div_pos hD
    refine ⟨⟨1 / v.D, OrderedFieldFacts.le_of_lt hi⟩, below_of (OrderedFieldFacts.le_of_lt hi) hi, fun (d : Step) => ?_,
      fun (h : Step) => ?_⟩
    · show ofLC (LC.boost (1 / v.D) (toLC (ofLC (LC.boost v.D (toLC d))))) = d
      rw [toLC_ofLC, LC.boost_inv v.D (OrderedFieldFacts.ne_of_gt hD), ofLC_toLC]
    · show ofLC (LC.boost (1 / v.D) (toLC (ofLC (LC.boost v.D (toLC h))))) = h
      rw [toLC_ofLC, LC.boost_inv v.D (OrderedFieldFacts.ne_of_gt hD), ofLC_toLC]
  · intro (v : Vel) (h : Step) hv hh
    show LC.forward (toLC (ofLC (LC.boost v.D (toLC h))))
    rw [toLC_ofLC]
    exact LC.boost_forward v.D (below hv) _ hh
  · show ¬ LC.forward (toLC ⟨-1, 0⟩)
    intro hf
    have : (0 : Fraction) ≤ s₀ * -1 + 0 / s₀ := hf.1
    revert this; decide +kernel
  · exact below_of (by decide +kernel) (by decide +kernel)
  · show LC.forward (toLC ⟨1, 0⟩)
    exact ⟨by decide +kernel, by decide +kernel⟩
  · intro e
    have := congrArg Step.dt e
    revert this
    decide +kernel

theorem tol_nn : (0 : Fraction) ≤ 5 * (1 * 1) / fracOfInt (10^9) := fracLe _ _ (by decide +kernel)

/-- L5: D = 7/5 is a clock at 0.324c; a clock moving below light ticks at a positive rate r with r²c² = c² − v²
exactly; and r is what boosts give: a tick of the static clock at the event, boosted, lasts 1/r times as long. -/
theorem l5 : Statement .L5 model := by
  refine (Agreement.L5_iff (α := Fraction) consts kin).mpr ?_
  refine ⟨show (0 : Fraction) < 1 by decide +kernel, ⟨⟨7 / 5, by decide +kernel⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fracLe _ _ (by decide +kernel)
  · exact fracLe _ _ (by decide +kernel)
  · intro v hv
    exact rate_pos v.D (below hv)
  · intro v _ _
    exact Near.of_eq (show rate v.D * rate v.D * (1 * 1) = 1 * 1 - speed v.D * speed v.D by
      rw [rate_sq]; constructive_ring) tol_nn
  · intro (v : Vel) (d : Step) hv hd
    have hD := below hv
    have hdr : d.dr = 0 := by
      have h' : d.dr * d.dr / (s₀ * s₀) = (0 : Fraction) := hd
      have e : d.dr * d.dr = d.dr * d.dr / (s₀ * s₀) * (s₀ * s₀) :=
        (OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.mul_pos s₀_pos s₀_pos))).symm
      rw [h', OrderedFieldFacts.zero_mul] at e
      rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero e with h | h <;> exact h
    show s₀ * (ofLC (LC.boost v.D (toLC d))).dt * rate v.D = s₀ * d.dt
    have hden := OrderedFieldFacts.ne_of_gt (den_pos v.D)
    have hD0 := OrderedFieldFacts.ne_of_gt hD
    have hs0 := OrderedFieldFacts.ne_of_gt s₀_pos
    simp only [ofLC, LC.boost, toLC, hdr, rate]
    constructive_field

/-- L7: a body at rest that gives off energy E as two equal flashes in opposite directions is left at rest with
mass M − E (c = 1), so the mass it loses times c² is E exactly. -/
theorem l7 : Statement .L7 model := by
  show Goals.L7 consts emission
  refine ⟨show (0 : Fraction) < 1 by decide +kernel, ⟨⟨2, 1⟩, show (0 : Fraction) < 1 by decide +kernel⟩, fun pr _ => ?_⟩
  have e : (pr.E - (pr.M - pr.left.E) * (1 * 1) : Fraction) = 0 := by
    show pr.E - (pr.M - (pr.M - pr.E / 2 - pr.E / 2)) * (1 * 1) = 0; constructive_field
  have hE : (0 : Fraction) < pr.E := by assumption
  show -(102 * pr.E) ≤ (pr.E - (pr.M - pr.left.E) * (1 * 1)) * fracOfInt (10^8) ∧
    (pr.E - (pr.M - pr.left.E) * (1 * 1)) * fracOfInt (10^8) ≤ 74 * pr.E
  rw [e]
  constructor <;> constructive_arith

open Formula in
/-- 4·GM/(c²·R) radians, in microarcseconds: times 180·3600·10⁶/π. GM is declared in units of 10⁹ m³/s². -/
def bending : Formula :=
  .div (.mul (.mul (.mul (.nat 4) (.mul (.input "GM_sun") (.nat 1000000000))) (.nat 648000)) (.nat 1000000))
    (.mul (.mul (.pow (.input "c") 2) (.input "R_sun")) (.input "pi"))

theorem g3_number : Statement .G3 model := NumGoal.of 1751170 rfl (by decide)

theorem g3_value :
    ∃ x : Fraction, Formula.Eval (inputEnv fractionScalars inputs) bending x ∧ InRange (sc := fractionScalars) "G3" x := by
  refine ⟨_, .over (.mul (.mul (.mul .nat (.mul (.input rfl) .nat)) .nat) .nat)
    (.mul (.mul (.pow (.input rfl)) (.input rfl)) (.input rfl)) ?_, ?_⟩
  · exact fracNe _ _ (by decide +kernel)
  · exact InRange.of (1750750, 1751450) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))

open Formula in
/-- 2·GM/c³ seconds, in picoseconds: times 10¹². The one-way delay of a signal passing the Sun is this
coefficient times the logarithm of a ratio of distances; the 2 is 1 + γ with γ = 1. GM is declared in units of
10⁹ m³/s². -/
def delay : Formula :=
  .div (.mul (.mul (.nat 2) (.mul (.input "GM_sun") (.nat 1000000000))) (.nat 1000000000000))
    (.pow (.input "c") 3)

theorem g11_number : Statement .G11 model := NumGoal.of 9850982 rfl (by decide)

theorem g11_value :
    ∃ x : Fraction, Formula.Eval (inputEnv fractionScalars inputs) delay x ∧ InRange (sc := fractionScalars) "G11" x := by
  refine ⟨_, .over (.mul (.mul .nat (.mul (.input rfl) .nat)) .nat) (.pow (.input rfl)) ?_, ?_⟩
  · exact fracNe _ _ (by decide +kernel)
  · exact InRange.of (9850858, 9851312) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))

open Formula in
/-- Mercury's perihelion advance, in hundredths of an arcsecond per century: 6π·GM/(c²·a·(1 − e²)) radians an orbit,
times 36525/P orbits a Julian century, times 648000/π arcseconds a radian, times 100. The two π cancel. GM is declared
in units of 10⁹ m³/s², a in astronomical units. -/
def perihelion : Formula :=
  .div (.mul (.mul (.mul (.mul (.nat 6) (.mul (.input "GM_sun") (.nat 1000000000))) (.nat 36525)) (.nat 648000)) (.nat 100))
    (.mul (.mul (.mul (.pow (.input "c") 2) (.mul (.input "a_Mercury") (.input "au")))
      (.sub (.nat 1) (.pow (.input "e_Mercury") 2))) (.input "P_Mercury"))

theorem g4_number : Statement .G4 model := NumGoal.of 4298 rfl (by decide)

theorem g4_value :
    ∃ x : Fraction, Formula.Eval (inputEnv fractionScalars inputs) perihelion x ∧ InRange (sc := fractionScalars) "G4" x := by
  refine ⟨_, .over (.mul (.mul (.mul (.mul .nat (.mul (.input rfl) .nat)) .nat) .nat) .nat)
    (.mul (.mul (.mul (.pow (.input rfl)) (.mul (.input rfl) (.input rfl))) (.sub .nat (.pow (.input rfl))))
      (.input rfl)) ?_, ?_⟩
  · exact fracNe _ _ (by decide +kernel)
  · exact InRange.of (4297, 4299) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))

open Formula in
/-- Frame dragging for a gyroscope in a polar orbit of radius a, averaged over the orbit: G·J/(2c²a³) with Earth's
spin J = k·M·R²·ω, in tenths of a milliarcsecond per year: times 31557600 seconds a Julian year and
6480000000/π tenths of a milliarcsecond a radian. GM is declared in units of 10⁹ m³/s², a in km. -/
def frameDragging : Formula :=
  .div (.mul (.mul (.mul (.mul (.mul (.mul (.input "GM_earth") (.nat 1000000000)) (.input "k_earth"))
      (.pow (.input "R_earth") 2)) (.input "omega_earth")) (.nat 31557600)) (.nat 6480000000))
    (.mul (.mul (.mul (.nat 2) (.pow (.input "c") 2)) (.pow (.mul (.input "a_GPB") (.nat 1000)) 3)) (.input "pi"))

theorem g8_number : Statement .G8 model := NumGoal.of 408 rfl (by decide)

theorem g8_value :
    ∃ x : Fraction, Formula.Eval (inputEnv fractionScalars inputs) frameDragging x ∧ InRange (sc := fractionScalars) "G8" x := by
  refine ⟨_, .over (.mul (.mul (.mul (.mul (.mul (.mul (.input rfl) .nat) (.input rfl)) (.pow (.input rfl)))
      (.input rfl)) .nat) .nat)
    (.mul (.mul (.mul .nat (.pow (.input rfl))) (.pow (.mul (.input rfl) .nat))) (.input rfl)) ?_, ?_⟩
  · exact fracNe _ _ (by decide +kernel)
  · exact InRange.of (228, 516) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))

/-! ### The binary pulsar (G10)

The quadrupole formula gives the period change `−(192π/5)·(T☉Mn)^(5/3)·f(e)·x_c(1 − x_c)`, with `n = 2π/P_b`,
`x_c` the companion's share of the total mass `M`, `T☉ = GM☉/c³`, and
`f(e) = (1 + 73e²/24 + 37e⁴/96)/(1 − e²)^(7/2)` (Peters and Mathews 1963). The masses come from two of the
theory's timing formulas: the periastron advance `ω̇ = 3·(T☉Mn)^(2/3)·n/(1 − e²)` gives
`X = (T☉Mn)^(2/3) = ω̇(1 − e²)/(3n)`, and `γ = (e/n)·X·x_c(1 + x_c)` gives `x_c = (√(1 + 4Y) − 1)/2` with
`Y = γn/(eX)`. So `(T☉Mn)^(5/3) = X²·√X`, and the period change needs only the period, the eccentricity, ω̇ and γ:
T☉ cancels. With ω̇ in degrees a Julian year, `ω̇/(3n)` is `ω̇·P_b/1080` in those units.

Three square roots are taken. The rationals have them only at chosen values, so the proof evaluates the formula
at input values within two standard deviations of the declared ones (as `Derived` allows) where `1 − e²`, `X` and
`1 + 4Y` are squares of rationals: the eccentricity off by 1.4 × 10⁻⁹ (σ is 4 × 10⁻⁷), ω̇ by 9 × 10⁻⁸ °/yr
(σ is 4 × 10⁻⁶), γ by 10⁻¹¹ s (σ is 2 × 10⁻⁶ s). The result, −2.4025 × 10⁻¹² s/s, sits inside the measured
window (−2.406 to −2.390) × 10⁻¹². -/

open Formula in
/-- `X = (T☉Mn)^(2/3) = ω̇(1 − e²)·P_b/(3·360)`, with P_b in days turned to seconds and ω̇ in degrees a Julian year. -/
abbrev pulsarX : Formula :=
  .div (.mul (.mul (.mul (.input "omegadot_B1913") (.sub (.nat 1) (.pow (.input "e_B1913") 2))) (.input "Pb_B1913"))
      (.nat 86400))
    (.mul (.nat 1080) (.nat 31557600))

open Formula in
/-- `Y = γn/(eX)`, with `n = 2π/P_b`. -/
abbrev pulsarY : Formula :=
  .div (.mul (.mul (.input "gamma_B1913") (.nat 2)) (.input "pi"))
    (.mul (.mul (.mul (.input "Pb_B1913") (.nat 86400)) (.input "e_B1913")) pulsarX)

open Formula in
/-- The companion's share of the mass, `x_c = (√(1 + 4Y) − 1)/2`. -/
abbrev pulsarXc : Formula := .div (.sub (.sqrt (.add (.nat 1) (.mul (.nat 4) pulsarY))) (.nat 1)) (.nat 2)

open Formula in
/-- Peters and Mathews' `f(e)`. -/
abbrev pulsarF : Formula :=
  .div (.add (.add (.nat 1) (.mul (.div (.nat 73) (.nat 24)) (.pow (.input "e_B1913") 2)))
      (.mul (.div (.nat 37) (.nat 96)) (.pow (.input "e_B1913") 4)))
    (.mul (.pow (.sub (.nat 1) (.pow (.input "e_B1913") 2)) 3) (.sqrt (.sub (.nat 1) (.pow (.input "e_B1913") 2))))

open Formula in
/-- The period change in units of 10⁻¹⁵ s/s: `−(192π/5)·X²·√X·f(e)·x_c(1 − x_c)·10¹⁵`. -/
abbrev pulsarPdot : Formula :=
  .neg (.mul (.mul (.mul (.mul (.mul (.div (.mul (.nat 192) (.input "pi")) (.nat 5)) (.pow pulsarX 2)) (.sqrt pulsarX))
    pulsarF) (.mul pulsarXc (.sub (.nat 1) pulsarXc))) (.nat 1000000000000000))

/-- The input values the proof evaluates at, each within two standard deviations of the declared one. -/
def eB : Fraction := 1726869100000000 / 2798207688853481
def omegadotB : Fraction :=
  1891353146210332339941312533978074638530590749 / 447489684166835361936579537452502136221250000
def gammaB : Fraction :=
  126598072865558221509438304481058654142417794891 / 29475686422078060675576675023437500000000000000000

def pulsarEnv (n : String) : Option fractionScalars.S :=
  if n = "e_B1913" then some eB else if n = "omegadot_B1913" then some omegadotB
  else if n = "gamma_B1913" then some gammaB else inputEnv fractionScalars inputs n

theorem pulsarEnv_within : InputsWithin fractionScalars inputs pulsarEnv := by
  intro n
  by_cases h1 : n = "e_B1913"
  · subst h1
    rw [show inputs.find? (fun i => i.name == "e_B1913") = some iE from rfl]
    exact ⟨eB, rfl, Or.inr ⟨fracLe _ _ (by decide +kernel), fracLe _ _ (by decide +kernel)⟩⟩
  by_cases h2 : n = "omegadot_B1913"
  · subst h2
    rw [show inputs.find? (fun i => i.name == "omegadot_B1913") = some iOmegadot from rfl]
    exact ⟨omegadotB, rfl, Or.inr ⟨fracLe _ _ (by decide +kernel), fracLe _ _ (by decide +kernel)⟩⟩
  by_cases h3 : n = "gamma_B1913"
  · subst h3
    rw [show inputs.find? (fun i => i.name == "gamma_B1913") = some iGamma from rfl]
    exact ⟨gammaB, rfl, Or.inr ⟨fracLe _ _ (by decide +kernel), fracLe _ _ (by decide +kernel)⟩⟩
  have he : pulsarEnv n = inputEnv fractionScalars inputs n := by
    simp [pulsarEnv, h1, h2, h3]
  have := within_declared fractionScalars inputs n
  rw [he]
  exact this

theorem g10_number : Statement .G10 model := NumGoal.of (-2402) rfl (by decide)

theorem g10_value :
    ∃ x : fractionScalars.S, Formula.Eval pulsarEnv pulsarPdot x ∧ InRange (sc := fractionScalars) "G10" x := by
  have hX : Formula.Eval pulsarEnv pulsarX _ :=
    .over (.mul (.mul (.mul (.input rfl) (.sub .nat (.pow (.input rfl)))) (.input rfl)) .nat) (.mul .nat .nat)
      (fracNe _ _ (by decide +kernel))
  have hY : Formula.Eval pulsarEnv pulsarY _ :=
    .over (.mul (.mul (.input rfl) .nat) (.input rfl)) (.mul (.mul (.mul (.input rfl) .nat) (.input rfl)) hX)
      (fracNe _ _ (by decide +kernel))
  have hXc : Formula.Eval pulsarEnv pulsarXc _ :=
    .over (.sub (.sqrt (.add .nat (.mul .nat hY)) (y := (198119073 / 100000000 : Fraction))
      (fracLe _ _ (by decide +kernel)) (fracEq _ _ (by decide +kernel))) .nat) .nat (fracNe _ _ (by decide +kernel))
  have hF : Formula.Eval pulsarEnv pulsarF _ :=
    .over (.add (.add .nat (.mul (.over .nat .nat (fracNe _ _ (by decide +kernel))) (.pow (.input rfl))))
        (.mul (.over .nat .nat (fracNe _ _ (by decide +kernel))) (.pow (.input rfl))))
      (.mul (.pow (.sub .nat (.pow (.input rfl))))
        (.sqrt (.sub .nat (.pow (.input rfl))) (y := (2201792311146519 / 2798207688853481 : Fraction))
          (fracLe _ _ (by decide +kernel)) (fracEq _ _ (by decide +kernel))))
      (fracNe _ _ (by decide +kernel))
  have hP : Formula.Eval pulsarEnv pulsarPdot _ :=
    .neg (.mul (.mul (.mul (.mul (.mul (.over (.mul .nat (.input rfl)) .nat (fracNe _ _ (by decide +kernel)))
      (.pow hX)) (.sqrt hX (y := (3659517 / 2500000000 : Fraction)) (fracLe _ _ (by decide +kernel))
        (fracEq _ _ (by decide +kernel))))
      hF) (.mul hXc (.sub .nat hXc))) .nat)
  exact ⟨_, hP, InRange.of (-2406, -2390) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))⟩

end GR

def generalRelativity : Theory := {
  name := "General relativity (1915)",
  domains := [.gravity, .motion],
  model := GR.model, inputs := GR.inputs,
  met := [⟨.G1, GR.g1⟩, ⟨.G2, GR.g2⟩, ⟨.G3, GR.g3_number⟩, ⟨.G4, GR.g4_number⟩, ⟨.G5, GR.g5⟩, ⟨.G6, GR.g6⟩, ⟨.G8, GR.g8_number⟩, ⟨.G10, GR.g10_number⟩, ⟨.G11, GR.g11_number⟩, ⟨.L1, GR.l1⟩, ⟨.L2, GR.l2⟩, ⟨.L5, GR.l5⟩, ⟨.L7, GR.l7⟩],
  derived := [
    { key := "G3", formula := GR.bending, note := "4GM/(c²R), in microarcseconds", proof := Derived.atDeclared GR.g3_value },
    { key := "G11", formula := GR.delay, note := "2GM/c³, in picoseconds", proof := Derived.atDeclared GR.g11_value },
    { key := "G4", formula := GR.perihelion, note := "6πGM/(c²a(1 − e²)) an orbit, in 0.01″ per century",
      proof := Derived.atDeclared GR.g4_value },
    { key := "G8", formula := GR.frameDragging, note := "GJ/(2c²a³) for a polar orbit, in 0.1 mas/yr",
      proof := Derived.atDeclared GR.g8_value },
    { key := "G10", formula := GR.pulsarPdot,
      note := "quadrupole formula with the masses from ω̇ and γ, in 10⁻¹⁵ s/s; inputs within 2σ where the roots are rational",
      proof := ⟨GR.pulsarEnv, GR.pulsarEnv_within, GR.g10_value⟩ } ],
  about := "Einstein's theory of gravity on its own: curved spacetime, with matter put in by hand and no quanta. Free fall, clocks and gravitational waves outside a round mass, and the local frame at one event, are built from Schwarzschild's metric and proved against the goals; five numbers (light bending, Mercury's perihelion, frame dragging, the radar delay past the Sun and the binary pulsar's period change) are worked out in Lean from declared inputs by its weak-field and quadrupole formulas, which are written in, not yet derived from the field equations. Sources: Einstein (1915, 1916); Misner, Thorne and Wheeler, Gravitation (1973); Wald, General Relativity (1984); Will, Living Reviews in Relativity (2014).",
  answers := [
  { id := "M1", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M2", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M4", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M5", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M6", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M7", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M8", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M9", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M10", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M11", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M12", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M14", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "F1", evidence := .unproven,
    note := "Maxwell's field is added as matter (the Einstein–Maxwell equations); the force itself is not explained.",
    origin := "Reissner (1916); Wald, General Relativity (1984)" },
  { id := "F2", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "F3", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "F4", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "F5", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "F6", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "G1", evidence := .proved, proofs := [``GR.g1, ``GR.accel_from_metric, ``RealityCheck.RoundMass.fall_is_half_the_slope],
    built := "the acceleration is worked out in Lean from Schwarzschild's metric through the geodesic equation (Christoffel symbols from the metric's slopes, on the sheet's own fractions and without choice); the metric, the theory's solution for one mass, and the geodesic postulate are taken as given",
    note := "A body falls along a geodesic of Schwarzschild's metric, and the geodesic equation has nothing in it about what the body is made of: its radial acceleration is −r_s/(2r²) for every makeup. The acceleration is worked out in Lean from the metric's components: with f = 1 − r_s/r, g_tt = −f and g_rr = 1/f, it is minus half the slope of f, however fast the body moves; the metric and the geodesic equation are taken as given. That free bodies follow geodesics is the theory's starting postulate, so this is close to the postulate itself.",
    origin := "Einstein (1907, 1915); Schwarzschild (1916); Will, Living Reviews in Relativity (2014)" },
  { id := "G2", evidence := .proved, proofs := [``GR.g2, ``GR.pull_from_metric, ``RealityCheck.RoundMass.fall],
    built := "the pull is the body's free-fall acceleration from the geodesic equation in Schwarzschild's metric, worked out in Lean; the metric and the geodesic postulate are taken as given, and G is a measured input",
    note := "The pull of m₁ on m₂ is m₂ times its free-fall acceleration toward m₁, which the geodesic equation gives as m₁/r² (G = c = 1) in the body's own time and the areal radius: Newton's law exactly, worked out in Lean from Schwarzschild's metric. That is the test-body limit; G2's band is chosen (distances 1 to 10¹⁵ r_s, masses 10⁻²¹r² to 10⁻¹⁸r²) so that Gm/(c²r) stays below 2 × 10⁻³, where the corrections for two comparable masses are far below the goal's 1%. G is a measured input.",
    origin := "Einstein (1915); Misner, Thorne and Wheeler, Gravitation (1973), ch. 25" },
  { id := "G3", evidence := .proved, value := some 1751170, proofs := [``GR.g3_value],
    note := "1.7512 arcseconds at the limb, twice Newton's value: 4GM/(c²R) worked out in Lean from the Sun's GM and radius, c and π, and proved to lie in the measured window. The formula is the theory's weak-field result, written in, not yet derived in Lean from the field equations.",
    origin := "Einstein (1915); Dyson, Eddington and Davidson (1920)" },
  { id := "G4", evidence := .proved, value := some 4298, proofs := [``GR.g4_value],
    note := "42.98 arcseconds a century: 6πGM/(c²a(1 − e²)) an orbit, worked out in Lean from the Sun's GM, c and Mercury's semi-major axis, eccentricity and period, and proved to lie in the measured window. The formula is the theory's weak-field result for a bound orbit, written in, not yet derived in Lean from the geodesic equation.",
    origin := "Einstein (1915)" },
  { id := "G5", evidence := .proved, proofs := [``GR.g5, ``GR.clock_from_metric, ``RealityCheck.RoundMass.rate_unique],
    built := "clock rates are √(1 − r_s/r), worked out in Lean from Schwarzschild's metric (taken as given) without taking a root, with the potential −GM/r at the same places",
    note := "A clock held at radius r runs at √(1 − r_s/r) against one far away, from the metric. Places are named by that rate s, at the radii r_s/(1 − s²) where it is exactly s (proved in Lean from the metric: s is the only rate not below zero whose square is 1 − r_s/r), and the potential there is −GM/r = −(1 − s²)/2; the difference of two rates is the difference of the potentials over c², to second order with K = 2. One central mass, places along a radius.",
    origin := "Einstein (1911); Schwarzschild (1916); Pound and Rebka (1960)" },
  { id := "G6", evidence := .proved, proofs := [``GR.g6, ``GR.turnTT_eq, ``GR.wave_speed_from_equation, ``RealityCheck.WaveEquation.plane_solves_iff],
    note := "Small ripples of the metric obey the wave equation with speed c, and a plane wave solves it exactly when it moves at c (proved in Lean on the sheet's own fractions, for any shape that bends); in the transverse traceless gauge a wave is a symmetric traceless 2 × 2 matrix across its direction, so two shapes, plus and cross, and a turn acts on it as a tensor, R·h·Rᵀ, worked out by multiplying matrices: it turns plus and cross by twice the angle. Taken as given: that the linearized vacuum field equations are the wave equation in the Lorenz gauge, and the transverse traceless gauge.",
    origin := "Einstein (1916, 1918); Misner, Thorne and Wheeler, Gravitation (1973), ch. 35" },
  { id := "G7", evidence := .partly,
    note := "The Schwarzschild and Kerr solutions; Hawking's area theorem; numerical relativity matches merger signals. The shadow's size, 6√3·GM/(c²D), comes to about 53 µas with the stellar-orbit mass and distance, inside the window; it is not yet worked out in Lean from declared inputs.",
    origin := "Schwarzschild (1916); Kerr (1963); Hawking (1971)" },
  { id := "G8", evidence := .proved, value := some 408, proofs := [``GR.g8_value],
    note := "40.8 milliarcseconds a year: frame dragging GJ/(2c²a³) for a polar orbit averaged over it, with Earth's spin J from its moment of inertia and rotation rate, worked out in Lean from declared inputs and proved to lie in the measured window. The formula (Schiff's, from the Lense–Thirring field) is written in, not derived in Lean; the mission's own 39.2 mas/yr includes details this formula leaves out.",
    origin := "Lense and Thirring (1918); Schiff (1960); Everitt et al. (2011)" },
  { id := "G9", evidence := .ruledOut,
    note := "With only the visible mass, it predicts speeds that fall off far out; matching the curve needs unseen matter put in.",
    origin := "Begeman (1989)" },
  { id := "G10", evidence := .proved, value := some (-2402), proofs := [``GR.g10_value, ``GR.pulsarEnv_within],
    note := "The period change −2.4025 × 10⁻¹² worked out in Lean from the pulsar's own period, eccentricity, periastron advance and γ, with no measured period change put in: the two masses come from GR's formulas for ω̇ and γ and go into the quadrupole formula's energy loss. Those three formulas and Peters and Mathews' f(e) are written in, not derived from the field equations here (that needs radiation reaction). The rationals have the three square roots only at chosen values, so it is evaluated at inputs within 2σ of the declared ones, as the derived-number rule allows (eccentricity off by 1.4 × 10⁻⁹, ω̇ by 9 × 10⁻⁸ °/yr, γ by 10⁻¹¹ s).",
    origin := "Einstein (1918); Peters and Mathews (1963); Damour and Deruelle (1986) for ω̇ and γ; Weisberg and Huang (2016)" },
  { id := "G11", evidence := .proved, value := some 9850982, proofs := [``GR.g11_value],
    note := "9.851 microseconds: the delay coefficient 2GM/c³, worked out in Lean from the Sun's GM and c and proved to lie in the measured window. The 2 is the theory's weak-field result (γ = 1: curved space adds as much delay as slowed clocks), written in, not yet derived in Lean from the field equations.",
    origin := "Shapiro (1964); Bertotti, Iess and Tortora (2003)" },
  { id := "G13", evidence := .notYet,
    note := "No quanta in the theory, so it gives a neutron no wave and no phase. The g in the measured shift is its weak-field limit." },
  { id := "G14", evidence := .notYet,
    note := "No quanta in the theory: a body on a geodesic can bounce to any height." },
  { id := "L1", evidence := .proved, proofs := [``GR.l1],
    note := "Locally, yes: at an event of Schwarzschild's spacetime (where a static clock runs at 4/5), in the static observer's frame the metric is special relativity's interval, and velocities there compose by multiplying Doppler factors (the shared Lorentz kit's algebra). Proved for that local frame; curvature enters only at second order in the size of a step, which the goal doesn't probe.",
    origin := "Einstein (1905, 1915)" },
  { id := "L2", evidence := .proved, proofs := [``GR.l2, ``GR.interval_LC],
    note := "Local Lorentz invariance at one event: the interval is the metric there, −f dt² + dr²/f, which is distance² − c²·time² in the static observer's frame, and boosts in that frame keep it, keep the forward light cone and are undone by the opposite boost. Proved in Lean for that local frame, on one line (no rotations).",
    origin := "Misner, Thorne and Wheeler, Gravitation (1973)" },
  { id := "L3", evidence := .forcedFit,
    note := "A four-dimensional spacetime of signature (3, 1) is assumed." },
  { id := "L4", evidence := .partly,
    note := "Signals stay inside light cones, but some exact solutions have closed timelike curves, and only an added condition (chronology protection) rules them out.",
    origin := "Gödel (1949); Hawking (1992)" },
  { id := "L5", evidence := .proved, proofs := [``GR.l5],
    note := "In the local frame at one event a clock moving at v ticks at √(1 − v²/c²) of a static one there, exactly, and that is what a boost does to one of its ticks. Proved in Lean for that frame; the slowing by height (G5) is separate and multiplies with it.",
    origin := "Misner, Thorne and Wheeler, Gravitation (1973)" },
  { id := "L7", evidence := .proved, proofs := [``GR.l7, ``GR.Process.left_at_rest],
    built := "the masses and the energy given off are read off four-momenta that are conserved in a local frame, the theory's own starting point; thin, since that reading is E = mc² itself",
    note := "Energy and momentum are conserved in a local frame (the stress tensor has no divergence), so a body at rest that gives off energy E as two equal flashes in opposite directions is left at rest with four-momentum (M − E, 0), and its mass drops by E/c² exactly. Proved in Lean for those pieces; it is thin, since the masses are read off the four-momentum, which is the content of E = mc².",
    origin := "Einstein (1905); Misner, Thorne and Wheeler, Gravitation (1973), ch. 5" },
  { id := "Q1", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q2", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q3", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q5", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q6", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q7", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q8", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q9", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q10", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q11", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q12", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "T2", evidence := .partly,
    note := "A black hole's horizon area never shrinks, which behaves like an entropy; ordinary entropy is outside the theory.",
    origin := "Hawking (1971); Bekenstein (1973)" },
  { id := "T3", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "T4", evidence := .partly,
    note := "Initial data fix the evolution both ways where the solution stays regular, but singularities cut it off.",
    origin := "Choquet-Bruhat (1952); Penrose (1965)" },
  { id := "T5", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "C1", evidence := .partly,
    note := "Energy is conserved locally (the stress tensor has no divergence), and in total for an isolated system; in an expanding universe no total energy is defined.",
    origin := "Arnowitt, Deser and Misner (1962); Noether (1918)" },
  { id := "C2", evidence := .partly,
    note := "Conserved locally, and in total for an isolated system.",
    origin := "Arnowitt, Deser and Misner (1962)" },
  { id := "C3", evidence := .partly,
    note := "Conserved locally, and in total for an isolated system.",
    origin := "Arnowitt, Deser and Misner (1962)" },
  { id := "C4", evidence := .unproven,
    note := "Comes from Maxwell's equations, added as matter." },
  { id := "K1", evidence := .established,
    note := "Friedmann's and Lemaître's expanding solutions; the rate is measured, not predicted. Not in Lean here: with matter in it the scale factor grows as a power of time like t^(2/3), which the rationals lack, and this sheet's numbers are still the rationals (the run takes models on Mathlib's reals since Dec 7, 2026, as the ΛCDM sheet does; moving this sheet over is what stands in the way). Outside this sheet's domains either way.",
    origin := "Friedmann (1922); Lemaître (1927)" },
  { id := "K2", evidence := .forcedFit,
    note := "Possible with a cosmological constant chosen to match.",
    origin := "Einstein (1917); Riess et al. (1998)" },
  { id := "K3", evidence := .unproven,
    note := "The expansion is its own; the hot gas and its blackbody light need thermal and atomic physics from outside.",
    origin := "Alpher and Herman (1948)" },
  { id := "K4", evidence := .unproven,
    note := "Sets the expansion rate; the nuclear reactions come from outside.",
    origin := "Alpher, Bethe and Gamow (1948)" },
  { id := "K5", evidence := .partly,
    note := "Small ripples in pressureless matter grow in step with the scale factor; the starting ripples and the dark matter are put in.",
    origin := "Lifshitz (1946)" },
  { id := "K6", evidence := .forcedFit,
    note := "Flatness is a choice of starting conditions." },
  { id := "K7", evidence := .unproven,
    note := "Radiation in an expanding universe cools as 1 + z, which is this theory's redshift; the afterglow itself and its temperature today come from outside. Worked out in Lean on the ΛCDM sheet, not here.",
    origin := "Tolman (1934)" },
  { id := "N1", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "N2", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "N3", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "N4", evidence := .input,
    note := "G is a measured input." },
  { id := "N5", evidence := .forcedFit,
    note := "The cosmological constant is a free number in the field equations.",
    origin := "Einstein (1917)" },
  { id := "N6", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." }
] }

end Theories
