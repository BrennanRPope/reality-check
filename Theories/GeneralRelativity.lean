import RealityCheck.Basic
import RealityCheck.Derive
import RealityCheck.Lorentz
import RealityCheckCalculus.Schwarzschild
import RealityCheckCalculus.Waves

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
  and the local frame at one event, built from Schwarzschild's metric. Where the theory's expression has a square
  root or a derivative, the calculus layer (`RealityCheckCalculus.Schwarzschild`, `RealityCheckCalculus.Waves`)
  works it out over Mathlib's reals from the metric, and this sheet proves its rational pieces are those
  expressions. Taken as given: the metric solves the vacuum field equations, the geodesic equation, and the
  linearized field equations being the wave equation. The flat-spacetime targets hold only locally, and the sheet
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
non-spinning mass (the Sun, say). Everything below is a rational number; where the theory's own expression has a
square root or a derivative, the calculus kits work it out over the reals from the metric and the sheet proves that
its rational piece is that expression (`accel_from_metric`, `clock_from_metric`).

**Free fall (G1, G2).** A body released at radius `r` follows a geodesic of Schwarzschild's metric. Its radial
acceleration in its own time is `−r_s/(2r²)` (`RealityCheck.Schwarzschild.radialAccel_eq`, from the Christoffel
symbols of `g_tt = −f`, `g_rr = 1/f`), and nothing in the geodesic equation knows what the body is made of. The pull
of a mass `m₁` on a body of mass `m₂` is `m₂` times that acceleration toward `m₁`, whose `r_s` is `2m₁`: `m₂·m₁/r²`
exactly, in this time and this (areal) radius. That is the test-body limit; for two comparable masses the
corrections are of order `Gm/(c²r)`, which the band chosen for G2 keeps below 2 × 10⁻³.

**Clocks (G5).** A clock held at radius `r` runs at `√(1 − r_s/r)` against coordinate time, from `dτ² = f dt²` on
its worldline. A place is named by that rate `s`, with `0 ≤ s ≤ 1`: it is the radius `r_s/(1 − s²)`, where the
rate is exactly `s` (`RealityCheck.Schwarzschild.sqrt_f_place`), and `s = 1` is far away. These radii come as close
as you like to any radius outside the horizon. The Newtonian potential there, `−GM/r`, is `−(1 − s²)/2`.

**Waves (G6).** Small ripples of the metric obey the wave equation with speed c (the linearized vacuum equations in
the Lorenz gauge, taken as given), and a plane wave solves it exactly when it moves at c
(`RealityCheck.Waves.plane_solves_iff`). In the transverse traceless gauge a wave moving along z is a symmetric,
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

open RealityCheck.Lorentz

/-- The Schwarzschild radius of the central mass: the unit of length. -/
def rs : Rat := 1

/-- c = 1. General relativity has no ħ and no Boltzmann constant (0 here, so nothing that needs them passes by
accident); the year isn't used by any goal this sheet claims. -/
def consts : Constants ratScalars := { c := 1, hbar := 0, kB := 0, year := 0 }

/-- What a test body is made of (the makeups the torsion balances and MICROSCOPE compared). -/
inductive Makeup where
  | beryllium | titanium | aluminium | platinum
  deriving DecidableEq

/-- A start: released from rest at radius `r`, outside the horizon. -/
structure Start where
  r : Rat
  outside : rs < r

/-- A body's radial acceleration in its own time, from the geodesic equation: `−r_s/(2r²)`, whatever the body. -/
def accel (_ : Makeup) (st : Start) : Rat := -(rs / (2 * (st.r * st.r)))

/-- The pull of `m₁` on `m₂` a distance `r` apart: `m₂` times its free-fall acceleration toward `m₁`, whose
Schwarzschild radius is `2m₁` (G = c = 1). -/
def pull (m₁ m₂ r : Rat) : Rat := m₂ * ((2 * m₁) / (2 * (r * r)))

/-- A place, named by the rate `s` of a clock held there: the radius `r_s/(1 − s²)`, or far away at `s = 1`. -/
structure Place where
  s : Rat
  nonneg : 0 ≤ s
  le_one : s ≤ 1

/-- The Newtonian potential `−GM/r` at a place: `−(1 − s²)/2`. -/
def potential (p : Place) : Rat := -(1 - p.s * p.s) / 2

/-- A 2 × 2 matrix. -/
structure Mat2 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def Mat2.mul (x y : Mat2) : Mat2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def Mat2.transpose (x : Mat2) : Mat2 := ⟨x.a, x.c, x.b, x.d⟩

/-- A gravitational wave's shape across its direction of travel, in the transverse traceless gauge: the
symmetric traceless matrix `[[plus, cross], [cross, −plus]]`. -/
structure TT where
  plus : Rat
  cross : Rat

def TT.toMat (h : TT) : Mat2 := ⟨h.plus, h.cross, h.cross, -h.plus⟩

/-- The turn by the angle with cosine `co` and sine `si` about the direction of travel. -/
def turnMat (co si : Rat) : Mat2 := ⟨co, -si, si, co⟩

/-- A turn acts on the wave as a tensor, `h ↦ R·h·Rᵀ`; the result is again symmetric and traceless, and this reads
its two entries off. -/
def turnTT (co si : Rat) (h : TT) : TT :=
  let m := ((turnMat co si).mul h.toMat).mul (turnMat co si).transpose
  ⟨m.a, m.b⟩

def grav : Gravity ratScalars where
  Body := Makeup
  Start := Start
  accel := accel
  pull := pull
  Place := Place
  potential := potential
  clockRate p := p.s
  waveSpeed := 1
  Mode := TT
  madd h k := ⟨h.plus + k.plus, h.cross + k.cross⟩
  msmul (r : Rat) h := ⟨r * h.plus, r * h.cross⟩
  turnMode := turnTT

/-! ### The local frame at one event -/

/-- A coordinate step at the event. -/
structure Step where
  dt : Rat
  dr : Rat

/-- The rate of a static clock at the event, `√f` (f = 16/25 at `r = 25 r_s/9`). -/
def s₀ : Rat := 4 / 5

/-- A step in the static observer's light-cone coordinates. -/
def toLC (d : Step) : LC := ⟨s₀ * d.dt + d.dr / s₀, s₀ * d.dt - d.dr / s₀⟩

/-- And back. -/
def ofLC (x : LC) : Step := ⟨(x.u + x.w) / (2 * s₀), s₀ * (x.u - x.w) / 2⟩

/-- A velocity in the local frame, named by its Doppler factor D ≥ 0. -/
structure Vel where
  D : Rat
  nonneg : 0 ≤ D

def kin : Kinematics ratScalars where
  Vel := Vel
  add u v := ⟨u.D * v.D, Rat.mul_nonneg u.nonneg v.nonneg⟩
  speedSq v := speed v.D * speed v.D
  clockRate v := rate v.D
  Disp := Step
  dadd d e := ⟨d.dt + e.dt, d.dr + e.dr⟩
  smul (r : Rat) d := ⟨r * d.dt, r * d.dr⟩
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
  E : Rat
  p : Rat

/-- A body of mass `M` at rest gives off energy `E` as two equal flashes in opposite directions. -/
structure Process where
  M : Rat
  E : Rat

/-- What is left after the flashes: the four-momentum before, less the two flashes', each of energy E/2 and
momentum ±E/2 (energy and momentum are conserved in the local frame). -/
def Process.left (pr : Process) : FourMom := ⟨pr.M - pr.E / 2 - pr.E / 2, 0 - pr.E / 2 + pr.E / 2⟩

/-- The rest of the body is left at rest (its momentum is 0), so its mass is its four-momentum's length, which is
its energy part. -/
theorem Process.left_at_rest (pr : Process) : pr.left.p = 0 := by simp [Process.left]

def emission : Emission ratScalars where
  Process := Process
  massBefore pr := pr.M
  massAfter pr := pr.left.E
  energyOut pr := pr.E

def model : Model :=
  { consts := some consts, grav := some grav, kin := some kin, emission := some emission,
    predict := fun k => if k = "G3" then some 1751170 else if k = "G11" then some 9850982
      else if k = "G4" then some 4298 else if k = "G8" then some 408
      else if k = "G10" then some (-2402) else none }

/-! ### The rational pieces are the metric's own expressions -/

/-- The model's acceleration is the geodesic equation's, for any body moving along the radius with a unit
four-velocity (at rest: `ṙ = 0`). -/
theorem accel_from_metric (b : Makeup) (st : Start) {tdot rdot : ℝ}
    (hnorm : -(Schwarzschild.f (rs : ℝ) (st.r : ℝ)) * tdot ^ 2 + rdot ^ 2 / Schwarzschild.f (rs : ℝ) (st.r : ℝ) = -1) :
    Schwarzschild.radialAccel (rs : ℝ) (st.r : ℝ) tdot rdot = ((accel b st : ℚ) : ℝ) := by
  have h1 : (1 : ℝ) < st.r := by exact_mod_cast st.outside
  have hr : (0 : ℝ) < st.r := by linarith
  have hf : 0 < Schwarzschild.f (rs : ℝ) (st.r : ℝ) := by
    unfold Schwarzschild.f
    have : (rs : ℝ) / st.r < 1 := by rw [div_lt_one hr]; simpa [rs] using h1
    linarith
  rw [Schwarzschild.radialAccel_eq hr hf hnorm]
  simp [accel, rs]
  ring

/-- The model's clock rate at a place nearer than far away is `√(1 − r_s/r)` at its radius `r_s/(1 − s²)`, and its
potential is `−GM/r` there. -/
theorem clock_from_metric (p : Place) (h : p.s < 1) :
    Real.sqrt (Schwarzschild.f (rs : ℝ) ((rs : ℝ) / (1 - (p.s : ℝ) ^ 2))) = (p.s : ℝ) ∧
    -((rs : ℝ) / 2) / ((rs : ℝ) / (1 - (p.s : ℝ) ^ 2)) = ((potential p : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) ≤ p.s := by exact_mod_cast p.nonneg
  have h1 : (p.s : ℝ) < 1 := by exact_mod_cast h
  have hrs : (0 : ℝ) < rs := by simp [rs]
  refine ⟨Schwarzschild.sqrt_f_place hrs h0 h1, ?_⟩
  rw [Schwarzschild.potential_place hrs (by nlinarith)]
  simp [potential]
  ring

/-! ### The goals -/

/-- G1: four makeups; a body released at r = 2 falls; and the acceleration doesn't depend on the body. -/
theorem g1 : Statement .G1 model := by
  show Goals.G1 grav
  refine ⟨⟨Makeup.beryllium, Makeup.titanium, fun h => by cases h⟩, ⟨Makeup.titanium, ⟨2, by decide⟩, ?_⟩, ?_⟩
  · show accel Makeup.titanium ⟨2, _⟩ ≠ (0 : Rat)
    decide +kernel
  · intro b₁ b₂ st
    show (accel b₁ st - accel b₂ st) * (accel b₁ st - accel b₂ st) * ratOfInt (10^30)
      ≤ 49 * (accel b₁ st * accel b₁ st)
    have e : accel b₁ st = accel b₂ st := rfl
    rw [e, sub_self]
    nlinarith [sq_nonneg (accel b₂ st)]

/-- G2: with G = 1, on distances from 1 to 10¹⁵ (in units of r_s) and masses between 10⁻²¹·r² and 10⁻¹⁸·r²
(so `2m/r ≤ 2 × 10⁻³` throughout), the pull is m₁m₂/r² exactly. -/
theorem g2 : Statement .G2 model := by
  show Goals.G2 grav
  refine ⟨(1 : Rat), (1 / ratOfInt (10^21) : Rat), (1 / ratOfInt (10^18) : Rat), (1 : Rat), ratOfInt (10^15),
    show (0 : Rat) < 1 by norm_num,
    ?_, ratLe _ _ (by decide +kernel), show (0 : Rat) < 1 by norm_num, ratLe _ _ (by decide +kernel),
    fun (m₁ m₂ r : Rat) hr _ h1 _ h2 _ => ?_⟩
  · show (0 : Rat) < 1 / ratOfInt (10^21)
    have : ratOfInt (10^21) = 10^21 := by decide +kernel
    rw [this]; norm_num
  · have hr1 : (1 : Rat) ≤ r := hr
    have hA : 1 / ratOfInt (10^21) = (1 / 10^21 : Rat) := by decide +kernel
    have h1' : (1 / 10^21 : Rat) * r * r ≤ m₁ := by rw [← hA]; exact h1
    have h2' : (1 / 10^21 : Rat) * r * r ≤ m₂ := by rw [← hA]; exact h2
    have hr0 : r * r ≠ 0 := by positivity
    have hm1 : 0 < m₁ := lt_of_lt_of_le (by positivity) h1'
    have hm2 : 0 < m₂ := lt_of_lt_of_le (by positivity) h2'
    show Near (sc := ratScalars) (pull m₁ m₂ r * (r * r) : Rat) (1 * m₁ * m₂ : Rat) (1 * m₁ * m₂ / 100 : Rat)
    have e : pull m₁ m₂ r * (r * r) = 1 * m₁ * m₂ := by
      unfold pull; field_simp
    rw [e]
    have : (0 : Rat) ≤ 1 * m₁ * m₂ / 100 := by positivity
    exact ⟨show (1 * m₁ * m₂ - 1 * m₁ * m₂ : Rat) ≤ 1 * m₁ * m₂ / 100 by linarith,
      show (1 * m₁ * m₂ - 1 * m₁ * m₂ : Rat) ≤ 1 * m₁ * m₂ / 100 by linarith⟩

/-- G5: c = 1; far away the potential is 0; places come with a potential as weak as you like; and with K = 2 the
difference of two clocks' rates is the difference of the potentials, up to the second-order allowance: a clock at
rate `s` sits at potential `a = −(1 − s²)/2`, and `s − (1 + a) = −(1 − s)²/2`, which is at most `2a²` in size. -/
theorem g5 : Statement .G5 model := by
  show Goals.G5 consts grav
  refine ⟨show (0 : Rat) < 1 by norm_num, ⟨⟨1, by norm_num, le_refl _⟩, ?_⟩, ?_, ⟨(2 : Rat), ?_⟩⟩
  · show potential ⟨1, _, _⟩ = (0 : Rat)
    simp [potential]
  · intro (ε : Rat) hε
    have hε' : (0 : Rat) < ε := hε
    set t : Rat := min ε 1 / 2 with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 / 2 := by have := min_le_right ε 1; linarith
    have htε : t ≤ ε / 2 := by have := min_le_left ε 1; linarith
    refine ⟨⟨1 - t, by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · show potential ⟨1 - t, _, _⟩ ≠ (0 : Rat)
      simp only [potential]
      intro h
      nlinarith
    · show -ε ≤ potential ⟨1 - t, _, _⟩
      simp only [potential]
      nlinarith
    · show potential ⟨1 - t, _, _⟩ ≤ ε
      simp only [potential]
      nlinarith
  · intro (p : Place) (p' : Place) (d : Rat) hd hd0
    have h6 : ratOfInt (10^6) = (10^6 : Rat) := by decide +kernel
    have key : ∀ q : Place, |q.s - 1 - potential q| ≤ 2 * (potential q * potential q) := by
      intro q
      have h0 := q.nonneg
      have h1 := q.le_one
      have e : q.s - 1 - potential q = -((1 - q.s) * (1 - q.s)) / 2 := by simp [potential]; ring
      have e2 : 2 * (potential q * potential q) = (1 - q.s) * (1 - q.s) * ((1 + q.s) * (1 + q.s)) / 2 := by
        simp [potential]; ring
      rw [e, e2, abs_le]
      constructor <;> nlinarith [mul_nonneg (mul_self_nonneg (1 - q.s)) (mul_nonneg h0 h0),
        mul_nonneg (mul_self_nonneg (1 - q.s)) h0]
    have hd0' : (0 : Rat) ≤ d := hd0
    show Near (sc := ratScalars) (p.s - p'.s : Rat) ((potential p - potential p') / (1 * 1) : Rat)
      (52 * d / (ratOfInt (10^6) * (1 * 1)) + 2 * (potential p * potential p + potential p' * potential p') / (1 * 1 * 1 * 1) : Rat)
    rw [h6]
    have k1 := abs_le.mp (key p)
    have k2 := abs_le.mp (key p')
    have hdd : (0 : Rat) ≤ 52 * d / (10^6 * (1 * 1)) := by positivity
    have e1 : (p.s - p'.s - (potential p - potential p') / (1 * 1) : Rat)
        = (p.s - 1 - potential p) - (p'.s - 1 - potential p') := by ring
    have e2 : ((potential p - potential p') / (1 * 1) - (p.s - p'.s) : Rat)
        = (p'.s - 1 - potential p') - (p.s - 1 - potential p) := by ring
    have e3 : (2 * (potential p * potential p + potential p' * potential p') / (1 * 1 * 1 * 1) : Rat)
        = 2 * (potential p * potential p) + 2 * (potential p' * potential p') := by ring
    refine ⟨?_, ?_⟩
    · show (p.s - p'.s - (potential p - potential p') / (1 * 1) : Rat) ≤
        (52 * d / (10^6 * (1 * 1)) + 2 * (potential p * potential p + potential p' * potential p') / (1 * 1 * 1 * 1) : Rat)
      rw [e1, e3]; linarith [k1.2, k2.1]
    · show ((potential p - potential p') / (1 * 1) - (p.s - p'.s) : Rat) ≤
        (52 * d / (10^6 * (1 * 1)) + 2 * (potential p * potential p + potential p' * potential p') / (1 * 1 * 1 * 1) : Rat)
      rw [e2, e3]; linarith [k1.1, k2.2]

theorem turnTT_eq (co si : Rat) (h : TT) :
    turnTT co si h = ⟨(co * co - si * si) * h.plus - 2 * co * si * h.cross,
      2 * co * si * h.plus + (co * co - si * si) * h.cross⟩ := by
  simp only [turnTT, turnMat, TT.toMat, Mat2.mul, Mat2.transpose, TT.mk.injEq]
  constructor <;> ring

/-- G6: the waves move at c exactly; the plus and cross shapes give every shape exactly one way; and a turn about
the direction of travel, acting as a tensor, adds and scales and turns plus and cross by twice its angle. -/
theorem g6 : Statement .G6 model := by
  show Goals.G6 consts grav
  refine ⟨show (0 : Rat) < 1 by norm_num, ?_, ?_, ⟨⟨1, 0⟩, ⟨0, 1⟩, ?_, ?_, ?_⟩⟩
  · show -(3 * (1 : Rat)) ≤ (1 - 1) * ratOfInt (10^15)
    have : ratOfInt (10^15) = (10^15 : Rat) := by decide +kernel
    rw [this]; norm_num
  · show (1 - 1 : Rat) * ratOfInt (10^16) ≤ 7 * 1
    have : ratOfInt (10^16) = (10^16 : Rat) := by decide +kernel
    rw [this]; norm_num
  · intro (w : TT)
    refine ⟨w.plus, w.cross, ?_⟩
    show (⟨w.plus * 1 + w.cross * 0, w.plus * 0 + w.cross * 1⟩ : TT) = w
    cases w; simp
  · intro (a : Rat) (b : Rat) (a' : Rat) (b' : Rat) h
    have h' : (⟨a * 1 + b * 0, a * 0 + b * 1⟩ : TT) = ⟨a' * 1 + b' * 0, a' * 0 + b' * 1⟩ := h
    simp only [TT.mk.injEq, mul_one, mul_zero, add_zero, zero_add] at h'
    exact ⟨h'.1, h'.2⟩
  · intro (co : Rat) (si : Rat) _
    refine ⟨fun (w w' : TT) => ?_, fun (r : Rat) (w : TT) => ?_, ?_, ?_⟩
    · show turnTT co si ⟨w.plus + w'.plus, w.cross + w'.cross⟩
        = ⟨(turnTT co si w).plus + (turnTT co si w').plus, (turnTT co si w).cross + (turnTT co si w').cross⟩
      rw [turnTT_eq, turnTT_eq, turnTT_eq]; simp only [TT.mk.injEq]; constructor <;> ring
    · show turnTT co si ⟨r * w.plus, r * w.cross⟩ = ⟨r * (turnTT co si w).plus, r * (turnTT co si w).cross⟩
      rw [turnTT_eq, turnTT_eq]; simp only [TT.mk.injEq]; constructor <;> ring
    · show turnTT co si ⟨1, 0⟩
        = ⟨(co * co - si * si) * 1 + 2 * co * si * 0, (co * co - si * si) * 0 + 2 * co * si * 1⟩
      rw [turnTT_eq]; simp only [TT.mk.injEq]; constructor <;> ring
    · show turnTT co si ⟨0, 1⟩
        = ⟨-(2 * co * si) * 1 + (co * co - si * si) * 0, -(2 * co * si) * 0 + (co * co - si * si) * 1⟩
      rw [turnTT_eq]; simp only [TT.mk.injEq]; constructor <;> ring

/-! ### The local frame: special relativity's algebra at one event of the curved spacetime -/

theorem s₀_pos : (0 : Rat) < s₀ := by norm_num [s₀]

theorem toLC_ofLC (x : LC) : toLC (ofLC x) = x := by
  cases x
  simp only [toLC, ofLC, LC.mk.injEq, s₀]
  constructor <;> ring

theorem ofLC_toLC (d : Step) : ofLC (toLC d) = d := by
  cases d
  simp only [toLC, ofLC, Step.mk.injEq, s₀]
  constructor <;> ring

theorem interval_LC (d : Step) : kin.interval d = LC.interval (toLC d) := by
  show -(s₀ * s₀) * (d.dt * d.dt) + d.dr * d.dr / (s₀ * s₀) = -((s₀ * d.dt + d.dr / s₀) * (s₀ * d.dt - d.dr / s₀))
  simp only [s₀]; ring

theorem mag_eq_abs (x : Rat) : mag x = |x| := by
  unfold mag; split <;> [rw [abs_of_neg (by assumption)]; rw [abs_of_nonneg (by linarith)]]

theorem speed_nn (D : Rat) : 0 ≤ speed D := mag_nn _

theorem below {v : Vel} (h : kin.speedSq v < consts.c * consts.c) : 0 < v.D := by
  have h' : speed v.D * speed v.D < 1 * 1 := h
  have := speed_nn v.D
  exact (below_iff v.D v.nonneg).mp (by nlinarith)

theorem below_of {D : Rat} (h0 : 0 ≤ D) (h : 0 < D) : speed D * speed D < 1 * 1 := by
  have h1 := (below_iff D h0).mpr h
  have := speed_nn D
  nlinarith

theorem light_of {v : Vel} (h : kin.speedSq v = consts.c * consts.c) : v.D = 0 := by
  have h' : speed v.D * speed v.D = 1 * 1 := h
  have := speed_nn v.D
  have : speed v.D = 1 := by nlinarith
  exact (light_iff_zero v.D v.nonneg).mp this

theorem speed_zero_sq : speed 0 * speed 0 = 1 * 1 := by decide +kernel

/-- L1: in the local frame light has one speed, slower speeds exist, composing keeps light at light and slow below
it, and two boosts by D = 2 compose to D = 4, faster than either (3/5 and 3/5 make 15/17). -/
theorem l1 : Statement .L1 model := by
  show Goals.L1 consts kin
  refine ⟨show (0 : Rat) < 1 by norm_num, ⟨⟨0, le_refl _⟩, speed_zero_sq⟩, ⟨⟨2, by norm_num⟩, ?_, ?_⟩, ?_, ?_,
    ⟨⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ?_, ?_, ?_, ?_⟩⟩
  · show (0 : Rat) < speed 2 * speed 2; decide +kernel
  · exact below_of (by norm_num) (by norm_num)
  · intro u v _ hv
    have hv0 := light_of hv
    show speed (u.D * v.D) * speed (u.D * v.D) = 1 * 1
    rw [hv0, mul_zero]; exact speed_zero_sq
  · intro u v hu hv
    exact below_of (mul_nonneg u.nonneg v.nonneg) (mul_pos (below hu) (below hv))
  · exact below_of (by norm_num) (by norm_num)
  · exact below_of (by norm_num) (by norm_num)
  · show speed 2 * speed 2 < speed (2 * 2) * speed (2 * 2); decide +kernel
  · show speed 2 * speed 2 < speed (2 * 2) * speed (2 * 2); decide +kernel

/-- L2: the interval is the metric at the event, distance² − c²·time² in the static frame, and a boost below light
keeps it; the boost by D = 2 changes the time of one tick (1, 0); the boost by 1/D undoes the boost by D; a boost
keeps the forward light cone; a tick backward is not allowed; and a boost by D = 2 moves the tick (1, 0). -/
theorem l2 : Statement .L2 model := by
  show Goals.L2 consts kin
  refine ⟨show (0 : Rat) < 1 by norm_num, fun d => ?_, ?_, ⟨⟨2, by norm_num⟩, ⟨1, 0⟩, ?_, ?_⟩, ?_, ?_,
    fun _ _ _ => rfl, ⟨⟨-1, 0⟩, ?_⟩, ⟨⟨2, by norm_num⟩, ⟨1, 0⟩, ?_, ?_, ?_⟩⟩
  · show -(s₀ * s₀) * (d.dt * d.dt) + d.dr * d.dr / (s₀ * s₀) = d.dr * d.dr / (s₀ * s₀) - 1 * 1 * (s₀ * d.dt * (s₀ * d.dt))
    ring
  · intro (v : Vel) (d : Step) hv
    have e1 := interval_LC (ofLC (LC.boost v.D (toLC d)))
    have e2 := interval_LC d
    rw [toLC_ofLC] at e1
    show kin.interval (ofLC (LC.boost v.D (toLC d))) = kin.interval d
    rw [e1, e2]
    exact LC.boost_interval v.D (below hv).ne' _
  · exact below_of (by norm_num) (by norm_num)
  · show s₀ * (ofLC (LC.boost 2 (toLC ⟨1, 0⟩))).dt ≠ s₀ * 1
    decide +kernel
  · intro (v : Vel) hv
    have hD := below hv
    refine ⟨⟨1 / v.D, by positivity⟩, below_of (by positivity) (by positivity), fun (d : Step) => ?_,
      fun (h : Step) => ?_⟩
    · show ofLC (LC.boost (1 / v.D) (toLC (ofLC (LC.boost v.D (toLC d))))) = d
      rw [toLC_ofLC, LC.boost_inv v.D hD.ne', ofLC_toLC]
    · show ofLC (LC.boost (1 / v.D) (toLC (ofLC (LC.boost v.D (toLC h))))) = h
      rw [toLC_ofLC, LC.boost_inv v.D hD.ne', ofLC_toLC]
  · intro (v : Vel) (h : Step) hv hh
    show LC.forward (toLC (ofLC (LC.boost v.D (toLC h))))
    rw [toLC_ofLC]
    exact LC.boost_forward v.D (below hv) _ hh
  · show ¬ LC.forward (toLC ⟨-1, 0⟩)
    intro hf
    have : (0 : Rat) ≤ s₀ * -1 + 0 / s₀ := hf.1
    simp [s₀] at this
    linarith
  · exact below_of (by norm_num) (by norm_num)
  · show LC.forward (toLC ⟨1, 0⟩)
    refine ⟨?_, ?_⟩ <;> simp [toLC, s₀] <;> norm_num
  · intro e
    have := congrArg Step.dt e
    revert this
    decide +kernel

theorem tol_nn : (0 : Rat) ≤ 5 * (1 * 1) / ratOfInt (10^9) := ratLe _ _ (by decide +kernel)

/-- L5: D = 7/5 is a clock at 0.324c; a clock moving below light ticks at a positive rate r with r²c² = c² − v²
exactly; and r is what boosts give: a tick of the static clock at the event, boosted, lasts 1/r times as long. -/
theorem l5 : Statement .L5 model := by
  show Goals.L5 consts kin
  refine ⟨show (0 : Rat) < 1 by norm_num, ⟨⟨7 / 5, by norm_num⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ratLe _ _ (by decide +kernel)
  · exact ratLe _ _ (by decide +kernel)
  · intro v hv
    exact rate_pos v.D (below hv)
  · intro v _ _
    have e : rate v.D * rate v.D * (1 * 1) = 1 * 1 - speed v.D * speed v.D := by rw [rate_sq]; ring
    show Near (sc := ratScalars) (rate v.D * rate v.D * (1 * 1) : Rat) (1 * 1 - speed v.D * speed v.D : Rat)
      (5 * (1 * 1) / ratOfInt (10^9) : Rat)
    rw [e]
    have := tol_nn
    exact ⟨show (1 * 1 - speed v.D * speed v.D - (1 * 1 - speed v.D * speed v.D) : Rat) ≤ 5 * (1 * 1) / ratOfInt (10^9)
        by linarith,
      show (1 * 1 - speed v.D * speed v.D - (1 * 1 - speed v.D * speed v.D) : Rat) ≤ 5 * (1 * 1) / ratOfInt (10^9)
        by linarith⟩
  · intro (v : Vel) (d : Step) hv hd
    have hD := below hv
    have hdr : d.dr = 0 := by
      have h' : d.dr * d.dr / (s₀ * s₀) = (0 : Rat) := hd
      have : d.dr * d.dr = 0 := by
        rcases div_eq_zero_iff.mp h' with h | h
        · exact h
        · simp [s₀] at h
      exact mul_self_eq_zero.mp this
    show s₀ * (ofLC (LC.boost v.D (toLC d))).dt * rate v.D = s₀ * d.dt
    have hden : 0 < v.D * v.D + 1 := by positivity
    simp only [ofLC, LC.boost, toLC, hdr, rate, s₀]
    field_simp
    ring

/-- L7: a body at rest that gives off energy E as two equal flashes in opposite directions is left at rest with
mass M − E (c = 1), so the mass it loses times c² is E exactly. -/
theorem l7 : Statement .L7 model := by
  show Goals.L7 consts emission
  refine ⟨show (0 : Rat) < 1 by norm_num, ⟨⟨2, 1⟩, show (0 : Rat) < 1 by norm_num⟩, fun pr _ => ?_⟩
  have e : (pr.E - (pr.M - pr.left.E) * (1 * 1) : Rat) = 0 := by simp [Process.left]; ring
  have h8 : ratOfInt (10^8) = (10^8 : Rat) := by decide +kernel
  have hE : (0 : Rat) < pr.E := by assumption
  show -(102 * pr.E) ≤ (pr.E - (pr.M - pr.left.E) * (1 * 1)) * ratOfInt (10^8) ∧
    (pr.E - (pr.M - pr.left.E) * (1 * 1)) * ratOfInt (10^8) ≤ 74 * pr.E
  rw [e]
  constructor <;> linarith

open Formula in
/-- 4·GM/(c²·R) radians, in microarcseconds: times 180·3600·10⁶/π. GM is declared in units of 10⁹ m³/s². -/
def bending : Formula :=
  .div (.mul (.mul (.mul (.nat 4) (.mul (.input "GM_sun") (.nat 1000000000))) (.nat 648000)) (.nat 1000000))
    (.mul (.mul (.pow (.input "c") 2) (.input "R_sun")) (.input "pi"))

theorem g3_number : Statement .G3 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]

theorem g3_value :
    ∃ x : Rat, Formula.Eval (inputEnv ratScalars inputs) bending x ∧ InRange (sc := ratScalars) "G3" x := by
  refine ⟨_, .div (.mul (.mul (.mul .nat (.mul (.input rfl) .nat)) .nat) .nat)
    (.mul (.mul (.pow (.input rfl)) (.input rfl)) (.input rfl)) ?_, ?_⟩
  · exact ratNe _ _ (by decide +kernel)
  · exact InRange.of (1750750, 1751450) (by decide) (ratLe _ _ (by decide +kernel)) (ratLe _ _ (by decide +kernel))

open Formula in
/-- 2·GM/c³ seconds, in picoseconds: times 10¹². The one-way delay of a signal passing the Sun is this
coefficient times the logarithm of a ratio of distances; the 2 is 1 + γ with γ = 1. GM is declared in units of
10⁹ m³/s². -/
def delay : Formula :=
  .div (.mul (.mul (.nat 2) (.mul (.input "GM_sun") (.nat 1000000000))) (.nat 1000000000000))
    (.pow (.input "c") 3)

theorem g11_number : Statement .G11 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]

theorem g11_value :
    ∃ x : Rat, Formula.Eval (inputEnv ratScalars inputs) delay x ∧ InRange (sc := ratScalars) "G11" x := by
  refine ⟨_, .div (.mul (.mul .nat (.mul (.input rfl) .nat)) .nat) (.pow (.input rfl)) ?_, ?_⟩
  · exact ratNe _ _ (by decide +kernel)
  · exact InRange.of (9850858, 9851312) (by decide) (ratLe _ _ (by decide +kernel)) (ratLe _ _ (by decide +kernel))

open Formula in
/-- Mercury's perihelion advance, in hundredths of an arcsecond per century: 6π·GM/(c²·a·(1 − e²)) radians an orbit,
times 36525/P orbits a Julian century, times 648000/π arcseconds a radian, times 100. The two π cancel. GM is declared
in units of 10⁹ m³/s², a in astronomical units. -/
def perihelion : Formula :=
  .div (.mul (.mul (.mul (.mul (.nat 6) (.mul (.input "GM_sun") (.nat 1000000000))) (.nat 36525)) (.nat 648000)) (.nat 100))
    (.mul (.mul (.mul (.pow (.input "c") 2) (.mul (.input "a_Mercury") (.input "au")))
      (.sub (.nat 1) (.pow (.input "e_Mercury") 2))) (.input "P_Mercury"))

theorem g4_number : Statement .G4 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]

theorem g4_value :
    ∃ x : Rat, Formula.Eval (inputEnv ratScalars inputs) perihelion x ∧ InRange (sc := ratScalars) "G4" x := by
  refine ⟨_, .div (.mul (.mul (.mul (.mul .nat (.mul (.input rfl) .nat)) .nat) .nat) .nat)
    (.mul (.mul (.mul (.pow (.input rfl)) (.mul (.input rfl) (.input rfl))) (.sub .nat (.pow (.input rfl))))
      (.input rfl)) ?_, ?_⟩
  · exact ratNe _ _ (by decide +kernel)
  · exact InRange.of (4297, 4299) (by decide) (ratLe _ _ (by decide +kernel)) (ratLe _ _ (by decide +kernel))

open Formula in
/-- Frame dragging for a gyroscope in a polar orbit of radius a, averaged over the orbit: G·J/(2c²a³) with Earth's
spin J = k·M·R²·ω, in tenths of a milliarcsecond per year: times 31557600 seconds a Julian year and
6480000000/π tenths of a milliarcsecond a radian. GM is declared in units of 10⁹ m³/s², a in km. -/
def frameDragging : Formula :=
  .div (.mul (.mul (.mul (.mul (.mul (.mul (.input "GM_earth") (.nat 1000000000)) (.input "k_earth"))
      (.pow (.input "R_earth") 2)) (.input "omega_earth")) (.nat 31557600)) (.nat 6480000000))
    (.mul (.mul (.mul (.nat 2) (.pow (.input "c") 2)) (.pow (.mul (.input "a_GPB") (.nat 1000)) 3)) (.input "pi"))

theorem g8_number : Statement .G8 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]

theorem g8_value :
    ∃ x : Rat, Formula.Eval (inputEnv ratScalars inputs) frameDragging x ∧ InRange (sc := ratScalars) "G8" x := by
  refine ⟨_, .div (.mul (.mul (.mul (.mul (.mul (.mul (.input rfl) .nat) (.input rfl)) (.pow (.input rfl)))
      (.input rfl)) .nat) .nat)
    (.mul (.mul (.mul .nat (.pow (.input rfl))) (.pow (.mul (.input rfl) .nat))) (.input rfl)) ?_, ?_⟩
  · exact ratNe _ _ (by decide +kernel)
  · exact InRange.of (228, 516) (by decide) (ratLe _ _ (by decide +kernel)) (ratLe _ _ (by decide +kernel))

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
def eB : Rat := 1726869100000000 / 2798207688853481
def omegadotB : Rat :=
  1891353146210332339941312533978074638530590749 / 447489684166835361936579537452502136221250000
def gammaB : Rat :=
  126598072865558221509438304481058654142417794891 / 29475686422078060675576675023437500000000000000000

def pulsarEnv (n : String) : Option ratScalars.S :=
  if n = "e_B1913" then some eB else if n = "omegadot_B1913" then some omegadotB
  else if n = "gamma_B1913" then some gammaB else inputEnv ratScalars inputs n

/-- An equation between two worked-out rationals, checked by computing it (for the square roots). -/
theorem ratEq (a b : Rat) (h : decide (a = b) = true) : @Eq ratScalars.S a b :=
  (of_decide_eq_true h : @Eq Rat a b)

theorem pulsarEnv_within : InputsWithin ratScalars inputs pulsarEnv := by
  intro n
  by_cases h1 : n = "e_B1913"
  · subst h1
    rw [show inputs.find? (fun i => i.name == "e_B1913") = some iE from rfl]
    exact ⟨eB, rfl, Or.inr ⟨ratLe _ _ (by decide +kernel), ratLe _ _ (by decide +kernel)⟩⟩
  by_cases h2 : n = "omegadot_B1913"
  · subst h2
    rw [show inputs.find? (fun i => i.name == "omegadot_B1913") = some iOmegadot from rfl]
    exact ⟨omegadotB, rfl, Or.inr ⟨ratLe _ _ (by decide +kernel), ratLe _ _ (by decide +kernel)⟩⟩
  by_cases h3 : n = "gamma_B1913"
  · subst h3
    rw [show inputs.find? (fun i => i.name == "gamma_B1913") = some iGamma from rfl]
    exact ⟨gammaB, rfl, Or.inr ⟨ratLe _ _ (by decide +kernel), ratLe _ _ (by decide +kernel)⟩⟩
  have he : pulsarEnv n = inputEnv ratScalars inputs n := by
    simp [pulsarEnv, h1, h2, h3]
  have := within_declared ratScalars inputs n
  rw [he]
  exact this

theorem g10_number : Statement .G10 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]

theorem g10_value :
    ∃ x : ratScalars.S, Formula.Eval pulsarEnv pulsarPdot x ∧ InRange (sc := ratScalars) "G10" x := by
  have hX : Formula.Eval pulsarEnv pulsarX _ :=
    .div (.mul (.mul (.mul (.input rfl) (.sub .nat (.pow (.input rfl)))) (.input rfl)) .nat) (.mul .nat .nat)
      (ratNe _ _ (by decide +kernel))
  have hY : Formula.Eval pulsarEnv pulsarY _ :=
    .div (.mul (.mul (.input rfl) .nat) (.input rfl)) (.mul (.mul (.mul (.input rfl) .nat) (.input rfl)) hX)
      (ratNe _ _ (by decide +kernel))
  have hXc : Formula.Eval pulsarEnv pulsarXc _ :=
    .div (.sub (.sqrt (.add .nat (.mul .nat hY)) (y := (198119073 / 100000000 : Rat))
      (ratLe _ _ (by decide +kernel)) (ratEq _ _ (by decide +kernel))) .nat) .nat (ratNe _ _ (by decide +kernel))
  have hF : Formula.Eval pulsarEnv pulsarF _ :=
    .div (.add (.add .nat (.mul (.div .nat .nat (ratNe _ _ (by decide +kernel))) (.pow (.input rfl))))
        (.mul (.div .nat .nat (ratNe _ _ (by decide +kernel))) (.pow (.input rfl))))
      (.mul (.pow (.sub .nat (.pow (.input rfl))))
        (.sqrt (.sub .nat (.pow (.input rfl))) (y := (2201792311146519 / 2798207688853481 : Rat))
          (ratLe _ _ (by decide +kernel)) (ratEq _ _ (by decide +kernel))))
      (ratNe _ _ (by decide +kernel))
  have hP : Formula.Eval pulsarEnv pulsarPdot _ :=
    .neg (.mul (.mul (.mul (.mul (.mul (.div (.mul .nat (.input rfl)) .nat (ratNe _ _ (by decide +kernel)))
      (.pow hX)) (.sqrt hX (y := (3659517 / 2500000000 : Rat)) (ratLe _ _ (by decide +kernel))
        (ratEq _ _ (by decide +kernel))))
      hF) (.mul hXc (.sub .nat hXc))) .nat)
  exact ⟨_, hP, InRange.of (-2406, -2390) (by decide) (ratLe _ _ (by decide +kernel)) (ratLe _ _ (by decide +kernel))⟩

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
  about := "Einstein's theory of gravity on its own: curved spacetime, with matter put in by hand and no quanta. Free fall, clocks and gravitational waves outside a round mass, and the local frame at one event, are built from Schwarzschild's metric with Mathlib's calculus and proved against the goals; five numbers (light bending, Mercury's perihelion, frame dragging, the radar delay past the Sun and the binary pulsar's period change) are worked out in Lean from declared inputs by its weak-field and quadrupole formulas, which are written in, not yet derived from the field equations. Sources: Einstein (1915, 1916); Misner, Thorne and Wheeler, Gravitation (1973); Wald, General Relativity (1984); Will, Living Reviews in Relativity (2014).",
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
  { id := "G1", evidence := .proved, proofs := [``GR.g1, ``GR.accel_from_metric, ``RealityCheck.Schwarzschild.radialAccel_eq],
    built := "the acceleration is worked out in Lean from Schwarzschild's metric through the geodesic equation (Christoffel symbols from the metric's derivatives); the metric, the theory's solution for one mass, and the geodesic postulate are taken as given",
    note := "A body falls along a geodesic of Schwarzschild's metric, and the geodesic equation has nothing in it about what the body is made of: its radial acceleration is −r_s/(2r²) for every makeup. The acceleration is worked out in Lean from the metric's components (Christoffel symbols from Mathlib derivatives of g_tt = −f and g_rr = 1/f); the metric and the geodesic equation are taken as given. That free bodies follow geodesics is the theory's starting postulate, so this is close to the postulate itself.",
    origin := "Einstein (1907, 1915); Schwarzschild (1916); Will, Living Reviews in Relativity (2014)" },
  { id := "G2", evidence := .proved, proofs := [``GR.g2, ``GR.accel_from_metric, ``RealityCheck.Schwarzschild.radialAccel_eq],
    built := "the pull is the body's free-fall acceleration from the geodesic equation in Schwarzschild's metric, worked out in Lean; the metric and the geodesic postulate are taken as given, and G is a measured input",
    note := "The pull of m₁ on m₂ is m₂ times its free-fall acceleration toward m₁, which the geodesic equation gives as m₁/r² (G = c = 1) in the body's own time and the areal radius: Newton's law exactly, worked out in Lean from Schwarzschild's metric. That is the test-body limit; G2's band is chosen (distances 1 to 10¹⁵ r_s, masses 10⁻²¹r² to 10⁻¹⁸r²) so that Gm/(c²r) stays below 2 × 10⁻³, where the corrections for two comparable masses are far below the goal's 1%. G is a measured input.",
    origin := "Einstein (1915); Misner, Thorne and Wheeler, Gravitation (1973), ch. 25" },
  { id := "G3", evidence := .proved, value := some 1751170, proofs := [``GR.g3_value],
    note := "1.7512 arcseconds at the limb, twice Newton's value: 4GM/(c²R) worked out in Lean from the Sun's GM and radius, c and π, and proved to lie in the measured window. The formula is the theory's weak-field result, written in, not yet derived in Lean from the field equations.",
    origin := "Einstein (1915); Dyson, Eddington and Davidson (1920)" },
  { id := "G4", evidence := .proved, value := some 4298, proofs := [``GR.g4_value],
    note := "42.98 arcseconds a century: 6πGM/(c²a(1 − e²)) an orbit, worked out in Lean from the Sun's GM, c and Mercury's semi-major axis, eccentricity and period, and proved to lie in the measured window. The formula is the theory's weak-field result for a bound orbit, written in, not yet derived in Lean from the geodesic equation.",
    origin := "Einstein (1915)" },
  { id := "G5", evidence := .proved, proofs := [``GR.g5, ``GR.clock_from_metric, ``RealityCheck.Schwarzschild.sqrt_f_place],
    built := "clock rates are √(1 − r_s/r), worked out in Lean from Schwarzschild's metric (taken as given), with the potential −GM/r at the same places",
    note := "A clock held at radius r runs at √(1 − r_s/r) against one far away, from the metric. Places are named by that rate s, at the radii r_s/(1 − s²) where it is exactly s (proved in Lean from the metric with Mathlib's square root), and the potential there is −GM/r = −(1 − s²)/2; the difference of two rates is the difference of the potentials over c², to second order with K = 2. One central mass, places along a radius.",
    origin := "Einstein (1911); Schwarzschild (1916); Pound and Rebka (1960)" },
  { id := "G6", evidence := .proved, proofs := [``GR.g6, ``GR.turnTT_eq, ``RealityCheck.Waves.plane_solves_iff],
    note := "Small ripples of the metric obey the wave equation with speed c, and a plane wave solves it exactly when it moves at c (proved in Lean with Mathlib derivatives); in the transverse traceless gauge a wave is a symmetric traceless 2 × 2 matrix across its direction, so two shapes, plus and cross, and a turn acts on it as a tensor, R·h·Rᵀ, worked out by multiplying matrices: it turns plus and cross by twice the angle. Taken as given: that the linearized vacuum field equations are the wave equation in the Lorenz gauge, and the transverse traceless gauge.",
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
