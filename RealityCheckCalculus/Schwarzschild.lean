import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import RealityCheckCalculus.Reals

/-!
# Calculus kit: clocks and weight outside a round mass (Schwarzschild's metric)

Outside a round, non-spinning mass `M`, general relativity's vacuum solution (Schwarzschild 1916) has the time
part `f(r) = 1 − r_s/r` with `r_s = 2GM/c²`. Two things can be read off `f` with one-variable calculus:

- a clock held at radius `r` runs at the rate `√f(r)` against one far away; written with the Newtonian potential
  `φ = −GM/r` that is `√(1 + 2φ/c²)`, which is `1 + φ/c²` up to second order in `φ/c²` (`rate_first_order`);
- the push needed to hold a unit mass still at `r` is `c²·f′(r)/(2√f(r)) = GM/(r²·√(1 − r_s/r))`
  (`hold_eq`), which is Newton's `GM/r²` at long range (`hold_newton_limit`).

What is taken as given, not proved here: that Schwarzschild's metric solves Einstein's vacuum equations, that a
clock's rate is `√(g_tt)/c`, and that the push on a static body is `c²·f′/(2√f)` (its four-acceleration). The
calculus from there on is proved. It hands over no model and meets no target.
-/

namespace RealityCheck.Schwarzschild

open Real

/-- The rate of a clock at a place where the potential over c² is `a` (so `a = φ/c² = −GM/(rc²)`, `a ≥ −1/2`
outside the horizon), against a clock far away. -/
noncomputable def rate (a : ℝ) : ℝ := sqrt (1 + 2 * a)

theorem rate_zero : rate 0 = 1 := by simp [rate]

/-- To first order the rate is `1 + a`; the error is at most `2a²`. -/
theorem rate_first_order {a : ℝ} (ha : -(1/2) ≤ a) : |rate a - (1 + a)| ≤ 2 * a ^ 2 := by
  unfold rate
  set s := sqrt (1 + 2 * a) with hs
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hsq : s * s = 1 + 2 * a := mul_self_sqrt (by linarith)
  have hle : s ≤ 1 + a := by
    have : s ≤ sqrt ((1 + a) ^ 2) := sqrt_le_sqrt (by nlinarith [sq_nonneg a])
    rwa [sqrt_sq (by linarith)] at this
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg a, mul_nonneg (sub_nonneg.mpr hle) hs0]
  · nlinarith [sq_nonneg a]

/-- The difference of two clock rates is the difference of the potentials (over c²), up to second order. -/
theorem rate_diff {a b : ℝ} (ha : -(1/2) ≤ a) (hb : -(1/2) ≤ b) :
    |(rate a - rate b) - (a - b)| ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h₁ := abs_le.mp (rate_first_order ha)
  have h₂ := abs_le.mp (rate_first_order hb)
  rw [abs_le]; constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The time part of the metric, `f(r) = 1 − r_s/r`. -/
noncomputable def f (rs r : ℝ) : ℝ := 1 - rs / r

/-- Its slope: `f′(r) = r_s/r²`. -/
theorem f_hasDerivAt (rs : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (f rs) (rs / r ^ 2) r := by
  have h : HasDerivAt (fun y : ℝ => 1 - rs * y⁻¹) (0 - rs * -(r ^ 2)⁻¹) r :=
    HasDerivAt.sub (hasDerivAt_const r (1 : ℝ)) ((hasDerivAt_inv hr).const_mul rs)
  have e : f rs = fun y : ℝ => 1 - rs * y⁻¹ := by funext y; simp [f, div_eq_mul_inv]
  rw [e]
  exact h.congr_deriv (by ring)

/-- The push per unit mass needed to hold a body still at radius `r`: `c²·f′(r)/(2√f(r))`, with `f′` the
derivative of the metric's time part. -/
noncomputable def hold (c rs r : ℝ) : ℝ := c ^ 2 * deriv (f rs) r / (2 * sqrt (f rs r))

/-- Worked out: `GM/(r²·√(1 − r_s/r))`, where `GM = c²·r_s/2`. -/
theorem hold_eq (c rs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    hold c rs r = (c ^ 2 * rs / 2) / (r ^ 2 * sqrt (1 - rs / r)) := by
  unfold hold
  rw [(f_hasDerivAt rs hr).deriv]
  simp only [f]
  by_cases h : sqrt (1 - rs / r) = 0
  · simp [h]
  · field_simp

/-- At long range the push is Newton's `GM/r²`: for any tolerance `ε`, beyond some radius `hold·r²` is within
`ε·GM` of `GM`. -/
theorem hold_newton_limit {c rs : ℝ} (hrs : 0 < rs) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ r, R ≤ r →
      |hold c rs r * r ^ 2 - c ^ 2 * rs / 2| ≤ ε * (c ^ 2 * rs / 2) := by
  refine ⟨max (2 * rs) (2 * rs / ε), lt_max_of_lt_left (by linarith), fun r hr => ?_⟩
  have hr1 : 2 * rs ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : 2 * rs / ε ≤ r := le_trans (le_max_right _ _) hr
  have hrpos : 0 < r := by linarith
  have hx : rs / r ≤ 1 / 2 := by rw [div_le_iff₀ hrpos]; linarith
  have hx0 : 0 < rs / r := div_pos hrs hrpos
  have hxε : 2 * (rs / r) ≤ ε := by
    rw [div_le_iff₀ hε] at hr2
    rw [← mul_div_assoc, div_le_iff₀ hrpos]; linarith
  set x := rs / r with hxdef
  set s := sqrt (1 - x) with hs
  have hs0 : 0 < s := sqrt_pos.mpr (by linarith)
  have hsq : s * s = 1 - x := mul_self_sqrt (by linarith)
  have hs1 : s ≤ 1 := by
    have : s ≤ sqrt 1 := sqrt_le_sqrt (by linarith)
    simpa using this
  have hsx : 1 - x ≤ s := by nlinarith
  rw [hold_eq c rs hrpos.ne']
  have key : (c ^ 2 * rs / 2) / (r ^ 2 * s) * r ^ 2 = (c ^ 2 * rs / 2) / s := by
    field_simp
  rw [key]
  have hGM : 0 ≤ c ^ 2 * rs / 2 := by positivity
  have h1 : 1 ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith
  have h2 : 1 / s ≤ 1 + ε := by
    rw [div_le_iff₀ hs0]
    nlinarith
  have e : (c ^ 2 * rs / 2) / s - c ^ 2 * rs / 2 = (c ^ 2 * rs / 2) * (1 / s - 1) := by ring
  rw [e, abs_of_nonneg (mul_nonneg hGM (by linarith))]
  nlinarith


/-! ## Free fall and static clocks, from the metric's components

In units with c = 1 the metric outside the mass is `ds² = −f dt² + dr²/f + r² dΩ²`, so `g_tt = −f` and
`g_rr = 1/f`. For motion along a radius in this static, diagonal metric the geodesic equation's radial part is
`r̈ = −Γ^r_tt ṫ² − Γ^r_rr ṙ²` (dots are derivatives in the body's own time τ), with the Christoffel symbols
`Γ^r_tt = −½ g^{rr} ∂_r g_tt` and `Γ^r_rr = ½ g^{rr} ∂_r g_rr`. Below, the symbols are computed from the metric's
components with Mathlib's derivatives, and the radial acceleration of any body moving along a radius comes out as
`−r_s/(2r²)`: Newton's `−GM/r²` in this time and this radius, with no trace of what the body is made of
(`radialAccel_eq`). Taken as given: the metric, and the geodesic equation with the standard formula for its
symbols specialised to a static diagonal metric. The algebra and the derivatives are proved.

A clock held at radius `r` runs at `√f(r)` against coordinate time (from `dτ² = f dt²` on its worldline). At the
radii `r = r_s/(1 − s²)`, for `0 ≤ s < 1`, that rate is the rational number `s` (`sqrt_f_place`), and the
Newtonian potential there, `−GM/r = −(r_s/2)/r`, is `−(1 − s²)/2` (`potential_place`). These radii come as close as
you like to any radius outside the horizon, so a sheet whose numbers are the rationals can use them as its places.
-/

/-- The metric's time-time component, `g_tt = −f` (c = 1). -/
noncomputable def gtt (rs r : ℝ) : ℝ := -f rs r

/-- The metric's radius-radius component, `g_rr = 1/f`. -/
noncomputable def grr (rs r : ℝ) : ℝ := 1 / f rs r

/-- `Γ^r_tt = −½ g^{rr} ∂_r g_tt`, with `g^{rr} = 1/g_rr`. -/
noncomputable def christoffel_r_tt (rs r : ℝ) : ℝ := -(1 / 2) * (1 / grr rs r) * deriv (gtt rs) r

/-- `Γ^r_rr = ½ g^{rr} ∂_r g_rr`. -/
noncomputable def christoffel_r_rr (rs r : ℝ) : ℝ := (1 / 2) * (1 / grr rs r) * deriv (grr rs) r

/-- The geodesic equation's radial acceleration for motion along a radius, at radius `r` with `ṫ = tdot` and
`ṙ = rdot`. -/
noncomputable def radialAccel (rs r tdot rdot : ℝ) : ℝ :=
  -(christoffel_r_tt rs r * tdot ^ 2) - christoffel_r_rr rs r * rdot ^ 2

theorem gtt_hasDerivAt (rs : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (gtt rs) (-(rs / r ^ 2)) r := by
  have e : gtt rs = fun y => -f rs y := rfl
  rw [e]; exact (f_hasDerivAt rs hr).neg

theorem grr_hasDerivAt (rs : ℝ) {r : ℝ} (hr : r ≠ 0) (hf : f rs r ≠ 0) :
    HasDerivAt (grr rs) (-(rs / r ^ 2) / f rs r ^ 2) r := by
  have e : grr rs = fun y => (f rs y)⁻¹ := by funext y; simp [grr]
  rw [e]
  exact ((f_hasDerivAt rs hr).inv hf).congr_deriv (by ring)

/-- Free fall along a radius: for any body whose four-velocity has unit length (`−f ṫ² + ṙ²/f = −1`), the
geodesic equation gives `r̈ = −r_s/(2r²)`, whatever the body and however fast it moves. -/
theorem radialAccel_eq {rs r tdot rdot : ℝ} (hr : 0 < r) (hf : 0 < f rs r)
    (hnorm : -(f rs r) * tdot ^ 2 + rdot ^ 2 / f rs r = -1) :
    radialAccel rs r tdot rdot = -(rs / (2 * r ^ 2)) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hf0 : f rs r ≠ 0 := hf.ne'
  unfold radialAccel christoffel_r_tt christoffel_r_rr
  rw [(gtt_hasDerivAt rs hr0).deriv, (grr_hasDerivAt rs hr0 hf0).deriv]
  have hg : 1 / grr rs r = f rs r := by simp [grr]
  rw [hg]
  have key : -(-(1 / 2) * f rs r * -(rs / r ^ 2) * tdot ^ 2) - 1 / 2 * f rs r * (-(rs / r ^ 2) / f rs r ^ 2) * rdot ^ 2
      = (rs / (2 * r ^ 2)) * (-(f rs r) * tdot ^ 2 + rdot ^ 2 / f rs r) := by
    field_simp
    ring
  rw [key, hnorm]
  ring

/-- At `r = r_s/(1 − s²)` the metric's time part is `s²`. -/
theorem f_place {rs s : ℝ} (hrs : 0 < rs) (hs : s ^ 2 < 1) : f rs (rs / (1 - s ^ 2)) = s ^ 2 := by
  unfold f
  have h1 : (1 - s ^ 2) ≠ 0 := by linarith
  field_simp
  ring

/-- So a clock held there runs at `s` against coordinate time. -/
theorem sqrt_f_place {rs s : ℝ} (hrs : 0 < rs) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    sqrt (f rs (rs / (1 - s ^ 2))) = s := by
  rw [f_place hrs (by nlinarith), sqrt_sq hs0]

/-- That radius lies outside the horizon. -/
theorem place_outside {rs s : ℝ} (hrs : 0 < rs) (hs : s ^ 2 < 1) : rs ≤ rs / (1 - s ^ 2) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg s]

/-- And the Newtonian potential there, `−GM/r` with `GM = r_s/2`, is `−(1 − s²)/2`. -/
theorem potential_place {rs s : ℝ} (hrs : 0 < rs) (hs : s ^ 2 < 1) :
    -(rs / 2) / (rs / (1 - s ^ 2)) = -(1 - s ^ 2) / 2 := by
  have h1 : (1 - s ^ 2) ≠ 0 := by linarith
  field_simp

end RealityCheck.Schwarzschild
