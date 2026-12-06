import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import RealityCheckCalculus.Reals

/-!
# Calculus kit: plane waves of the wave equation move at the speed in it

The wave equation `(1/c²)·∂²u/∂t² − ∂²u/∂z² = 0` is what a field obeys when its disturbances travel at `c`: in
general relativity, the linearized vacuum field equations in the Lorenz gauge put every component of the metric's
small ripple `h_μν` under it (Einstein 1916, 1918; Misner, Thorne and Wheeler, ch. 35). This file proves, with
Mathlib's derivatives, that a plane wave `u(t, z) = F(t − z/v)` of any twice-differentiable profile `F` gives
`(1/c² − 1/v²)·F''(t − z/v)` under that operator (`waveOp_plane`), so it solves the equation for a profile that
bends somewhere exactly when `v² = c²` (`plane_solves_iff`). Taken as given, not proved here: that the linearized
field equations are this wave equation. Known mathematics; it hands over no model and meets no target.
-/

namespace RealityCheck.Waves

/-- The wave operator with speed `c`, applied to `u` at `(t, z)`. -/
noncomputable def waveOp (c : ℝ) (u : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  deriv (fun t => deriv (fun t => u t z) t) t / c ^ 2 - deriv (fun z => deriv (fun z => u t z) z) z

/-- The plane wave of profile `F` moving at `v` along `z`. -/
noncomputable def plane (F : ℝ → ℝ) (v : ℝ) (t z : ℝ) : ℝ := F (t - z / v)

theorem waveOp_plane {F F' F'' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF' : ∀ x, HasDerivAt F' (F'' x) x) (c v t z : ℝ) :
    waveOp c (plane F v) t z = (1 / c ^ 2 - 1 / v ^ 2) * F'' (t - z / v) := by
  unfold waveOp plane
  have hin : ∀ z, HasDerivAt (fun z : ℝ => t - z / v) (-(1 / v)) z := by
    intro z
    have := ((hasDerivAt_id z).div_const v).const_sub t
    convert this using 1
    simp [div_eq_mul_inv]
  have ht1 : ∀ t, HasDerivAt (fun t => F (t - z / v)) (F' (t - z / v)) t :=
    fun t => HasDerivAt.comp_sub_const t (z / v) (hF (t - z / v))
  have ht1' : (fun t => deriv (fun t => F (t - z / v)) t) = fun t => F' (t - z / v) := by
    funext t; exact (ht1 t).deriv
  have ht2 : HasDerivAt (fun t => F' (t - z / v)) (F'' (t - z / v)) t :=
    HasDerivAt.comp_sub_const t (z / v) (hF' (t - z / v))
  have hz1 : ∀ z, HasDerivAt (fun z => F (t - z / v)) (F' (t - z / v) * (-(1 / v))) z :=
    fun z => (hF (t - z / v)).comp z (hin z)
  have hz1' : (fun z => deriv (fun z => F (t - z / v)) z) = fun z => F' (t - z / v) * (-(1 / v)) := by
    funext z; exact (hz1 z).deriv
  have hz2 : HasDerivAt (fun z => F' (t - z / v) * (-(1 / v))) (F'' (t - z / v) * (-(1 / v)) * (-(1 / v))) z :=
    ((hF' (t - z / v)).comp z (hin z)).mul_const _
  rw [ht1', hz1', ht2.deriv, hz2.deriv]
  ring

/-- A plane wave whose profile bends somewhere (`F'' ≠ 0` at some point) solves the wave equation everywhere
exactly when it moves at the equation's speed: `v² = c²`. -/
theorem plane_solves_iff {F F' F'' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF' : ∀ x, HasDerivAt F' (F'' x) x) (hbend : ∃ x, F'' x ≠ 0) {c v : ℝ} (hc : c ≠ 0) (hv : v ≠ 0) :
    (∀ t z, waveOp c (plane F v) t z = 0) ↔ v ^ 2 = c ^ 2 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hbend
    have := h x 0
    rw [waveOp_plane hF hF', show x - 0 / v = x by simp] at this
    have h1 : 1 / c ^ 2 - 1 / v ^ 2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hx
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
    field_simp at h1
    linarith
  · intro h t z
    rw [waveOp_plane hF hF', h]
    ring

end RealityCheck.Waves
