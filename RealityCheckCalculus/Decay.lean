import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import RealityCheckCalculus.Reals

/-!
# Calculus kit: a constant decay rate gives the exponential curve

If a sample's survival chance `S` falls at a rate proportional to itself, `S' = −Γ·S` with `S 0 = 1`, then
`S t = e^(−Γt)`, and nothing else. The curve is positive, never rises, and is memoryless over every step:
`S (t + s) = S s · S t`. A theory supplies only its own reason for the constant rate. The curve is also the limit of
a finite process (`survival_limit`): split the time into n equal ticks, each losing the fraction Γt/n of what is
left, and let n grow; at every finite n the chance is a rational when Γt is. Known mathematics; it hands over no
model and meets no target.
-/

namespace RealityCheck.CalcDecay

open Real

/-- The exponential survival curve for decay rate `Γ`. -/
noncomputable def survival (Γ t : ℝ) : ℝ := exp (-(Γ * t))

theorem survival_zero (Γ : ℝ) : survival Γ 0 = 1 := by simp [survival]

theorem survival_pos (Γ t : ℝ) : 0 < survival Γ t := exp_pos _

/-- Memoryless over every step. -/
theorem survival_add (Γ t s : ℝ) : survival Γ (t + s) = survival Γ s * survival Γ t := by
  unfold survival; rw [← exp_add]; ring_nf

theorem survival_antitone {Γ : ℝ} (hΓ : 0 ≤ Γ) {t s : ℝ} (h : t ≤ s) : survival Γ s ≤ survival Γ t := by
  unfold survival; apply exp_le_exp.mpr; nlinarith

theorem survival_lt_one {Γ τ : ℝ} (hΓ : 0 < Γ) (hτ : 0 < τ) : survival Γ τ < 1 := by
  unfold survival
  calc Real.exp (-(Γ * τ)) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith [mul_pos hΓ hτ])
    _ = 1 := Real.exp_zero

/-- The curve obeys the rate equation `S' = −Γ·S`. -/
theorem survival_hasDerivAt (Γ t : ℝ) : HasDerivAt (survival Γ) (-(Γ * survival Γ t)) t := by
  have h : HasDerivAt (fun t : ℝ => -(Γ * t)) (-(Γ * 1)) t := ((hasDerivAt_id t).const_mul Γ).neg
  have h2 := h.exp
  have e : survival Γ = fun t : ℝ => Real.exp (-(Γ * t)) := by funext x; simp [survival]
  rw [e]
  exact h2.congr_deriv (by simp [mul_comm])

/-- And it is the only one: a curve with `S' = −Γ·S` everywhere and `S 0 = 1` is `e^(−Γt)`. -/
theorem survival_unique {Γ : ℝ} {S : ℝ → ℝ} (hS : ∀ t, HasDerivAt S (-(Γ * S t)) t) (h0 : S 0 = 1) :
    ∀ t, S t = survival Γ t := by
  have hg : ∀ t, HasDerivAt (fun t => S t * exp (Γ * t)) 0 t := by
    intro t
    have he : HasDerivAt (fun t : ℝ => exp (Γ * t)) (exp (Γ * t) * (Γ * 1)) t :=
      ((hasDerivAt_id t).const_mul Γ).exp
    have := (hS t).mul he
    convert this using 1
    ring
  have hconst : ∀ t, S t * exp (Γ * t) = S 0 * exp (Γ * 0) := by
    intro t
    exact is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) t 0
  intro t
  have := hconst t
  rw [h0, mul_zero, exp_zero, one_mul] at this
  unfold survival
  rw [exp_neg]
  field_simp
  linarith

/-- The curve is the limit of a finite process: `n` equal ticks, each losing the fraction `Γt/n` of what is left,
as `n` grows. Nothing continuous goes in; the exponential is what the ticks tend to. -/
theorem survival_limit (Γ t : ℝ) :
    Filter.Tendsto (fun n : ℕ => (1 - Γ * t / n) ^ n) Filter.atTop (nhds (survival Γ t)) := by
  have h := Real.tendsto_one_add_div_pow_exp (-(Γ * t))
  have e : (fun n : ℕ => (1 + -(Γ * t) / n) ^ n) = fun n : ℕ => (1 - Γ * t / n) ^ n := by
    funext n; rw [neg_div, ← sub_eq_add_neg]
  rw [e] at h
  exact h

end RealityCheck.CalcDecay
