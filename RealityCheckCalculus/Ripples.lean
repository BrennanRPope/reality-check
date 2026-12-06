import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import RealityCheckCalculus.Reals

/-!
# Calculus kit: in the matter era a ripple grows in step with the scale factor

In an even universe of matter alone (Einstein and de Sitter 1932, the matter era of ΛCDM), Friedmann's equation in
conformal time `η` reads `(a')² = (8πGρa³/3)·a` with `ρa³` fixed, so `(a')² ∝ a`; in units where the constant is 4,
`a(η) = η²` solves it (`friedmann`). A small density ripple `δ` then obeys the linear growth equation
`δ'' + ℋδ' = (3/2)·ℋ²·δ` with `ℋ = a'/a` (Peebles 1980, §10; Dodelson, Modern Cosmology, ch. 7, for scales well
inside the horizon). This file proves with Mathlib's derivatives that `δ = c·a` solves it at every `η ≠ 0`
(`growing_mode`): the growing ripple is in step with the scale factor. Taken as given, not proved here: Friedmann's
equation and the growth equation themselves (general relativity's even-universe and Newtonian-limit results), and
that radiation and the cosmological constant can be left out inside the matter era. Known mathematics; it hands
over no model and meets no target.
-/

namespace RealityCheck.Ripples

/-- The matter era's scale factor in conformal time, `a(η) = η²` (`a = 1` at `η = 1`). -/
noncomputable def scale (η : ℝ) : ℝ := η ^ 2

theorem scale_hasDerivAt (η : ℝ) : HasDerivAt scale (2 * η) η := by
  have := hasDerivAt_pow 2 η
  unfold scale
  convert this using 1
  ring

theorem deriv_scale : deriv scale = fun η => 2 * η := by
  funext η; exact (scale_hasDerivAt η).deriv

/-- Friedmann's equation for matter alone in conformal time: `(a')² = 4a`. -/
theorem friedmann (η : ℝ) : deriv scale η ^ 2 = 4 * scale η := by
  rw [deriv_scale]; simp [scale]; ring

/-- The linear growth equation for a ripple `δ` in the matter era, `δ'' + ℋδ' − (3/2)ℋ²δ`, with `ℋ = a'/a`. -/
noncomputable def growthOp (δ : ℝ → ℝ) (η : ℝ) : ℝ :=
  deriv (deriv δ) η + deriv scale η / scale η * deriv δ η - 3 / 2 * (deriv scale η / scale η) ^ 2 * δ η

/-- A ripple in step with the scale factor, `δ = c·a`, solves the growth equation at every `η ≠ 0`. -/
theorem growing_mode (c η : ℝ) (hη : η ≠ 0) : growthOp (fun η => c * scale η) η = 0 := by
  have h1 : deriv (fun η => c * scale η) = fun η => c * (2 * η) := by
    funext x; exact ((scale_hasDerivAt x).const_mul c).deriv
  have h2 : deriv (fun η => c * (2 * η)) η = c * 2 := by
    have := (((hasDerivAt_id η).const_mul 2).const_mul c)
    simp at this
    exact this.deriv
  unfold growthOp
  rw [h1, h2, deriv_scale]
  simp only [scale]
  field_simp
  ring

end RealityCheck.Ripples
