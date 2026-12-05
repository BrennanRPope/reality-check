import Mathlib.Analysis.SpecialFunctions.Exp
import RealityCheckCalculus.Reals

/-!
# Calculus kit: Planck's blackbody curve

The number of photons per mode at frequency `ν`, in light at temperature `T`, is `n(ν) = 1/(e^(hν/kT) − 1)`. With
`x = h/(kT) > 0` this file proves what the afterglow goal reads off the curve: `n` is positive, falls as the
frequency rises, and `1 + 1/n` multiplies when frequencies add (for every step, not just one). A theory supplies
its own reason the light is thermal. Known mathematics (Planck 1900; Bose 1924); it hands over no model and meets
no target.
-/

namespace RealityCheck.Planck

open Real

/-- Photons per mode at frequency `ν`, with `x = h/(kT)`. -/
noncomputable def occupancy (x ν : ℝ) : ℝ := 1 / (exp (x * ν) - 1)

theorem exp_sub_one_pos {x ν : ℝ} (hx : 0 < x) (hν : 0 < ν) : 0 < exp (x * ν) - 1 := by
  have := one_lt_exp_iff.mpr (mul_pos hx hν); linarith

theorem occupancy_pos {x ν : ℝ} (hx : 0 < x) (hν : 0 < ν) : 0 < occupancy x ν :=
  one_div_pos.mpr (exp_sub_one_pos hx hν)

/-- Fewer photons per mode at higher frequency. -/
theorem occupancy_antitone {x ν ν' : ℝ} (hx : 0 < x) (hν : 0 < ν) (h : ν ≤ ν') :
    occupancy x ν' ≤ occupancy x ν := by
  unfold occupancy
  apply one_div_le_one_div_of_le (exp_sub_one_pos hx hν)
  have : exp (x * ν) ≤ exp (x * ν') := exp_le_exp.mpr (by nlinarith)
  linarith

/-- `1 + 1/n(ν) = e^(xν)`: the Boltzmann factor. -/
theorem one_add_inv_occupancy {x ν : ℝ} (hx : 0 < x) (hν : 0 < ν) : 1 + 1 / occupancy x ν = exp (x * ν) := by
  unfold occupancy
  have := (exp_sub_one_pos hx hν).ne'
  field_simp
  ring

/-- So `1 + 1/n` multiplies when frequencies add. -/
theorem one_add_inv_occupancy_add {x ν ν₀ : ℝ} (hx : 0 < x) (hν : 0 < ν) (hν₀ : 0 < ν₀) :
    1 + 1 / occupancy x (ν + ν₀) = (1 + 1 / occupancy x ν₀) * (1 + 1 / occupancy x ν) := by
  rw [one_add_inv_occupancy hx (by linarith), one_add_inv_occupancy hx hν₀, one_add_inv_occupancy hx hν,
    ← exp_add]
  ring_nf

end RealityCheck.Planck
