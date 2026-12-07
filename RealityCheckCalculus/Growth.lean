import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import RealityCheckCalculus.Reals

/-!
# Calculus kit: from a derivative to what is seen at nearby times

Observations compare a quantity at nearby times: it is larger a little later (growing), or the later and earlier
values together exceed twice the present one (bending upward). A theory's equations give derivatives. This kit
turns one into the other, for any real function, so a theory only has to supply its own function and its
derivative. Known mathematics; it hands over no model and meets no target.
-/

namespace RealityCheck.Growth

open Set

/-- A function with a positive derivative at `x` is growing there: for every small enough step `e`, it is smaller
at `x - e` and larger at `x + e`. -/
theorem growing_of_deriv_pos {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hpos : 0 < f') :
    ∃ h : ℝ, 0 < h ∧ ∀ e, 0 < e → e ≤ h → f (x - e) < f x ∧ f x < f (x + e) := by
  have hlim := hf.tendsto_slope
  have hev : ∀ᶠ y in nhdsWithin x {x}ᶜ, 0 < slope f x y := hlim.eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ / 2, by positivity, fun e he heδ => ?_⟩
  have h₁ : 0 < slope f x (x - e) := by
    apply hball
    · rw [Real.dist_eq]; rw [show x - e - x = -e by ring, abs_neg, abs_of_pos he]; linarith
    · simp; linarith
  have h₂ : 0 < slope f x (x + e) := by
    apply hball
    · rw [Real.dist_eq]; rw [show x + e - x = e by ring, abs_of_pos he]; linarith
    · simp; linarith
  rw [slope_def_field] at h₁ h₂
  constructor
  · have : x - e - x = -e := by ring
    rw [this] at h₁
    have h₃ : 0 < (f x - f (x - e)) / e := by
      have : (f x - f (x - e)) / e = (f (x - e) - f x) / -e := by rw [div_neg, ← neg_div, neg_sub]
      rw [this]; exact h₁
    have := (div_pos_iff_of_pos_right he).mp h₃
    linarith
  · have : x + e - x = e := by ring
    rw [this] at h₂
    have := (div_pos_iff_of_pos_right he).mp h₂
    linarith

/-- A function that is strictly convex on an open interval bends upward at each point of it: for every small
enough step `e`, twice its value is less than its values a step later and a step earlier together. -/
theorem bends_up_of_strictConvexOn {f : ℝ → ℝ} {a b x : ℝ} (hf : StrictConvexOn ℝ (Ioo a b) f)
    (hx : x ∈ Ioo a b) :
    ∃ h : ℝ, 0 < h ∧ ∀ e, 0 < e → e ≤ h → 2 * f x < f (x + e) + f (x - e) := by
  obtain ⟨hxa, hxb⟩ := hx
  refine ⟨min (x - a) (b - x) / 2, by have := lt_min (sub_pos.mpr hxa) (sub_pos.mpr hxb); positivity,
    fun e he heh => ?_⟩
  have hea : e < x - a := by
    have := min_le_left (x - a) (b - x); have := lt_min (sub_pos.mpr hxa) (sub_pos.mpr hxb); linarith
  have heb : e < b - x := by
    have := min_le_right (x - a) (b - x); have := lt_min (sub_pos.mpr hxa) (sub_pos.mpr hxb); linarith
  have h1 : x + e ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h2 : x - e ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have := hf.2 h1 h2 (by linarith : x + e ≠ x - e) (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num)
  simp only [smul_eq_mul] at this
  have hx' : (1/2 : ℝ) * (x + e) + 1/2 * (x - e) = x := by ring
  rw [hx'] at this
  linarith

/-- The same from the second derivative: if `f` is continuous on an open interval and its second derivative is
positive there, `f` bends upward at each point of it. -/
theorem bends_up_of_deriv2_pos {f : ℝ → ℝ} {a b x : ℝ} (hc : ContinuousOn f (Ioo a b))
    (h2 : ∀ y ∈ Ioo a b, 0 < deriv^[2] f y) (hx : x ∈ Ioo a b) :
    ∃ h : ℝ, 0 < h ∧ ∀ e, 0 < e → e ≤ h → 2 * f x < f (x + e) + f (x - e) :=
  bends_up_of_strictConvexOn
    (strictConvexOn_of_deriv2_pos (convex_Ioo a b) hc (by rwa [interior_Ioo])) hx

/-- A function with a positive derivative `f'` at `x` changes by `f'·e` over a short step `e`, either side of `x`,
to within any fraction `ε` of that change once the step is small enough. -/
theorem near_rate_of_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hpos : 0 < f') :
    ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ e, 0 < e → e < δ →
      |f (x + e) - f x - f' * e| ≤ ε * f' * e ∧ |f x - f (x - e) - f' * e| ≤ ε * f' * e := by
  intro ε hε
  have hc : 0 < ε * f' := mul_pos hε hpos
  have h := hf.isLittleO.def hc
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, hball⟩ := h
  refine ⟨δ, hδ, fun e he heδ => ⟨?_, ?_⟩⟩
  · have := hball (y := x + e) (by rw [Real.dist_eq, show x + e - x = e by ring, abs_of_pos he]; exact heδ)
    simp only [smul_eq_mul, Real.norm_eq_abs, show x + e - x = e by ring, abs_of_pos he] at this
    calc |f (x + e) - f x - f' * e| = |f (x + e) - f x - e * f'| := by ring_nf
      _ ≤ ε * f' * e := this
  · have := hball (y := x - e) (by
      rw [Real.dist_eq, show x - e - x = -e by ring, abs_neg, abs_of_pos he]; exact heδ)
    simp only [smul_eq_mul, Real.norm_eq_abs, show x - e - x = -e by ring, abs_neg, abs_of_pos he] at this
    calc |f x - f (x - e) - f' * e| = |f (x - e) - f x - -e * f'| := by
          rw [← abs_neg]; ring_nf
      _ ≤ ε * f' * e := this

end RealityCheck.Growth
