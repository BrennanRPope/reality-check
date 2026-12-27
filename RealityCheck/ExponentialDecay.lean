import RealityCheck.SeriesProduct

/-!
# Decay at a steady rate: the same factor lost in every equal time

A sample that decays at the rate Γ has the chance S(t) = e^(−Γt) to survive a time t. The picture: whatever the clock says, the
next stretch of time costs the same factor, because the exponential turns a sum of times into a product of chances
(`survival_add`). So there is no memory of how long the sample has already lasted.

- It starts at 1, stays above zero, never rises, and is below 1 after any time at all (`survival_zero`, `survival_pos`,
  `survival_falls`, `survival_lt_one`).
- Over a short tick t, with Γt from 0 to 1, it loses the share Γt, to within (Γt)² (`survival_tick`): this is what "at the rate Γ" means.
- `survival_steps` puts these together as goal M2 asks for them, for any rate and any time step above zero.

No sheet uses it yet: quantum mechanics proves M2 on Mathlib's reals, and its exact model is on the fractions, which can't hold
this curve.

**What is put in by hand:** that the rate is steady. A theory has to say which of its kinds decay, and why at a fixed rate.
`Decay` has the same curve read once per step, for numbers that can't hold e^(−Γt) itself.

Known mathematics and physics (Rutherford and Soddy 1902). It hands over no model and meets no target. On the constructive reals; core Lean
only, no choice.
-/

namespace RealityCheck.ExponentialDecay

open Lean.Grind Constructive ConstructiveOrderedField ConstructiveReal

local notation "R" => ConstructiveReal

/-- The chance to survive a time t at the decay rate Γ: e^(−Γt). -/
def survival (Γ t : R) : R := exp (-(Γ * t))

theorem survival_zero (Γ : R) : survival Γ 0 = 1 := by
  show exp (-(Γ * 0)) = 1
  rw [show -(Γ * 0) = 0 by constructive_ring, exp_zero]

theorem survival_pos (Γ t : R) : 0 < survival Γ t := exp_pos _

/-- **No memory**: surviving t and then s has the product of the two chances. -/
theorem survival_add (Γ t s : R) : survival Γ (t + s) = survival Γ t * survival Γ s := by
  show exp (-(Γ * (t + s))) = exp (-(Γ * t)) * exp (-(Γ * s))
  rw [← exp_add]; exact congrArg exp (by constructive_ring)

/-- The chance never rises with time. -/
theorem survival_falls {Γ t s : R} (hΓ : 0 ≤ Γ) (h : t ≤ s) : survival Γ s ≤ survival Γ t :=
  exp_le_exp (Slope.le_of_eq_add (c := Γ * (s - t)) (by constructive_ring) (mul_nonneg hΓ (le_iff_sub_nonneg.mp h)))

/-- After any time above zero some of the sample is gone. -/
theorem survival_lt_one {Γ t : R} (hΓ : 0 < Γ) (ht : 0 < t) : survival Γ t < 1 := exp_neg_lt_one (mul_pos hΓ ht)

/-- **The rate**: over a short tick the sample loses the share Γt, to within (Γt)². -/
theorem survival_tick {Γ t : R} (h0 : 0 ≤ Γ * t) (h1 : Γ * t ≤ 1) :
    survival Γ t ≤ 1 - Γ * t + Γ * t * (Γ * t) ∧ 1 - Γ * t - Γ * t * (Γ * t) ≤ survival Γ t := by
  have down : -(Γ * t) ≤ Γ * t := Slope.le_of_eq_add (c := Γ * t + Γ * t) (by constructive_ring) (add_nonneg h0 h0)
  obtain ⟨a, b⟩ := exp_near_zero h0 h1 down (le_refl _)
  constructor
  · rw [show 1 - Γ * t + Γ * t * (Γ * t) = 1 + -(Γ * t) + Γ * t * (Γ * t) by constructive_ring]; exact a
  · rw [show 1 - Γ * t - Γ * t * (Γ * t) = 1 + -(Γ * t) + -(Γ * t * (Γ * t)) by constructive_ring]; exact b

/-- **Everything goal M2 asks of a survival chance**, for any rate Γ and time step τ above zero: it starts at 1, is below 1 and
above zero after τ, never rises, and loses the same factor in every step, exactly. -/
theorem survival_steps {Γ τ : R} (hΓ : 0 < Γ) (hτ : 0 < τ) :
    survival Γ 0 = 1 ∧ survival Γ τ < 1 ∧ 0 < survival Γ τ ∧
      (∀ t s, 0 ≤ t → t ≤ s → survival Γ s ≤ survival Γ t) ∧
      ∀ n : Nat, survival Γ (ofInt (sc := constructiveRealScalars) (n + 1) * τ)
        = survival Γ τ * survival Γ (ofInt (sc := constructiveRealScalars) n * τ) := by
  refine ⟨survival_zero Γ, survival_lt_one hΓ hτ, survival_pos Γ τ, fun _ _ _ h => survival_falls (le_of_lt hΓ) h, fun n => ?_⟩
  have next : ofInt (sc := constructiveRealScalars) (n + 1) = ofInt (sc := constructiveRealScalars) n + 1 :=
    OrderedFieldFacts.intCast_add_one (α := ConstructiveReal) n
  have one_more : ∀ m : R, (m + 1) * τ = τ + m * τ := fun m => by constructive_ring
  rw [next, ← survival_add]
  exact congrArg (survival Γ) (one_more _)

end RealityCheck.ExponentialDecay
