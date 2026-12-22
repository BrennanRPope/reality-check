import RealityCheck.Provers

/-!
# A shared kit: memoryless decay in steps (for M2 and K3)

An exponential r^t with r between 0 and 1 is not a rational number for most rational t, so a theory whose numbers
are the rationals, or whose time comes in ticks, can't hand over e^(−t/τ) itself. What it can hand over is the same
curve read once per step: `geo r n` = rⁿ. This kit proves what goals M2 and K3 ask of such a curve.

- `geo_add`: rⁿ⁺ᵐ = rⁿ·rᵐ, the memoryless rule: surviving n + m steps is surviving n and then m.
- `geo_pos`, `geo_le_one`, `geo_anti`, `geo_lt_one`: for 0 < r < 1 it starts at 1, never reaches 0, never rises,
  and is below 1 after one step.
- `stepSurvival r t` = r^⌊t⌋ carries it to every rational time t ≥ 0 as a staircase, and `stepSurvival_m2` is the
  whole survival clause of M2 for it, with time step 1.
- `planck`: for x > 1 the occupancy n_k = 1/(xᵏ − 1) is positive and has 1 + 1/n_k = xᵏ, so by `geo_add`
  1 + 1/n multiplies when steps add: Planck's curve read once per frequency step, as K3 asks.

Known mathematics (Rutherford and Soddy 1902 for decay; Planck 1900). The kit hands over no model: it doesn't say
any kind decays, or at what rate, or that the afterglow is thermal. A theory has to derive those and then cite this.
-/

namespace RealityCheck.Decay

open Lean.Grind Constructive

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE OrderedFieldFacts.decLtOfDecLE

-- Any ordered field whose order can be decided, such as the fractions.
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]

/-- rⁿ. -/
def geo (r : α) : Nat → α
  | 0 => 1
  | n + 1 => r * geo r n

/-- Memoryless: rⁿ⁺ᵐ = rⁿ·rᵐ. -/
theorem geo_add (r : α) (n m : Nat) : geo r (n + m) = geo r n * geo r m := by
  induction n with
  | zero => rw [Nat.zero_add]; show geo r m = 1 * geo r m; constructive_arith
  | succ n ih => rw [Nat.succ_add]; show r * geo r (n + m) = r * geo r n * geo r m; rw [ih]; constructive_arith

theorem geo_pos (r : α) (h : 0 < r) (n : Nat) : 0 < geo r n := by
  induction n with
  | zero => show (0:α) < 1; constructive_arith
  | succ n ih => exact OrderedFieldFacts.mul_pos h ih

/-- One more step never raises it, for 0 < r ≤ 1. -/
theorem geo_succ_le (r : α) (h : 0 < r) (h1 : r ≤ 1) (n : Nat) : geo r (n + 1) ≤ geo r n := by
  have p := geo_pos r h n
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 (OrderedFieldFacts.le_of_lt p)
  show r * geo r n ≤ geo r n
  constructive_arith

theorem geo_anti (r : α) (h : 0 < r) (h1 : r ≤ 1) (n m : Nat) (hnm : n ≤ m) : geo r m ≤ geo r n := by
  induction m with
  | zero => have : n = 0 := by constructive_arith
            subst this; exact OrderedFieldFacts.le_refl
  | succ m ih =>
    by_cases e : n = m + 1
    · subst e; exact OrderedFieldFacts.le_refl
    · exact OrderedFieldFacts.le_trans (geo_succ_le r h h1 m) (ih (by constructive_arith))

theorem geo_le_one (r : α) (h : 0 < r) (h1 : r ≤ 1) (n : Nat) : geo r n ≤ 1 := geo_anti r h h1 0 n (by constructive_arith)

theorem geo_one (r : α) : geo r 1 = r := by show r * 1 = r; constructive_arith

/-- Above 1 it grows past 1: for x > 1 and k ≥ 1, xᵏ > 1. -/
theorem geo_gt_one (x : α) (h : 1 < x) (k : Nat) (hk : 1 ≤ k) : 1 < geo x k := by
  induction k with
  | zero => constructive_arith
  | succ k ih =>
    show 1 < x * geo x k
    by_cases e : k = 0
    · subst e; show 1 < x * 1; constructive_arith
    · have a := ih (by constructive_arith)
      have := OrderedFieldFacts.mul_lt_mul_of_pos_left a (show (0:α) < x by constructive_arith)
      constructive_arith

/-! ## Carried to every time: a staircase -/

section Staircase
open OrderedFieldFacts (wholeBelow le_wholeBelow WholeNumbersUnbounded WholeCeiling)
variable [WholeNumbersUnbounded α] [WholeCeiling α]

/-- r^⌊t⌋: the survival chance read once per unit of time. -/
def stepSurvival (r : α) (t : α) : α := geo r (wholeBelow t)

theorem wholeBelow_natCast (n : Nat) : wholeBelow ((n : Nat) : α) = n :=
  Nat.le_antisymm (OrderedFieldFacts.natCast_le_natCast.mp ((le_wholeBelow OrderedFieldFacts.natCast_nonneg _).mp (Nat.le_refl _)))
    ((le_wholeBelow OrderedFieldFacts.natCast_nonneg n).mpr OrderedFieldFacts.le_refl)

theorem wholeBelow_mono {t s : α} (ht : 0 ≤ t) (h : t ≤ s) : wholeBelow t ≤ wholeBelow s :=
  (le_wholeBelow (OrderedFieldFacts.le_trans ht h) _).mpr
    (OrderedFieldFacts.le_trans ((le_wholeBelow ht _).mp (Nat.le_refl _)) h)

theorem wholeBelow_add_one {t : α} (h : 0 ≤ t) : wholeBelow (t + 1) = wholeBelow t + 1 := by
  have h1 : 0 ≤ t + 1 := by constructive_arith
  have a := (le_wholeBelow h _).mp (Nat.le_refl (wholeBelow t))
  apply Nat.le_antisymm
  · have b := (le_wholeBelow h1 _).mp (Nat.le_refl (wholeBelow (t + 1)))
    generalize wholeBelow (t + 1) = m at b
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      refine Nat.succ_le_succ ((le_wholeBelow h m).mpr ?_)
      rw [Semiring.natCast_succ] at b; constructive_arith
  · refine (le_wholeBelow h1 _).mpr ?_
    rw [Semiring.natCast_succ]; constructive_arith

theorem stepSurvival_zero (r : α) : stepSurvival r 0 = 1 := by
  have := wholeBelow_natCast (α := α) 0; rw [Semiring.natCast_zero] at this
  unfold stepSurvival; rw [this]; rfl

theorem stepSurvival_one (r : α) : stepSurvival r 1 = r := by
  have := wholeBelow_natCast (α := α) 1; rw [Semiring.natCast_one] at this
  unfold stepSurvival; rw [this]; exact geo_one r

/-- Memoryless over one step: S(t + 1) = S(1)·S(t). -/
theorem stepSurvival_step (r : α) (t : α) (h : 0 ≤ t) :
    stepSurvival r (t + 1) = stepSurvival r 1 * stepSurvival r t := by
  rw [stepSurvival_one]; unfold stepSurvival; rw [wholeBelow_add_one h]; rfl

/-- The whole survival clause of goal M2, for the staircase with 0 < r < 1 and time step 1. -/
theorem stepSurvival_m2 (r : α) (h0 : 0 < r) (h1 : r < 1) :
    stepSurvival r 0 = 1 ∧
    (∀ t s, 0 ≤ t → t ≤ s → 0 < stepSurvival r s ∧ stepSurvival r s ≤ stepSurvival r t) ∧
    ∃ τ, 0 < τ ∧ stepSurvival r τ < 1 ∧ ∀ t, 0 ≤ t → stepSurvival r (t + τ) = stepSurvival r τ * stepSurvival r t := by
  refine ⟨stepSurvival_zero r, ?_, 1, OrderedRing.zero_lt_one, by rw [stepSurvival_one]; exact h1, stepSurvival_step r⟩
  intro t s ht hts
  exact ⟨geo_pos r h0 _, geo_anti r h0 (OrderedFieldFacts.le_of_lt h1) _ _ (wholeBelow_mono ht hts)⟩

end Staircase

/-! ## Planck's curve, read once per frequency step -/

/-- For x > 1 and k ≥ 1, the occupancy n = 1/(xᵏ − 1) is positive and 1 + 1/n = xᵏ. -/
theorem planck (x : α) (h : 1 < x) (k : Nat) (hk : 1 ≤ k) :
    0 < 1 / (geo x k - 1) ∧ 1 + 1 / (1 / (geo x k - 1)) = geo x k := by
  have g := geo_gt_one x h k hk
  generalize geo x k = y at *
  have hy : y - 1 ≠ 0 := by constructive_arith
  have e1 : 1 / (y - 1) * (y - 1) = 1 := OrderedFieldFacts.div_mul_cancel hy
  have hn : 1 / (y - 1) ≠ 0 := by intro z; rw [z] at e1; constructive_arith
  have e2 : 1 / (1 / (y - 1)) * (1 / (y - 1)) = 1 := OrderedFieldFacts.div_mul_cancel hn
  have pos : 0 < 1 / (y - 1) := by
    rcases (OrderedFieldFacts.le_total (a := (1 / (y - 1))) (b := 0)) with q | q
    · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right q (show (0:α) ≤ y - 1 by constructive_arith); constructive_arith
    · constructive_arith
  refine ⟨pos, ?_⟩
  generalize 1 / (y - 1) = n at *
  generalize 1 / n = m at *
  have : (m - (y - 1)) * n = 0 := by constructive_arith
  cases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with
  | inl a => constructive_arith
  | inr a => exact absurd a hn

/-- So 1 + 1/n multiplies when frequency steps add. -/
theorem planck_mul (x : α) (h : 1 < x) (j k : Nat) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    1 + 1 / (1 / (geo x (j + k) - 1)) = (1 + 1 / (1 / (geo x j - 1))) * (1 + 1 / (1 / (geo x k - 1))) := by
  rw [(planck x h (j + k) (by constructive_arith)).2, (planck x h j hj).2, (planck x h k hk).2, geo_add]

end RealityCheck.Decay
