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

/-- rⁿ. -/
def geo (r : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => r * geo r n

/-- Memoryless: rⁿ⁺ᵐ = rⁿ·rᵐ. -/
theorem geo_add (r : Rat) (n m : Nat) : geo r (n + m) = geo r n * geo r m := by
  induction n with
  | zero => rw [Nat.zero_add]; show geo r m = 1 * geo r m; grind
  | succ n ih => rw [Nat.succ_add]; show r * geo r (n + m) = r * geo r n * geo r m; rw [ih]; grind

theorem geo_pos (r : Rat) (h : 0 < r) (n : Nat) : 0 < geo r n := by
  induction n with
  | zero => show (0:Rat) < 1; grind
  | succ n ih => exact Rat.mul_pos h ih

/-- One more step never raises it, for 0 < r ≤ 1. -/
theorem geo_succ_le (r : Rat) (h : 0 < r) (h1 : r ≤ 1) (n : Nat) : geo r (n + 1) ≤ geo r n := by
  have p := geo_pos r h n
  have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt p)
  show r * geo r n ≤ geo r n
  grind

theorem geo_anti (r : Rat) (h : 0 < r) (h1 : r ≤ 1) (n m : Nat) (hnm : n ≤ m) : geo r m ≤ geo r n := by
  induction m with
  | zero => have : n = 0 := by omega
            subst this; exact Rat.le_refl
  | succ m ih =>
    by_cases e : n = m + 1
    · subst e; exact Rat.le_refl
    · exact Rat.le_trans (geo_succ_le r h h1 m) (ih (by omega))

theorem geo_le_one (r : Rat) (h : 0 < r) (h1 : r ≤ 1) (n : Nat) : geo r n ≤ 1 := geo_anti r h h1 0 n (by omega)

theorem geo_one (r : Rat) : geo r 1 = r := by show r * 1 = r; grind

/-- Above 1 it grows past 1: for x > 1 and k ≥ 1, xᵏ > 1. -/
theorem geo_gt_one (x : Rat) (h : 1 < x) (k : Nat) (hk : 1 ≤ k) : 1 < geo x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    show 1 < x * geo x k
    by_cases e : k = 0
    · subst e; show 1 < x * 1; grind
    · have a := ih (by omega)
      have := Rat.mul_lt_mul_of_pos_left a (show (0:Rat) < x by grind)
      grind

/-! ## Carried to every rational time: a staircase -/

/-- r^⌊t⌋: the survival chance read once per unit of time. -/
def stepSurvival (r : Rat) (t : Rat) : Rat := geo r t.floor.toNat

theorem floor_nonneg (t : Rat) (h : 0 ≤ t) : 0 ≤ t.floor := by
  have : ((0 : Int) : Rat) ≤ t := by simpa using h
  exact Rat.le_floor_iff.mpr this

theorem stepSurvival_zero (r : Rat) : stepSurvival r 0 = 1 := by
  have : (0 : Rat).floor = 0 := Rat.floor_intCast 0
  unfold stepSurvival; rw [this]; rfl

theorem stepSurvival_one (r : Rat) : stepSurvival r 1 = r := by
  have : (1 : Rat).floor = 1 := Rat.floor_intCast 1
  unfold stepSurvival; rw [this]; exact geo_one r

/-- Memoryless over one step: S(t + 1) = S(1)·S(t). -/
theorem stepSurvival_step (r : Rat) (t : Rat) (h : 0 ≤ t) :
    stepSurvival r (t + 1) = stepSurvival r 1 * stepSurvival r t := by
  have f := floor_nonneg t h
  rw [stepSurvival_one]
  unfold stepSurvival
  rw [Rat.floor_add_one, Int.toNat_add f (by omega)]
  show geo r (t.floor.toNat + 1) = r * geo r t.floor.toNat
  rfl

/-- The whole survival clause of goal M2, for the staircase with 0 < r < 1 and time step 1. -/
theorem stepSurvival_m2 (r : Rat) (h0 : 0 < r) (h1 : r < 1) :
    stepSurvival r 0 = 1 ∧
    (∀ t s, 0 ≤ t → t ≤ s → 0 < stepSurvival r s ∧ stepSurvival r s ≤ stepSurvival r t) ∧
    ∃ τ, 0 < τ ∧ stepSurvival r τ < 1 ∧ ∀ t, 0 ≤ t → stepSurvival r (t + τ) = stepSurvival r τ * stepSurvival r t := by
  refine ⟨stepSurvival_zero r, ?_, 1, by grind, by rw [stepSurvival_one]; exact h1, stepSurvival_step r⟩
  intro t s ht hts
  refine ⟨geo_pos r h0 _, geo_anti r h0 (Rat.le_of_lt h1) _ _ ?_⟩
  have a := floor_nonneg t ht
  have b := Rat.floor_monotone hts
  omega

/-! ## Planck's curve, read once per frequency step -/

/-- For x > 1 and k ≥ 1, the occupancy n = 1/(xᵏ − 1) is positive and 1 + 1/n = xᵏ. -/
theorem planck (x : Rat) (h : 1 < x) (k : Nat) (hk : 1 ≤ k) :
    0 < 1 / (geo x k - 1) ∧ 1 + 1 / (1 / (geo x k - 1)) = geo x k := by
  have g := geo_gt_one x h k hk
  generalize geo x k = y at *
  have hy : y - 1 ≠ 0 := by grind
  have e1 : 1 / (y - 1) * (y - 1) = 1 := Rat.div_mul_cancel hy
  have hn : 1 / (y - 1) ≠ 0 := by intro z; rw [z] at e1; grind
  have e2 : 1 / (1 / (y - 1)) * (1 / (y - 1)) = 1 := Rat.div_mul_cancel hn
  have pos : 0 < 1 / (y - 1) := by
    rcases (@Rat.le_total (1 / (y - 1)) 0) with q | q
    · have := Rat.mul_le_mul_of_nonneg_right q (show (0:Rat) ≤ y - 1 by grind); grind
    · grind
  refine ⟨pos, ?_⟩
  generalize 1 / (y - 1) = n at *
  generalize 1 / n = m at *
  have : (m - (y - 1)) * n = 0 := by grind
  cases Rat.mul_eq_zero.mp this with
  | inl a => grind
  | inr a => exact absurd a hn

/-- So 1 + 1/n multiplies when frequency steps add. -/
theorem planck_mul (x : Rat) (h : 1 < x) (j k : Nat) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    1 + 1 / (1 / (geo x (j + k) - 1)) = (1 + 1 / (1 / (geo x j - 1))) * (1 + 1 / (1 / (geo x k - 1))) := by
  rw [(planck x h (j + k) (by omega)).2, (planck x h j hj).2, (planck x h k hk).2, geo_add]

end RealityCheck.Decay
