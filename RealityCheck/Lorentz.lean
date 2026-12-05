import RealityCheck.Basic

/-!
# A shared kit: special relativity on a line, in rationals

Velocities are named by their Doppler factor D ≥ 0 (Bondi's k-calculus, 1964): D = 1 is rest, D = 0 is light
going one way, and two velocities compose by multiplying their factors. Speed is |D² − 1|/(D² + 1) and a moving
clock runs at 2D/(D² + 1), so every quantity stays rational. Displacements are written in light-cone coordinates
(u, w) = (t + x, t − x); a boost by D sends them to (D·u, w/D), keeps the interval −u·w, and an influence is a
displacement inside or on the forward light cone (u ≥ 0 and w ≥ 0).

The kit holds only the algebra of the Doppler factor: speed, clock rate, and when a speed is below or at light. It
has no ready-made model, so it meets no target by itself: a theory meets one only by handing over its own pieces
and proving the goal for them, and these lemmas shorten those proofs. The special relativity sheet
(`Theories/SpecialRelativity.lean`) shows one way to build such pieces and meet L1, L2, L4 and L5 with them.

Known mathematics (Einstein 1905; Minkowski 1908; Bondi 1964).
-/

namespace RealityCheck.Lorentz


/-- Size of a number. -/
def mag (x : Rat) : Rat := if x < 0 then -x else x

/-- A velocity named by its Doppler factor D ≥ 0 (Bondi's k): its lift is D², and its speed, in units of light, is
|D² − 1|/(D² + 1). -/
def speed (D : Rat) : Rat := mag ((D * D - 1) / (D * D + 1))

/-- The moving clock's rate against a resting one: 2D/(D² + 1), 1/γ. -/
def rate (D : Rat) : Rat := 2 * D / (D * D + 1)

theorem sq_nn (r : Rat) : 0 ≤ r * r := by
  rcases (@Rat.le_total 0 r) with h | h
  · exact Rat.mul_nonneg h h
  · have h1 : 0 ≤ -r := by grind
    have := Rat.mul_nonneg h1 h1
    grind

theorem den_pos (D : Rat) : 0 < D * D + 1 := by have := sq_nn D; grind

theorem mag_sq (x : Rat) : mag x * mag x = x * x := by unfold mag; split <;> grind

theorem speed_eq (D : Rat) : speed D = mag ((D * D - 1) / (D * D + 1)) := by
  rfl

theorem cancel (x y d : Rat) (hd : d ≠ 0) (h : x * d = y * d) : x = y := by
  have h2 : (x - y) * d = 0 := by grind
  cases Rat.mul_eq_zero.mp h2 with
  | inl a => grind
  | inr a => exact absurd a hd

/-- The speed squared, times (D² + 1)², is (D² − 1)². -/
theorem speed_sq (D : Rat) :
    speed D * speed D * ((D * D + 1) * (D * D + 1)) = (D * D - 1) * (D * D - 1) := by
  rw [speed_eq, mag_sq]
  have := den_pos D
  have hm : (D * D - 1) / (D * D + 1) * (D * D + 1) = D * D - 1 := Rat.div_mul_cancel (by grind)
  generalize (D * D - 1) / (D * D + 1) = q at hm ⊢
  calc q * q * ((D * D + 1) * (D * D + 1)) = (q * (D * D + 1)) * (q * (D * D + 1)) := by grind
    _ = (D * D - 1) * (D * D - 1) := by rw [hm]

theorem lt_one_iff (n p q : Rat) (hp : 0 < p) (h : q * p = n) : q < 1 ↔ n < p := by
  constructor
  · intro hq; have := Rat.mul_lt_mul_of_pos_right hq hp; grind
  · intro hn
    by_cases hq1 : q = 1
    · subst hq1; grind
    · rcases (@Rat.le_total q 1) with h1 | h1
      · grind
      · have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp); grind

theorem neg_one_lt_iff (n p q : Rat) (hp : 0 < p) (h : q * p = n) : -1 < q ↔ -p < n := by
  have := lt_one_iff (-n) p (-q) hp (by grind)
  constructor
  · intro hq; have := this.mp (by grind); grind
  · intro hn; have := this.mpr (by grind); grind

theorem frac_mul (D : Rat) : (D * D - 1) / (D * D + 1) * (D * D + 1) = D * D - 1 := by
  have := den_pos D
  exact Rat.div_mul_cancel (by grind)

theorem sq_pos_iff (D : Rat) (h : 0 ≤ D) : 0 < D * D ↔ 0 < D := by
  constructor
  · intro h2
    rcases (@Rat.le_total D 0) with h3 | h3
    · have : D = 0 := by grind
      subst this; grind
    · rcases (@Rat.le_total D 0) with h4 | h4
      · have : D = 0 := by grind
        subst this; grind
      · have : D ≠ 0 := by intro e; subst e; grind
        grind
  · intro h2; exact Rat.mul_pos h2 h2

/-- Below light exactly on the wall's near side. -/
theorem below_iff (D : Rat) (h : 0 ≤ D) : speed D < 1 ↔ 0 < D := by
  have hp := den_pos D
  have hm := frac_mul D
  have a := lt_one_iff _ _ _ hp hm
  have b := neg_one_lt_iff _ _ _ hp hm
  have c := sq_pos_iff D h
  rw [speed_eq]; unfold mag
  split
  · constructor
    · intro e; have := b.mp (by grind); exact c.mp (by grind)
    · intro e; have := b.mpr (by have := c.mpr e; grind); grind
  · constructor
    · intro e; have := a.mp e; exact c.mp (by grind)
    · intro e; exact a.mpr (by grind)

/-- Light speed exactly at the wall D = 0. -/
theorem light_iff_zero (D : Rat) (h : 0 ≤ D) : speed D = 1 ↔ D = 0 := by
  have hp := den_pos D
  have hm := frac_mul D
  have bl := below_iff D h
  constructor
  · intro e
    rcases (@Rat.le_total D 0) with h1 | h1
    · grind
    · rcases (@Rat.le_total 0 D) with h2 | h2
      · by_cases hz : D = 0
        · exact hz
        · have : 0 < D := by grind
          have := bl.mpr this; grind
      · grind
  · intro e; subst e
    rw [speed_eq]; unfold mag
    have : ((0:Rat) * 0 - 1) / (0 * 0 + 1) = -1 := by
      have := frac_mul 0; grind
    rw [this]; grind

/-- A moving clock below light runs at a positive rate. -/
theorem rate_pos (D : Rat) (h : 0 < D) : 0 < rate D := by
  unfold rate
  have hp := den_pos D
  have hm : 2 * D / (D * D + 1) * (D * D + 1) = 2 * D := Rat.div_mul_cancel (by grind)
  rcases (@Rat.le_total (2 * D / (D * D + 1)) 0) with h1 | h1
  · have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp); grind
  · rcases (@Rat.le_total (2 * D / (D * D + 1)) 0) with h2 | h2
    · have : 2 * D / (D * D + 1) = 0 := by grind
      rw [this] at hm; grind
    · by_cases hz : 2 * D / (D * D + 1) = 0
      · rw [hz] at hm; grind
      · grind

/-- The rate is slowed by γ: rate² = 1 − speed². -/
theorem rate_sq (D : Rat) : rate D * rate D = 1 - speed D * speed D := by
  have hp := den_pos D
  have hne : (D * D + 1) * (D * D + 1) ≠ 0 := by have := Rat.mul_pos hp hp; grind
  apply cancel _ _ _ hne
  have hs := speed_sq D
  have hr : rate D * (D * D + 1) = 2 * D := by unfold rate; exact Rat.div_mul_cancel (by grind)
  grind


theorem mag_nn (x : Rat) : 0 ≤ mag x := by unfold mag; split <;> grind

/-- Every speed off rest is positive: D² ≠ 1 gives speed D > 0. -/
theorem speed_pos (D : Rat) (h : D * D ≠ 1) : 0 < speed D := by
  have hs := speed_sq D
  have hn : 0 ≤ speed D := by unfold speed; exact mag_nn _
  cases Classical.em (speed D = 0) with
  | inl h0 =>
    rw [h0] at hs
    have : (D * D - 1) * (D * D - 1) = 0 := by grind
    cases Rat.mul_eq_zero.mp this with
    | inl a => exact absurd (by grind) h
    | inr a => exact absurd (by grind) h
  | inr h0 => grind


/-- A quotient of a nonnegative number by a positive one is nonnegative. -/
theorem div_nonneg' (a b : Rat) (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hm : a / b * b = a := Rat.div_mul_cancel (by grind)
  rcases (@Rat.le_total 0 (a / b)) with h | h
  · exact h
  · by_cases ha0 : a = 0
    · subst ha0; grind
    · have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
      have : a ≤ 0 := by grind
      exact absurd (by grind : a = 0) ha0

end RealityCheck.Lorentz
