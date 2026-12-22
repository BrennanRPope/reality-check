import RealityCheck.Provers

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

open Lean.Grind Constructive

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE OrderedFieldFacts.decLtOfDecLE

-- Any ordered field whose order can be decided, such as the fractions.
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]


/-- Size of a number. -/
def mag (x : α) : α := if x < 0 then -x else x

/-- A velocity named by its Doppler factor D ≥ 0 (Bondi's k): its lift is D², and its speed, in units of light, is
|D² − 1|/(D² + 1). -/
def speed (D : α) : α := mag ((D * D - 1) / (D * D + 1))

/-- The moving clock's rate against a resting one: 2D/(D² + 1), 1/γ. -/
def rate (D : α) : α := 2 * D / (D * D + 1)

theorem den_pos (D : α) : 0 < D * D + 1 := by have := OrderedFieldFacts.mul_self_nonneg D; constructive_arith

theorem mag_sq (x : α) : mag x * mag x = x * x := by unfold mag; split <;> constructive_arith

theorem speed_eq (D : α) : speed D = mag ((D * D - 1) / (D * D + 1)) := by
  rfl

/-- The speed squared, times (D² + 1)², is (D² − 1)². -/
theorem speed_sq (D : α) :
    speed D * speed D * ((D * D + 1) * (D * D + 1)) = (D * D - 1) * (D * D - 1) := by
  rw [speed_eq, mag_sq]
  have := den_pos D
  have hm : (D * D - 1) / (D * D + 1) * (D * D + 1) = D * D - 1 := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  generalize (D * D - 1) / (D * D + 1) = q at hm ⊢
  calc q * q * ((D * D + 1) * (D * D + 1)) = (q * (D * D + 1)) * (q * (D * D + 1)) := by constructive_arith
    _ = (D * D - 1) * (D * D - 1) := by rw [hm]

theorem lt_one_iff (n p q : α) (hp : 0 < p) (h : q * p = n) : q < 1 ↔ n < p := by
  constructor
  · intro hq; have := OrderedFieldFacts.mul_lt_mul_of_pos_right hq hp; constructive_arith
  · intro hn
    by_cases hq1 : q = 1
    · subst hq1; constructive_arith
    · rcases (OrderedFieldFacts.le_total (a := q) (b := 1)) with h1 | h1
      · constructive_arith
      · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 (OrderedFieldFacts.le_of_lt hp); constructive_arith

theorem neg_one_lt_iff (n p q : α) (hp : 0 < p) (h : q * p = n) : -1 < q ↔ -p < n := by
  have := lt_one_iff (-n) p (-q) hp (by constructive_arith)
  constructor
  · intro hq; have := this.mp (by constructive_arith); constructive_arith
  · intro hn; have := this.mpr (by constructive_arith); constructive_arith

theorem frac_mul (D : α) : (D * D - 1) / (D * D + 1) * (D * D + 1) = D * D - 1 := by
  have := den_pos D
  exact OrderedFieldFacts.div_mul_cancel (by constructive_arith)

theorem sq_pos_iff (D : α) (h : 0 ≤ D) : 0 < D * D ↔ 0 < D := by
  constructor
  · intro h2
    rcases (OrderedFieldFacts.le_total (a := D) (b := 0)) with h3 | h3
    · have : D = 0 := by constructive_arith
      subst this; constructive_arith
    · rcases (OrderedFieldFacts.le_total (a := D) (b := 0)) with h4 | h4
      · have : D = 0 := by constructive_arith
        subst this; constructive_arith
      · have : D ≠ 0 := by intro e; subst e; constructive_arith
        constructive_arith
  · intro h2; exact OrderedFieldFacts.mul_pos h2 h2

/-- Below light exactly on the wall's near side. -/
theorem below_iff (D : α) (h : 0 ≤ D) : speed D < 1 ↔ 0 < D := by
  have hp := den_pos D
  have hm := frac_mul D
  have a := lt_one_iff _ _ _ hp hm
  have b := neg_one_lt_iff _ _ _ hp hm
  have c := sq_pos_iff D h
  rw [speed_eq]; unfold mag
  split
  · constructor
    · intro e; have := b.mp (by constructive_arith); exact c.mp (by constructive_arith)
    · intro e; have := b.mpr (by have := c.mpr e; constructive_arith); constructive_arith
  · constructor
    · intro _; have := b.mp (by constructive_arith); exact c.mp (by constructive_arith)
    · intro e; exact a.mpr (by constructive_arith)

/-- Light speed exactly at the wall D = 0. -/
theorem light_iff_zero (D : α) (h : 0 ≤ D) : speed D = 1 ↔ D = 0 := by
  have hp := den_pos D
  have hm := frac_mul D
  have bl := below_iff D h
  constructor
  · intro e
    rcases (OrderedFieldFacts.le_total (a := D) (b := 0)) with h1 | h1
    · constructive_arith
    · rcases (OrderedFieldFacts.le_total (a := 0) (b := D)) with h2 | h2
      · by_cases hz : D = 0
        · exact hz
        · have : 0 < D := by constructive_arith
          have := bl.mpr this; constructive_arith
      · constructive_arith
  · intro e; subst e
    rw [speed_eq]; unfold mag
    have : ((0:α) * 0 - 1) / (0 * 0 + 1) = -1 := by
      exact OrderedFieldFacts.div_eq_of_eq_mul (OrderedFieldFacts.ne_of_gt (den_pos 0)) (by constructive_ring)
    rw [this, if_pos (by constructive_arith)]; constructive_ring

/-- A moving clock below light runs at a positive rate. -/
theorem rate_pos (D : α) (h : 0 < D) : 0 < rate D := by
  unfold rate
  have hp := den_pos D
  have hm : 2 * D / (D * D + 1) * (D * D + 1) = 2 * D := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  rcases (OrderedFieldFacts.le_total (a := (2 * D / (D * D + 1))) (b := 0)) with h1 | h1
  · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 (OrderedFieldFacts.le_of_lt hp); constructive_arith
  · rcases (OrderedFieldFacts.le_total (a := (2 * D / (D * D + 1))) (b := 0)) with h2 | h2
    · have : 2 * D / (D * D + 1) = 0 := by constructive_arith
      rw [this] at hm; constructive_arith
    · by_cases hz : 2 * D / (D * D + 1) = 0
      · rw [hz] at hm; constructive_arith
      · constructive_arith

/-- The rate is slowed by γ: rate² = 1 − speed². -/
theorem rate_sq (D : α) : rate D * rate D = 1 - speed D * speed D := by
  have hp := den_pos D
  have hne : (D * D + 1) * (D * D + 1) ≠ 0 := by have := OrderedFieldFacts.mul_pos hp hp; constructive_arith
  apply OrderedFieldFacts.mul_right_cancel_of_ne_zero (a := _) hne
  have hs := speed_sq D
  have hr : rate D * (D * D + 1) = 2 * D := by unfold rate; exact OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  constructive_arith


theorem mag_nn (x : α) : 0 ≤ mag x := by unfold mag; split <;> constructive_arith

theorem speed_nn (D : α) : 0 ≤ speed D := mag_nn _

/-- A body is slower than light (its speed squared under c² = 1, the form the goals use) exactly when D > 0. -/
theorem speedSq_lt_iff (D : α) (h : 0 ≤ D) : speed D * speed D < 1 * 1 ↔ 0 < D := by
  rw [← below_iff D h]
  refine ⟨fun k => OrderedFieldFacts.lt_of_not_le fun one => ?_, OrderedFieldFacts.mul_self_lt_mul_self (speed_nn D)⟩
  exact OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le k
    (OrderedFieldFacts.mul_self_le_mul_self (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) one))

/-- A body moves at the speed of light exactly when D = 0. -/
theorem speedSq_eq_iff (D : α) (h : 0 ≤ D) : speed D * speed D = 1 * 1 ↔ D = 0 := by
  rw [← light_iff_zero D h]
  refine ⟨fun k => ?_, fun k => by rw [k]⟩
  have one : (0 : α) ≤ 1 := OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one
  rcases OrderedFieldFacts.le_total (a := speed D) (b := 1) with l | l <;>
    rcases OrderedFieldFacts.lt_or_eq_of_le l with l | l
  · exact absurd (k ▸ OrderedFieldFacts.mul_self_lt_mul_self (speed_nn D) l) (OrderedFieldFacts.lt_irrefl _)
  · exact l
  · exact absurd (k ▸ OrderedFieldFacts.mul_self_lt_mul_self one l) (OrderedFieldFacts.lt_irrefl _)
  · exact l.symm

/-- Every speed off rest is positive: D² ≠ 1 gives speed D > 0. -/
theorem speed_pos (D : α) (h : D * D ≠ 1) : 0 < speed D := by
  have hs := speed_sq D
  have hn : 0 ≤ speed D := by unfold speed; exact mag_nn _
  rcases OrderedFieldFacts.lt_or_eq_of_le hn with h0 | h0
  · exact h0
  · rw [← h0] at hs
    have : (D * D - 1) * (D * D - 1) = 0 := by constructive_arith
    cases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with
    | inl a => exact absurd (by constructive_arith) h
    | inr a => exact absurd (by constructive_arith) h


/-- A quotient of a nonnegative number by a positive one is nonnegative. -/
theorem div_nonneg' (a b : α) (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hm : a / b * b = a := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  rcases (OrderedFieldFacts.le_total (a := 0) (b := (a / b))) with h | h
  · exact h
  · by_cases ha0 : a = 0
    · subst ha0; constructive_arith
    · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h (OrderedFieldFacts.le_of_lt hb)
      have : a ≤ 0 := by constructive_arith
      exact absurd (by constructive_arith : a = 0) ha0

/-! ## More of the algebra: the signed velocity, Einstein's addition rule, and boosts in light-cone coordinates

Added Dec 5, 2026, for the tightened L1 (speeds add up), L2 (every boost is undone by another) and L6 (boosts keep
the interval). Still no model: a theory builds its own velocities and displacements and cites these. -/

/-- The signed velocity of Doppler factor D, in units of light: (D² − 1)/(D² + 1). Its size is `speed D`. -/
def vel (D : α) : α := (D * D - 1) / (D * D + 1)

theorem speed_eq_mag_vel (D : α) : speed D = mag (vel D) := rfl

theorem vel_mul_den (D : α) : vel D * (D * D + 1) = D * D - 1 := frac_mul D

/-- Einstein's velocity addition, written without division: composing Doppler factors D and E gives the velocity
w with w·(1 + u·v) = u + v. -/
theorem vel_add (D E : α) : vel (D * E) * (1 + vel D * vel E) = vel D + vel E := by
  have hD := vel_mul_den D; have hE := vel_mul_den E; have hDE := vel_mul_den (D * E)
  have pD := den_pos D; have pE := den_pos E; have pDE := den_pos (D * E)
  generalize vel D = u at *; generalize vel E = v at *; generalize vel (D * E) = w at *
  have hne : (D * D + 1) * (E * E + 1) * (D * E * (D * E) + 1) ≠ 0 := by
    have := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos pD pE) pDE; constructive_arith
  apply OrderedFieldFacts.mul_right_cancel_of_ne_zero (a := _) hne
  constructive_arith

/-- From rest upward the speed is the signed velocity. -/
theorem speed_of_one_le (D : α) (h : 1 ≤ D) : speed D = vel D := by
  have hp := den_pos D
  have hm := vel_mul_den D
  have h1 : 1 ≤ D * D := by have := OrderedFieldFacts.mul_le_mul_of_nonneg_left h (show (0:α) ≤ D by constructive_arith); constructive_arith
  have hv : 0 ≤ vel D := div_nonneg' _ _ (by constructive_arith) hp
  rw [speed_eq_mag_vel]; unfold mag; split <;> constructive_arith

/-- Speeds add up: from rest upward, a larger Doppler factor is a larger speed. -/
theorem speed_lt_speed (D E : α) (hD : 1 ≤ D) (hDE : D < E) : speed D < speed E := by
  rw [speed_of_one_le D hD, speed_of_one_le E (by constructive_arith)]
  have pD := den_pos D; have pE := den_pos E
  have hD' := vel_mul_den D; have hE' := vel_mul_den E
  have hsq : D * D < E * E := by
    have a := OrderedFieldFacts.mul_lt_mul_of_pos_left hDE (show (0:α) < D by constructive_arith)
    have b := OrderedFieldFacts.mul_lt_mul_of_pos_right hDE (show (0:α) < E by constructive_arith)
    constructive_arith
  generalize vel D = u at *; generalize vel E = v at *
  rcases (OrderedFieldFacts.le_total (a := v) (b := u)) with h | h
  · exfalso
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_right h (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos pD pE))
    have e1 : v * ((D * D + 1) * (E * E + 1)) = (E * E - 1) * (D * D + 1) := by rw [← hE']; constructive_arith
    have e2 : u * ((D * D + 1) * (E * E + 1)) = (D * D - 1) * (E * E + 1) := by rw [← hD']; constructive_arith
    rw [e1, e2] at a
    constructive_arith
  · by_cases e : u = v
    · subst e; exfalso
      have k : (1 - u) * (E * E - D * D) = 0 := by constructive_field
      cases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero k with
      | inl k => rw [show u = 1 by constructive_linarith] at hD'; constructive_linarith
      | inr k => constructive_linarith
    · exact (OrderedFieldFacts.lt_or_eq_of_le h).resolve_right e

/-- A displacement in light-cone coordinates: u = t + x, w = t − x (with c = 1). -/
structure LC (α : Type) where
  u : α
  w : α

namespace LC

/-- Boost by Doppler factor D: (u, w) ↦ (D·u, w/D). -/
def boost (D : α) (d : LC α) : LC α := ⟨D * d.u, d.w / D⟩
/-- Inside or on the forward light cone. -/
def forward (d : LC α) : Prop := 0 ≤ d.u ∧ 0 ≤ d.w
def add (a b : LC α) : LC α := ⟨a.u + b.u, a.w + b.w⟩
def smul (r : α) (d : LC α) : LC α := ⟨r * d.u, r * d.w⟩
def time (d : LC α) : α := (d.u + d.w) / 2
def dist (d : LC α) : α := mag (d.u - d.w) / 2
/-- The interval x² − t² = −u·w. -/
def interval (d : LC α) : α := -(d.u * d.w)

theorem two_time (d : LC α) : time d * 2 = d.u + d.w := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
theorem two_dist (d : LC α) : dist d * 2 = mag (d.u - d.w) := OrderedFieldFacts.div_mul_cancel (by constructive_arith)

/-- The interval is distance² − time². -/
theorem interval_eq (d : LC α) : interval d = dist d * dist d - 1 * 1 * (time d * time d) := by
  have a := two_time d; have b := two_dist d; have c := mag_sq (d.u - d.w)
  unfold interval
  generalize time d = t at *; generalize dist d = x at *; generalize mag (d.u - d.w) = m at *
  subst b
  constructive_arith

/-- A boost keeps the interval. -/
theorem boost_interval (D : α) (h : D ≠ 0) (d : LC α) : interval (boost D d) = interval d := by
  unfold interval boost; simp only
  have : d.w / D * D = d.w := OrderedFieldFacts.div_mul_cancel h
  constructive_arith

/-- A boost below light keeps the forward light cone. -/
theorem boost_forward (D : α) (h : 0 < D) (d : LC α) (hd : forward d) : forward (boost D d) :=
  ⟨OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt h) hd.1, div_nonneg' _ _ hd.2 h⟩

/-- Two boosts make the boost of the product: Doppler factors multiply. -/
theorem boost_boost (D E : α) (hD : D ≠ 0) (hE : E ≠ 0) (d : LC α) : boost D (boost E d) = boost (D * E) d := by
  unfold boost; simp only
  have h1 : d.w / E * E = d.w := OrderedFieldFacts.div_mul_cancel hE
  have h2 : d.w / E / D * D = d.w / E := OrderedFieldFacts.div_mul_cancel hD
  have hDE : D * E ≠ 0 := by
    intro e; cases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero e with
    | inl a => exact hD a
    | inr a => exact hE a
  have h3 : d.w / (D * E) * (D * E) = d.w := OrderedFieldFacts.div_mul_cancel hDE
  have : d.w / E / D = d.w / (D * E) := by
    apply OrderedFieldFacts.mul_right_cancel_of_ne_zero (a := _) hDE
    generalize d.w / E / D = a at *; generalize d.w / (D * E) = b at *; generalize d.w / E = c at *
    constructive_arith
  rw [this, OrderedFieldFacts.mul_assoc]

/-- The boost by 1 does nothing. -/
theorem boost_one (d : LC α) : boost 1 d = d := by
  unfold boost
  have : d.w / 1 * 1 = d.w := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  have e : d.w / 1 = d.w := by constructive_arith
  cases d; simp only at e ⊢; rw [e, OrderedFieldFacts.one_mul]

/-- Every boost is undone by the boost with the inverse factor. -/
theorem boost_inv (D : α) (h : D ≠ 0) (d : LC α) : boost (1 / D) (boost D d) = d := by
  have hi : 1 / D * D = 1 := OrderedFieldFacts.div_mul_cancel h
  have hne : 1 / D ≠ 0 := by intro e; rw [e] at hi; constructive_arith
  rw [boost_boost _ _ hne h, hi, boost_one]

/-- Influences inside the forward cone go forward in time and no farther than light. -/
theorem forward_causal (d : LC α) (hd : forward d) : 0 ≤ time d ∧ dist d ≤ 1 * time d := by
  have h1 := hd.1; have h2 := hd.2
  have e1 := two_time d; have e2 := two_dist d
  have hm : mag (d.u - d.w) ≤ d.u + d.w := by unfold mag; split <;> constructive_arith
  constructor <;> constructive_arith

end LC

/-- The inverse of a positive Doppler factor is positive: the return boost is below light too. -/
theorem inv_pos' (D : α) (h : 0 < D) : 0 < 1 / D := by
  have hm : 1 / D * D = 1 := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  rcases (OrderedFieldFacts.le_total (a := (1 / D)) (b := 0)) with h1 | h1
  · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 (OrderedFieldFacts.le_of_lt h); constructive_arith
  · by_cases hz : 1 / D = 0
    · rw [hz] at hm; constructive_arith
    · constructive_arith

end RealityCheck.Lorentz
