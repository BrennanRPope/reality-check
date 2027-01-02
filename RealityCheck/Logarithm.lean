import RealityCheck.SeriesProduct
import RealityCheck.WholeRoot

/-!
# The logarithm, without choice

For a constructive real a not below 1 there is a number whose exponential is a: `log a` (`exp_log`). The picture: cut the line into
n + 1 parts to the unit and count how many fit before the first n terms of the exponential pass a. The count is the largest that fits
(`logRule_spec`), and only whole numbers are searched, so nothing is chosen.

The counts settle because the exponential is steep: past 0 it gains at least as much as its input (`sum_steep`), so two places whose
sums are close are at least as close themselves (`logRule_settles`).

Known mathematics; the counting is `WholeRoot`'s, for a root. Root Composition has the logarithm as the area under 1/x, on brackets of
fractions (its page 9.2.5.4.32). Core Lean only, no choice.
-/

namespace RealityCheck.ExpSeries

open Lean.Grind Constructive OrderedFieldFacts SettlingRun WholeRoot

/-! ## The first n terms, past 0 -/

theorem term_mono {a b : Fraction} (ha : 0 ≤ a) (h : a ≤ b) (k : Nat) : term a k ≤ term b k :=
  (term_le (q := a) (B := b) ⟨h, by constructive_linarith⟩ k).1

theorem sum_more {a : Fraction} (ha : 0 ≤ a) (n : Nat) : ∀ j, sum a n ≤ sum a (n + j)
  | 0 => le_refl
  | j + 1 => by
    have ih := sum_more ha n j; have t := term_nonneg ha (n + j)
    show sum a n ≤ sum a (n + j) + term a (n + j)
    constructive_linarith

/-- At 0 the terms after the first are 0. -/
theorem sum_at_zero : ∀ n, sum 0 (n + 1) = 1
  | 0 => by show (0 : Fraction) + 1 = 1; constructive_ring
  | n + 1 => by
    show sum 0 (n + 1) + term 0 n * 0 * _ = 1
    rw [sum_at_zero n]; constructive_ring

/-- **Past 0 the sums gain at least as much as their input**, from the second term on. -/
theorem sum_steep {a b : Fraction} (ha : 0 ≤ a) (h : a ≤ b) {n : Nat} (hn : 2 ≤ n) : sum a n + (b - a) ≤ sum b n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero =>
    have one : ((0 + 1 : Nat) : Fraction)⁻¹ = 1 := by decide +kernel
    have e : ∀ q : Fraction, sum q (2 + 0) = 1 + q := fun q => by
      show 0 + 1 + 1 * q * ((0 + 1 : Nat) : Fraction)⁻¹ = 1 + q
      rw [one]; constructive_ring
    rw [e, e]; constructive_linarith
  | succ j ih =>
    have ih := ih (Nat.le_add_right 2 j); have t := term_mono ha h (2 + j)
    show sum a (2 + j) + term a (2 + j) + (b - a) ≤ sum b (2 + j) + term b (2 + j)
    constructive_linarith

/-- So the sum is at least 1 and the input. -/
theorem one_add_le {a : Fraction} (ha : 0 ≤ a) {n : Nat} (hn : 2 ≤ n) : 1 + a ≤ sum a n := by
  have s := sum_steep (show (0 : Fraction) ≤ 0 from le_refl) ha hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have z : sum 0 (2 + j) = 1 := by rw [Nat.add_comm 2 j]; exact sum_at_zero (j + 1)
  rw [z] at s
  constructive_linarith

/-! ## Counting the parts that fit -/

/-- The largest k up to F for which the sum at k parts of a unit's (n + 1)-th is at most q. -/
def fitting (n : Nat) (q : Fraction) : Nat → Nat
  | 0 => 0
  | F + 1 => if sum (((F + 1 : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹) n ≤ q then F + 1 else fitting n q F

theorem fitting_fits (n : Nat) {q : Fraction} (start : sum (((0 : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹) n ≤ q) :
    ∀ F, sum (((fitting n q F : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹) n ≤ q
  | 0 => start
  | F + 1 => by
    unfold fitting; split
    · assumption
    · exact fitting_fits n start F

theorem fitting_next (n : Nat) {q : Fraction} : ∀ F, q < sum (((F + 1 : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹) n →
    q < sum (((fitting n q F + 1 : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹) n
  | 0, h => h
  | F + 1, h => by
    unfold fitting; split
    · exact h
    · rename_i k; exact fitting_next n F (lt_of_not_le k)

/-- A fraction, or 1 if it is below 1. -/
def fromOne (q : Fraction) : Fraction := if 1 ≤ q then q else 1

theorem one_le_fromOne (q : Fraction) : 1 ≤ fromOne q := by
  unfold fromOne; split
  · assumption
  · exact le_refl

theorem le_fromOne (q : Fraction) : q ≤ fromOne q := by
  unfold fromOne; split
  · exact le_refl
  · rename_i k; exact le_of_lt (lt_of_not_le k)

theorem fromOne_le {q c : Fraction} (h : q ≤ c) (one : 1 ≤ c) : fromOne q ≤ c := by
  unfold fromOne; split <;> assumption

/-- The largest number of (n + 1)-ths at which the exponential's first n terms are at most q. -/
def logRule (n : Nat) (q : Fraction) : Fraction :=
  ((fitting n (fromOne q) (wholeBelow (fromOne q * ((n + 1 : Nat) : Fraction))) : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹

theorem logRule_nonneg (n : Nat) (q : Fraction) : 0 ≤ logRule n q := mul_nonneg natCast_nonneg (le_of_lt (part_pos n))

/-- **q lies between the sum at the count and the sum one part further.** -/
theorem logRule_spec {n : Nat} (hn : 2 ≤ n) (q : Fraction) :
    sum (logRule n q) n ≤ fromOne q ∧ fromOne q ≤ sum (logRule n q + ((n + 1 : Nat) : Fraction)⁻¹) n := by
  have one := one_le_fromOne q
  have hs := natCast_pos (α := Fraction).mpr (Nat.succ_pos n)
  have i := part_inv n; have p := le_of_lt (part_pos n)
  have fl := le_wholeBelow (mul_nonneg (le_trans (le_of_lt zero_lt_one) one) (le_of_lt hs))
  unfold logRule
  generalize fromOne q = Q at *
  have start : sum (((0 : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹) n ≤ Q := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show ((0 : Nat) : Fraction) * ((2 + j + 1 : Nat) : Fraction)⁻¹ = 0 by
      show (0 : Fraction) * _ = 0; constructive_ring]
    rw [Nat.add_comm 2 j, show j + 2 = j + 1 + 1 from rfl, sum_at_zero]; exact one
  generalize wholeBelow (Q * ((n + 1 : Nat) : Fraction)) = F at *
  -- F + 1 parts are already past Q, and the sum is past its input
  have past : Q < sum (((F + 1 : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹) n := by
    have a : Q * ((n + 1 : Nat) : Fraction) < ((F + 1 : Nat) : Fraction) :=
      lt_of_not_le fun h => Nat.lt_irrefl F ((fl (F + 1)).mpr h)
    have b := mul_le_mul_of_nonneg_right (le_of_lt a) p
    rw [mul_assoc, i, mul_one] at b
    have c := one_add_le (mul_nonneg (natCast_nonneg (a := F + 1) (α := Fraction)) p) hn
    generalize ((F + 1 : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹ = z at *
    constructive_linarith
  refine ⟨fitting_fits n start F, ?_⟩
  have next := fitting_next n F past
  rw [show ((fitting n Q F : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹ + ((n + 1 : Nat) : Fraction)⁻¹
    = ((fitting n Q F + 1 : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹ by rw [cast_succ (fitting n Q F)]; constructive_ring]
  exact le_of_lt next

/-- **The counts settle down evenly**: close numbers have close counts, whichever two cuts of the unit are used, since the sums are
steep and their later terms are small. -/
theorem logRule_settles : EvenlySettles logRule := by
  intro B ε hB hε
  have h4 := half_pos (half_pos hε)
  have hC : 0 ≤ B + ε := by constructive_linarith
  obtain ⟨M, hM, small⟩ := term_small hC h4
  obtain ⟨N, hN⟩ := step_small h4
  refine ⟨ε * (1 / 2) * (1 / 2), h4, 2 + M + N, fun m n hm hn p q _ _ qB _ h _ => ?_⟩
  have m2 : 2 ≤ m := Nat.le_trans (Nat.le_trans (Nat.le_add_right 2 M) (Nat.le_add_right _ N)) hm
  have n2 : 2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_add_right 2 M) (Nat.le_add_right _ N)) hn
  have mM : M ≤ m := Nat.le_trans (Nat.le_trans (Nat.le_add_left M 2) (Nat.le_add_right _ N)) hm
  have nM : M ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_add_left M 2) (Nat.le_add_right _ N)) hn
  have part := hN n (Nat.le_trans (Nat.le_add_left N _) hn)
  have p0 := le_of_lt (part_pos n)
  have a0 := logRule_nonneg m p; have b0 := logRule_nonneg n q
  have a1 := (logRule_spec m2 p).1
  obtain ⟨b1, b2⟩ := logRule_spec n2 q
  have b3 := one_add_le b0 n2
  have q1 : fromOne q ≤ B + 1 := fromOne_le (by constructive_linarith) (by constructive_linarith)
  have pq : fromOne p ≤ fromOne q + ε * (1 / 2) * (1 / 2) :=
    fromOne_le (by have := le_fromOne q; constructive_linarith) (by have := one_le_fromOne q; constructive_linarith)
  have e := half_add ε; have e' := half_add (ε * (1 / 2))
  if k : logRule m p - logRule n q ≤ ε then exact k
  else
    have k := lt_of_not_le k
    generalize ε * (1 / 2) * (1 / 2) = u at *; generalize ε * (1 / 2) = v at *
    generalize ((n + 1 : Nat) : Fraction)⁻¹ = s at *
    generalize logRule m p = a at *; generalize logRule n q = b at *
    have z0 : 0 ≤ b + s := by constructive_linarith
    have zC : b + s ≤ B + ε := by constructive_linarith
    have steep := sum_steep z0 (show b + s ≤ a by constructive_linarith) m2
    have t := term_mono z0 zC M
    have more : sum (b + s) M ≤ sum (b + s) m := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le mM; exact sum_more z0 M j
    have tail : sum (b + s) n - sum (b + s) M ≤ 2 * term (b + s) M := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le nM
      exact tail_le z0 (by constructive_linarith) j
    constructive_linarith

end RealityCheck.ExpSeries

namespace RealityCheck.ConstructiveReal

open Lean.Grind Constructive OrderedFieldFacts SettlingRun WholeRoot

/-- **The logarithm** of a number not below 1. Nothing is claimed for a number below 1. Familiar name: ln a. -/
def log : ConstructiveReal → ConstructiveReal := ofFamily _ ExpSeries.logRule_settles

/-- **The logarithm undoes the exponential**: e^(log a) = a, for a not below 1. At each step a lies between two sums that settle on each
other. -/
theorem exp_log {a : ConstructiveReal} (h : 1 ≤ a) : exp (log a) = a := by
  induction a using ind with | h x =>
  let r := runOf _ ExpSeries.logRule_settles x
  show mk (runOf _ ExpSeries.evenly r) = mk x
  have near : Same (runOf _ ExpSeries.evenly r) (runOf _ ExpSeries.evenly (add r steps)) :=
    runOf_congr _ _ (same_symm (same_trans (add_congr (same_of_eq fun _ => rfl) steps_zero)
      (same_of_eq (x := add r (const 0)) fun _ => OrderedFieldFacts.add_zero _)))
  refine sound fun ε hε => ?_
  obtain ⟨N, hN⟩ := near _ (half_pos hε)
  obtain ⟨M, hM⟩ := (mk_le_mk_iff (x := const 1)).mp h _ (half_pos hε)
  refine ⟨2 + N + M, fun n hn => ?_⟩
  have a := (hN n (Nat.le_trans (Nat.le_trans (Nat.le_add_left N 2) (Nat.le_add_right _ M)) hn)).2
  have b : (1 : Fraction) ≤ x.at_ n + ε * (1 / 2) := hM n (Nat.le_trans (Nat.le_add_left M _) hn)
  obtain ⟨s1, s2⟩ := ExpSeries.logRule_spec (Nat.le_trans (Nat.le_trans (Nat.le_add_right 2 N) (Nat.le_add_right _ M)) hn) (x.at_ n)
  change ExpSeries.sum (ExpSeries.logRule n (x.at_ n) + ((n + 1 : Nat) : Fraction)⁻¹) n
    - ExpSeries.sum (ExpSeries.logRule n (x.at_ n)) n ≤ _ at a
  show ExpSeries.sum (ExpSeries.logRule n (x.at_ n)) n - x.at_ n ≤ ε ∧ x.at_ n - ExpSeries.sum (ExpSeries.logRule n (x.at_ n)) n ≤ ε
  have e := half_add ε; have hp := half_pos hε
  have low := ExpSeries.le_fromOne (x.at_ n)
  have up := ExpSeries.fromOne_le (q := x.at_ n) (c := x.at_ n + ε * (1 / 2)) (by constructive_linarith) b
  generalize ExpSeries.sum (ExpSeries.logRule n (x.at_ n) + ((n + 1 : Nat) : Fraction)⁻¹) n = P at *
  generalize ExpSeries.sum (ExpSeries.logRule n (x.at_ n)) n = Q at *; generalize ExpSeries.fromOne (x.at_ n) = A at *
  generalize ε * (1 / 2) = u at *
  constructor <;> constructive_linarith

end RealityCheck.ConstructiveReal
