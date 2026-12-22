import RealityCheck.Fraction
import RealityCheck.Provers

/-!
# Roots of fractions, by whole numbers

The picture: cut the line into n + 1 parts to the unit and count how many fit under the root. The rule `rule d n q` is the
largest number of (n + 1)-ths whose (d + 1)-th power is no more than q, so q lies between that power and the power one
part further (`rule_spec`), and the parts get as small as you like (`step_small`). Only whole numbers are searched, so
nothing is chosen and nothing is assumed beyond the fractions.

Known mathematics. `ConstructiveFunctions.lean` turns it into a root on the constructive reals; `SharpPosition.lean` uses it
as it stands. Core Lean only.
-/

namespace RealityCheck.WholeRoot

open Lean.Grind Constructive OrderedFieldFacts

theorem cast_succ (n : Nat) : ((n + 1 : Nat) : Fraction) = (n : Fraction) + 1 := Fraction.natCast_succ n
theorem cast_one : ((1 : Nat) : Fraction) = 1 := rfl
theorem cast_pow (a b : Nat) : ((a ^ b : Nat) : Fraction) = (a : Fraction) ^ b := OrderedFieldFacts.natCast_pow a b

/-- A unit's (k + 1)-th part. -/
theorem part_pos (k : Nat) : (0 : Fraction) < ((k + 1 : Nat) : Fraction)⁻¹ :=
  inv_pos_of_pos (natCast_pos.mpr (Nat.succ_pos k))
theorem part_inv (k : Nat) : ((k + 1 : Nat) : Fraction) * ((k + 1 : Nat) : Fraction)⁻¹ = 1 :=
  mul_inv_cancel _ (ne_of_gt (natCast_pos.mpr (Nat.succ_pos k)))


/-- The largest whole number whose (d+1)-th power is at most N. -/
def wholeRoot (d : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => if (wholeRoot d N + 1) ^ (d + 1) ≤ N + 1 then wholeRoot d N + 1 else wholeRoot d N

theorem wholeRoot_spec (d : Nat) : ∀ N, wholeRoot d N ^ (d + 1) ≤ N ∧ N < (wholeRoot d N + 1) ^ (d + 1)
  | 0 => by
    show 0 ^ (d + 1) ≤ 0 ∧ 0 < (0 + 1) ^ (d + 1)
    rw [Nat.zero_pow (Nat.succ_pos d), Nat.zero_add, Nat.one_pow]; exact ⟨Nat.le_refl _, Nat.one_pos⟩
  | N + 1 => by
    obtain ⟨a, b⟩ := wholeRoot_spec d N
    unfold wholeRoot
    if h : (wholeRoot d N + 1) ^ (d + 1) ≤ N + 1 then
      rw [ite_eq_left h]
      exact ⟨h, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt b) (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero d))⟩
    else
      rw [ite_eq_right h]
      exact ⟨Nat.le_succ_of_le a, Nat.lt_of_not_le h⟩

/-- A fraction, or 0 if it is below 0. -/
def above (q : Fraction) : Fraction := if 0 ≤ q then q else 0

theorem above_nonneg (q : Fraction) : 0 ≤ above q := by
  unfold above; split
  · assumption
  · exact le_refl

/-- The largest number of (n+1)-ths whose (d+1)-th power is at most q. -/
def rule (d n : Nat) (q : Fraction) : Fraction :=
  ((wholeRoot d (wholeBelow (above q * ((n + 1 : Nat) : Fraction) ^ (d + 1))) : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹

theorem rule_nonneg (d n : Nat) (q : Fraction) : 0 ≤ rule d n q := mul_nonneg natCast_nonneg (le_of_lt (part_pos n))

theorem rule_spec (d n : Nat) (q : Fraction) :
    rule d n q ^ (d + 1) ≤ above q ∧ above q ≤ (rule d n q + ((n + 1 : Nat) : Fraction)⁻¹) ^ (d + 1) := by
  have hs := natCast_pos (α := Fraction).mpr (Nat.succ_pos n)
  have i := part_inv n
  have hx : 0 ≤ above q * ((n + 1 : Nat) : Fraction) ^ (d + 1) := mul_nonneg (above_nonneg q) (pow_nonneg (le_of_lt hs))
  have fl := le_wholeBelow hx
  obtain ⟨a, b⟩ := wholeRoot_spec d (wholeBelow (above q * ((n + 1 : Nat) : Fraction) ^ (d + 1)))
  unfold rule
  generalize wholeRoot d (wholeBelow (above q * ((n + 1 : Nat) : Fraction) ^ (d + 1))) = w at *
  have a' := (fl _).mp a
  have b' : above q * ((n + 1 : Nat) : Fraction) ^ (d + 1) ≤ (((w + 1) ^ (d + 1) : Nat) : Fraction) := by
    refine le_of_not_lt fun h => ?_
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le b ((fl _).mpr (le_of_lt h)))
  rw [cast_pow] at a' b'
  have ip : ((n + 1 : Nat) : Fraction) ^ (d + 1) * ((n + 1 : Nat) : Fraction)⁻¹ ^ (d + 1) = 1 := by
    rw [← mul_pow, i, one_pow]
  have pp := pow_nonneg (n := d + 1) (le_of_lt (part_pos n))
  have un : above q * ((n + 1 : Nat) : Fraction) ^ (d + 1) * ((n + 1 : Nat) : Fraction)⁻¹ ^ (d + 1) = above q := by
    rw [mul_assoc, ip, mul_one]
  constructor
  · rw [mul_pow, ← un]; exact mul_le_mul_of_nonneg_right a' pp
  · have : (w : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹ + ((n + 1 : Nat) : Fraction)⁻¹
        = ((w + 1 : Nat) : Fraction) * ((n + 1 : Nat) : Fraction)⁻¹ := by
      rw [cast_succ w]; constructive_ring
    rw [this, mul_pow, ← un]
    exact mul_le_mul_of_nonneg_right b' pp

theorem pow_le_pow_left {a b : Fraction} (ha : 0 ≤ a) (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by rw [pow_zero, pow_zero]; exact le_refl
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left ha h n) ha)
      (mul_le_mul_of_nonneg_left h (pow_nonneg (le_trans ha h)))

theorem pow_lt_pow_left {a b : Fraction} (ha : 0 ≤ a) (h : a < b) : ∀ n : Nat, a ^ (n + 1) < b ^ (n + 1)
  | 0 => by rw [pow_one, pow_one]; exact h
  | n + 1 => by
    rw [pow_succ a, pow_succ b]
    have hb := lt_of_le_of_lt ha h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_of_lt (pow_lt_pow_left ha h n)) ha)
      (mul_lt_mul_of_pos_left h (pow_pos hb))

/-- uⁿ + vⁿ ≤ (u + v)ⁿ for u, v ≥ 0 and n ≥ 1. -/
theorem pow_add_pow_le {u v : Fraction} (hu : 0 ≤ u) (hv : 0 ≤ v) : ∀ n : Nat, u ^ (n + 1) + v ^ (n + 1) ≤ (u + v) ^ (n + 1)
  | 0 => by rw [pow_one, pow_one, pow_one]; exact le_refl
  | n + 1 => by
    have ih := mul_le_mul_of_nonneg_right (pow_add_pow_le hu hv n) (add_nonneg hu hv)
    rw [pow_succ u, pow_succ v, pow_succ (u + v)]
    refine le_trans ?_ ih
    have a := mul_nonneg (pow_nonneg (n := n + 1) hu) hv; have b := mul_nonneg (pow_nonneg (n := n + 1) hv) hu
    rw [show (u ^ (n + 1) + v ^ (n + 1)) * (u + v) = u ^ (n + 1) * u + v ^ (n + 1) * v + (u ^ (n + 1) * v + v ^ (n + 1) * u) by
      constructive_ring]
    constructive_linarith

theorem above_sub_le {p q δ : Fraction} (hδ : 0 ≤ δ) (h : p - q ≤ δ) : above p ≤ above q + δ := by
  unfold above
  split <;> split <;> rename_i a b
  · constructive_linarith
  · have := lt_of_not_le b; constructive_linarith
  · constructive_linarith
  · constructive_linarith

/-- (n+1)-ths get as small as you like. -/
theorem step_small {ε : Fraction} (hε : 0 < ε) : ∃ N : Nat, ∀ n, N ≤ n → ((n + 1 : Nat) : Fraction)⁻¹ ≤ ε := by
  obtain ⟨N, hN⟩ := WholeNumbersUnbounded.exists_nat_ge ε⁻¹
  refine ⟨N, fun n hn => ?_⟩
  have := inv_le_inv_of_le (inv_pos_of_pos hε)
    (le_trans hN (natCast_le_natCast_of_le (Nat.le_succ_of_le hn)))
  rwa [inv_inv] at this

end RealityCheck.WholeRoot
