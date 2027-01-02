import RealityCheck
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# An outside theory written on Mathlib

This sheet plays a stranger: a theory in its own package, with its own pinned Mathlib, whose numbers are Mathlib's
reals. It imports Reality Check's core and nothing else of Reality Check's, and CI sends it through the same public
workflow any theory uses. So it shows that a theory proved on Mathlib can be scored as it stands.

The theory is one sentence: the universe grows as `e^t`. It meets K2, the expansion speeding up, and says nothing
else. K2 is marked weak, so the sheet says where its pieces come from. The proof stands on Mathlib's reals, so it is
met and not choice-free. Known physics (steady expansion under a cosmological constant); nothing here is new.

Three things a sheet on the reals needs, all below: the reals as `Scalars` (one line), a `noncomputable` model, and a
stand-in the run can compute with, which the audit checks against the model.
-/

namespace SteadyUniverse

open RealityCheck

/-- Mathlib's reals as the theory's numbers. -/
noncomputable abbrev reals : Scalars := { S := ℝ }

/-- A universe whose scale factor is `e^t`, with now at `t = 0`. The pieces K2 doesn't read are left at 0. -/
noncomputable def cosmos : Cosmos reals :=
  { scale := fun t => Real.exp t, now := (0 : ℝ),
    recession := fun d => d,
    stretch := fun t _ => Real.exp (-t),
    occupancyT := fun _ _ _ _ => (0 : ℝ),
    Dir := Unit, afterglowTemp := fun _ => (0 : ℝ),
    contrast := fun _ => (0 : ℝ), matterStart := (0 : ℝ), matterEnd := (0 : ℝ),
    angleExcess := fun _ => (0 : ℝ) }

/-- What the run computes with: the model's predicted numbers, of which there are none. -/
def runModel : Model := {}

@[implemented_by runModel]
noncomputable def model : Model := { sc := reals, cosmos := some cosmos }

/-- Twice a number is the number added to itself: turns the core's own `2` into sums, on any theory's numbers. -/
theorem two_mul_eq_add {sc : Scalars} (x : sc.S) : 2 * x = x + x := by
  open Constructive ConstructiveOrderedField in constructive_ring

/-- A distance within a bound is what `Near` asks. -/
theorem near_of_abs {x y tol : ℝ} (h : |x - y| ≤ tol) : Near (sc := reals) x y tol := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  exact ⟨h₂, by show y - x ≤ tol; linarith⟩

/-- K2: near now, `e^t` grows at the rate 1 (over a short step, what is left over is at most the step
squared: Mathlib's `Real.abs_exp_sub_one_sub_id_le`), and its values a step before and a step
after add up to more than twice its value now, since `1 + x < e^x` on both sides. -/
theorem speeding_up : Statement .K2 model := by
  show Goals.K2 cosmos
  refine ⟨(1 : ℝ), (1 : ℝ), (one_pos : (0 : ℝ) < 1), (one_pos : (0 : ℝ) < 1), ?_, ?_⟩
  · intro (ε : ℝ) (hε : 0 < ε)
    refine ⟨(min 1 ε : ℝ), (lt_min one_pos hε : (0 : ℝ) < min 1 ε), fun (e : ℝ) (he : 0 < e) (hd : e < min 1 ε) => ?_⟩
    have h1 : e < 1 := lt_of_lt_of_le hd (min_le_left _ _)
    have h2 : e < ε := lt_of_lt_of_le hd (min_le_right _ _)
    have small : e ^ 2 ≤ ε * e := by nlinarith
    have up := Real.abs_exp_sub_one_sub_id_le (x := e) (by rw [abs_of_pos he]; exact h1.le)
    have down := Real.abs_exp_sub_one_sub_id_le (x := -e) (by rw [abs_neg, abs_of_pos he]; exact h1.le)
    refine ⟨near_of_abs ?_, near_of_abs ?_⟩
    · show |Real.exp (0 + e) - Real.exp 0 - 1 * Real.exp 0 * e| ≤ ε * 1 * Real.exp 0 * e
      rw [zero_add, Real.exp_zero, show Real.exp e - 1 - 1 * 1 * e = Real.exp e - 1 - e by ring]
      linarith
    · show |Real.exp 0 - Real.exp (0 - e) - 1 * Real.exp 0 * e| ≤ ε * 1 * Real.exp 0 * e
      rw [zero_sub, Real.exp_zero, show 1 - Real.exp (-e) - 1 * 1 * e = -(Real.exp (-e) - 1 - -e) by ring, abs_neg]
      have sq : (-e) ^ 2 = e ^ 2 := by ring
      linarith
  · intro (e : ℝ) (he : 0 < e) _
    rw [two_mul_eq_add]
    show Real.exp 0 + Real.exp 0 < Real.exp (0 + e) + Real.exp (0 - e)
    have up := Real.add_one_lt_exp he.ne'
    have down := Real.add_one_lt_exp (neg_ne_zero.mpr he.ne')
    rw [zero_add, zero_sub, Real.exp_zero]
    linarith

/-! ## Carrying pieces over from the fractions

Not used by this theory. A sheet with pieces on Reality Check's fractions can carry them to Mathlib's reals in one step
(`RealityCheck/Lift.lean`): it hands over the copy of the fractions inside the reals, `realEmbedding`, and every reading stays the same
number. Known mathematics (the rationals are an ordered subfield of the reals). -/

section Carry
open Goals Constructive

/-- A fraction, read as a real. -/
noncomputable def toR (x : Fraction) : ℝ := Fraction.cast (α := ℝ) x

theorem toR_natCast (n : Nat) : toR (OfNat.ofNat n : Fraction) = (n : ℝ) :=
  (Fraction.cast_ofNat (α := ℝ) n).trans (Lean.Grind.Semiring.ofNat_eq_natCast (α := ℝ) n)
theorem toR_zero : toR (0 : Fraction) = 0 := (toR_natCast 0).trans Nat.cast_zero
theorem toR_one : toR (1 : Fraction) = 1 := (toR_natCast 1).trans Nat.cast_one
theorem toR_lt {a b : Fraction} : toR a < toR b ↔ a < b := Fraction.cast_lt_iff (α := ℝ)

/-- **The fractions inside Mathlib's reals**: sums, products, 1 and order carry over, and below every real above 0 there is a fraction
above 0, one over a large enough whole number. -/
noncomputable def realEmbedding : FractionEmbedding reals.S where
  embed := toR
  map_add a b := Fraction.cast_add (α := ℝ) a b
  map_mul a b := Fraction.cast_mul (α := ℝ) a b
  map_one := toR_one
  lt_iff := toR_lt
  exists_below {ε} hε := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
    have whole : toR (ofInt (sc := fractionScalars) (m + 1)) = (((m + 1 : Int)) : ℝ) := Fraction.cast_intCast (α := ℝ) (m + 1)
    obtain ⟨w, hw⟩ : ∃ w : Fraction, toR w = (m : ℝ) + 1 := ⟨_, whole.trans (by simp)⟩
    have e : toR (1 / w) = 1 / ((m : ℝ) + 1) := by
      rw [show toR (1 / w) = toR 1 / toR w from Fraction.cast_div (α := ℝ) 1 w, toR_one, hw]
    exact ⟨1 / w, toR_lt.mp (by rw [toR_zero, e]; positivity), lt_of_eq_of_lt e hm⟩

/-- A quantum kit on the fractions, on the reals; only the survival curve is given anew. -/
noncomputable example (q : Quanta fractionScalars) (survival : q.Kind → ℝ → ℝ) : Quanta reals :=
  q.carry (sc := reals) realEmbedding survival
/-- A number derived on the fractions, derived on the reals. -/
noncomputable example {inputs : List Input} (d : Derived fractionScalars inputs) : Derived reals inputs :=
  d.carry (sc := reals) realEmbedding

end Carry

def theory : Theory := {
  name := "Steady universe (an outside sheet on Mathlib)", model := model, domains := [.cosmology],
  met := [⟨.K2, speeding_up⟩],
  answers := [
  { id := "K2", evidence := .proved, proofs := [``speeding_up],
    built := "the scale factor is e^t, the theory's one assumption; its growth now and its bend are worked out from it",
    note := "Should be met, and not choice-free: Mathlib's reals use choice." } ] }

end SteadyUniverse

def main : IO UInt32 := RealityCheck.run SteadyUniverse.theory

#reality_check_audit
