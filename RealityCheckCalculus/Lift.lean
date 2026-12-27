import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import RealityCheck.Lift
import RealityCheckCalculus.Reals

/-!
# Calculus layer: carrying a rational kit to Mathlib's reals

`RealityCheck/Lift.lean` carries a kit on the fractions to any numbers that hold a copy of them, goal by goal. This file hands
over that copy inside Mathlib's reals (`realEmbedding`): every reading is the same rational, read as a real. The proofs about
the goals are the shared ones, used here at the reals; nothing here scores anything and nothing is assumed.
Known mathematics (the rationals sit inside the reals as an ordered subfield).
-/

namespace RealityCheck

open Goals Constructive

/-- A rational reading, read as a real. -/
noncomputable def toR (x : fractionScalars.S) : ℝ := Fraction.cast (α := ℝ) x

/-- The fractions sit inside the reals as they are: order, sums, products and quotients all carry over
(`Fraction.cast_add` and the rest, choice-free facts about any ordered field, read at ℝ). -/
theorem toR_le {a b : fractionScalars.S} : toR a ≤ toR b ↔ a ≤ b := Fraction.cast_le_iff (α := ℝ)
theorem toR_lt {a b : fractionScalars.S} : toR a < toR b ↔ a < b := Fraction.cast_lt_iff (α := ℝ)
theorem toR_natCast (n : Nat) : toR (OfNat.ofNat n : Fraction) = (n : ℝ) :=
  (Fraction.cast_ofNat (α := ℝ) n).trans (Lean.Grind.Semiring.ofNat_eq_natCast (α := ℝ) n)
@[simp, push_cast] theorem toR_zero : toR (0 : Fraction) = 0 := (toR_natCast 0).trans Nat.cast_zero

theorem toR_inj {a b : fractionScalars.S} : toR a = toR b ↔ a = b := Fraction.cast_inj (α := ℝ)

-- stated on `Fraction`, not `fractionScalars.S` (the same type), so that `simp` finds them on a sheet's own pieces
@[simp, push_cast] theorem toR_add (a b : Fraction) : toR (a + b) = toR a + toR b := Fraction.cast_add a b
@[simp, push_cast] theorem toR_sub (a b : Fraction) : toR (a - b) = toR a - toR b := Fraction.cast_sub a b
@[simp, push_cast] theorem toR_mul (a b : Fraction) : toR (a * b) = toR a * toR b := Fraction.cast_mul a b
@[simp, push_cast] theorem toR_div (a b : Fraction) : toR (a / b) = toR a / toR b := Fraction.cast_div a b
@[simp, push_cast] theorem toR_neg (a : Fraction) : toR (-a) = -toR a := Fraction.cast_neg a
theorem toR_inv (a : Fraction) : toR a⁻¹ = (toR a)⁻¹ := Fraction.cast_inv a
theorem toR_ofInt (n : Int) : toR (ofInt n) = (ofInt n : realScalars.S) := Fraction.cast_intCast (α := ℝ) n
@[simp, push_cast] theorem toR_one : toR (1 : Fraction) = 1 := (toR_natCast 1).trans Nat.cast_one
@[simp, push_cast] theorem toR_ofNat (n : Nat) [n.AtLeastTwo] : toR (no_index (OfNat.ofNat n : Fraction)) = (OfNat.ofNat n : ℝ) :=
  toR_natCast n

/-- The fractions inside Mathlib's reals. -/
noncomputable def realEmbedding : FractionEmbedding realScalars.S where
  embed := toR
  map_add := toR_add
  map_mul := toR_mul
  map_one := toR_one
  lt_iff := toR_lt
  exists_below {ε} hε := by
    -- 1/(m + 1) is a fraction below ε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
    have e : toR (1 / ofInt (m + 1)) = 1 / ((m : ℝ) + 1) := by
      rw [toR_div, toR_one, toR_ofInt, ofInt_real]; push_cast; rfl
    exact ⟨1 / ofInt (m + 1), toR_lt.mp (by rw [toR_zero, e]; positivity), lt_of_eq_of_lt e hm⟩

/-- A `Quanta` kit on the fractions carried to the reals. -/
noncomputable def Quanta.toReals (q : Quanta fractionScalars) (survival : q.Kind → ℝ → ℝ) : Quanta realScalars :=
  q.carry (sc := realScalars) realEmbedding survival

/-- A `Thermo` kit on the fractions carried to the reals. -/
noncomputable def Thermo.toReals (t : Thermo fractionScalars) (eraseHeat : ℝ → ℝ) : Thermo realScalars :=
  t.carry (sc := realScalars) eraseHeat

/-- A derived number carried to the reals. -/
def Derived.toReals {inputs : List Input} (d : Derived fractionScalars inputs) : Derived realScalars inputs :=
  { key := d.key, formula := d.formula, note := d.note, proof := (d.carry (sc := realScalars) realEmbedding).proof }

end RealityCheck
