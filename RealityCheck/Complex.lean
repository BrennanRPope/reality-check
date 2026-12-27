import RealityCheck.Numbers

/-!
# A shared kit: complex numbers, as amplitudes

`Cx` is a number a + b·i with a and b in any commutative ring: the fractions (the Gaussian rationals), or the constructive
reals. It has the ring structure Lean's `grind` understands (`Lean.Grind.CommRing`), so a theory can use it as the
amplitudes of a quantum kit (`Quanta.Amp`) and prove ring identities about them. It has an i with i² = −1 (`Cx.I_mul_I`), a
conjugate, and a squared size |z|² = a² + b² that multiplies (`normSq_mul`). Where the parts have an order, it is never negative
(`normSq_nonneg`), and where that order can be decided, it is zero only for zero.

Then the two-path and two-state facts that goals Q1 to Q6 lean on, for any amplitudes of this kind:

- `normSq_add`: |z + w|² = |z|² + |w|² + an interference term, which can be of either sign;
- `dark`: z and −z each have size but together have none (a dark fringe);
- `mix_norm`: the two-state map (x, y) ↦ (a·x + b·y, −b̄·x + ā·y) multiplies the total squared size by
  |a|² + |b|², so it keeps total probability exactly when |a|² + |b|² = 1 (`mix_unitary`);
- `born_total`: for a unit pair, the two outcomes' probabilities add to 1.

Known mathematics. The kit hands over no model: a theory still has to build its own states, measurements and
probabilities and prove the goals for them.
-/

namespace RealityCheck

open Lean.Grind Constructive

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE OrderedFieldFacts.decLtOfDecLE

/-- A complex number, by its real and imaginary parts. -/
structure Cx (α : Type) where
  re : α
  im : α
  deriving DecidableEq, Repr

namespace Cx

section Ring
-- The arithmetic needs only a commutative ring for the parts: the fractions, or the constructive reals.
variable {α : Type} [CommRing α]

theorem ext' {z w : Cx α} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp only at h1 h2; subst h1; subst h2; rfl

def ofScalar (r : α) : Cx α := ⟨r, 0⟩
/-- The imaginary unit. -/
def I : Cx α := ⟨0, 1⟩
def add (z w : Cx α) : Cx α := ⟨z.re + w.re, z.im + w.im⟩
def mul (z w : Cx α) : Cx α := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def neg (z : Cx α) : Cx α := ⟨-z.re, -z.im⟩
def sub (z w : Cx α) : Cx α := ⟨z.re - w.re, z.im - w.im⟩
/-- The conjugate a − b·i. -/
def conj (z : Cx α) : Cx α := ⟨z.re, -z.im⟩
/-- The squared size a² + b². -/
def normSq (z : Cx α) : α := z.re * z.re + z.im * z.im

instance : Add (Cx α) := ⟨add⟩
instance : Mul (Cx α) := ⟨mul⟩
instance : Neg (Cx α) := ⟨neg⟩
instance : Sub (Cx α) := ⟨sub⟩
instance : NatCast (Cx α) := ⟨fun n => ofScalar (n : α)⟩
instance : IntCast (Cx α) := ⟨fun n => ofScalar (n : α)⟩
instance (n : Nat) : OfNat (Cx α) n := ⟨ofScalar (OfNat.ofNat n)⟩
instance : SMul Nat (Cx α) := ⟨fun n z => ofScalar (n : α) * z⟩
instance : SMul Int (Cx α) := ⟨fun n z => ofScalar (n : α) * z⟩

def npow (z : Cx α) : Nat → Cx α
  | 0 => 1
  | n + 1 => npow z n * z

instance : HPow (Cx α) Nat (Cx α) := ⟨npow⟩

@[simp] theorem add_re (z w : Cx α) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : Cx α) : (z + w).im = z.im + w.im := rfl
@[simp] theorem mul_re (z w : Cx α) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : Cx α) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem neg_re (z : Cx α) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : Cx α) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : Cx α) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : Cx α) : (z - w).im = z.im - w.im := rfl
@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : Cx α).re = OfNat.ofNat n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : Cx α).im = 0 := rfl
@[simp] theorem natCast_re (n : Nat) : ((n : Cx α)).re = (n : α) := rfl
@[simp] theorem natCast_im (n : Nat) : ((n : Cx α)).im = 0 := rfl
@[simp] theorem intCast_re (n : Int) : ((n : Cx α)).re = (n : α) := rfl
@[simp] theorem intCast_im (n : Int) : ((n : Cx α)).im = 0 := rfl
@[simp] theorem ofScalar_re (r : α) : (ofScalar r).re = r := rfl
@[simp] theorem ofScalar_im (r : α) : (ofScalar r).im = 0 := rfl
@[simp] theorem conj_re (z : Cx α) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : Cx α) : (conj z).im = -z.im := rfl

theorem zero_re : (0 : Cx α).re = 0 := rfl
theorem zero_im : (0 : Cx α).im = 0 := rfl
theorem one_re : (1 : Cx α).re = 1 := rfl
theorem one_im : (1 : Cx α).im = 0 := rfl

instance : Lean.Grind.Semiring (Cx α) where
  add_zero z := ext' (by show z.re + 0 = z.re; constructive_arith) (by show z.im + 0 = z.im; constructive_arith)
  add_comm z w := ext' (by simp; constructive_arith) (by simp; constructive_arith)
  add_assoc z w v := ext' (by simp; constructive_arith) (by simp; constructive_arith)
  mul_assoc z w v := ext' (by simp; constructive_arith) (by simp; constructive_arith)
  mul_one z := ext' (by show z.re * 1 - z.im * 0 = z.re; constructive_arith) (by show z.re * 0 + z.im * 1 = z.im; constructive_arith)
  one_mul z := ext' (by show 1 * z.re - 0 * z.im = z.re; constructive_arith) (by show 1 * z.im + 0 * z.re = z.im; constructive_arith)
  left_distrib z w v := ext' (by simp; constructive_arith) (by simp; constructive_arith)
  right_distrib z w v := ext' (by simp; constructive_arith) (by simp; constructive_arith)
  zero_mul z := ext' (by show 0 * z.re - 0 * z.im = 0; constructive_arith) (by show 0 * z.im + 0 * z.re = 0; constructive_arith)
  mul_zero z := ext' (by show z.re * 0 - z.im * 0 = 0; constructive_arith) (by show z.re * 0 + z.im * 0 = 0; constructive_arith)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ a := ext' (by
    show (OfNat.ofNat (a + 1) : α) = OfNat.ofNat a + 1; exact Semiring.ofNat_succ a) (by
    show (0 : α) = 0 + 0; constructive_arith)
  ofNat_eq_natCast n := ext' (Semiring.ofNat_eq_natCast n) rfl
  nsmul_eq_natCast_mul _ _ := rfl

instance : Lean.Grind.Ring (Cx α) where
  neg_add_cancel z := ext' (by show -z.re + z.re = 0; constructive_arith) (by show -z.im + z.im = 0; constructive_arith)
  sub_eq_add_neg z w := ext' (by simp; constructive_arith) (by simp; constructive_arith)
  neg_zsmul i z := ext' (by
    show ((-i : Int) : α) * z.re - 0 * z.im = -((i : α) * z.re - 0 * z.im)
    rw [Ring.intCast_neg]; constructive_arith) (by
    show ((-i : Int) : α) * z.im + 0 * z.re = -((i : α) * z.im + 0 * z.re)
    rw [Ring.intCast_neg]; constructive_arith)
  zsmul_natCast_eq_nsmul n z := congrArg (· * z) (ext' (OrderedFieldFacts.intCast_natCast n) rfl)
  intCast_ofNat n := ext' (Ring.intCast_ofNat n) rfl
  intCast_neg i := ext' (by show ((-i : Int) : α) = -(i : α); rw [Ring.intCast_neg]) (by
    show (0 : α) = -0; constructive_arith)

instance : Lean.Grind.CommRing (Cx α) where
  mul_comm z w := ext' (by simp; constructive_arith) (by simp; constructive_arith)

theorem ofScalar_add (a b : α) : ofScalar (a + b) = ofScalar a + ofScalar b := ext' rfl (by show (0 : α) = 0 + 0; constructive_ring)
theorem ofScalar_neg (a : α) : ofScalar (-a) = -ofScalar a := ext' rfl (by show (0 : α) = -0; constructive_ring)
theorem ofScalar_mul (a b : α) : ofScalar (a * b) = ofScalar a * ofScalar b :=
  ext' (by show a * b = a * b - 0 * 0; constructive_ring) (by show (0 : α) = a * 0 + 0 * b; constructive_ring)

/-- i² = −1. -/
theorem I_mul_I : (I : Cx α) * I = -1 := ext' (by show (0:α) * 0 - 1 * 1 = -1; constructive_arith) (by show (0:α) * 1 + 1 * 0 = -0; constructive_arith)

/-- Squared sizes multiply: |z·w|² = |z|²·|w|². -/
theorem normSq_mul (z w : Cx α) : normSq (z * w) = normSq z * normSq w := by
  unfold normSq; simp; constructive_arith

/-- z times its conjugate is its squared size. -/
theorem mul_conj (z : Cx α) : z * conj z = ofScalar (normSq z) := ext' (by unfold normSq; simp; constructive_arith) (by simp; constructive_arith)

theorem conj_add (z w : Cx α) : conj (z + w) = conj z + conj w := ext' (by simp) (by simp; constructive_ring)
theorem conj_mul (z w : Cx α) : conj (z * w) = conj z * conj w := ext' (by simp; constructive_ring) (by simp; constructive_ring)

theorem normSq_conj (z : Cx α) : normSq (conj z) = normSq z := by unfold normSq; simp; constructive_arith
theorem normSq_neg (z : Cx α) : normSq (-z) = normSq z := by unfold normSq; simp; constructive_arith
theorem normSq_ofScalar (r : α) : normSq (ofScalar r) = r * r := by unfold normSq; simp; constructive_arith
theorem normSq_zero : normSq (0 : Cx α) = 0 := by unfold normSq; rw [zero_re, zero_im]; constructive_arith
theorem normSq_one : normSq (1 : Cx α) = 1 := by unfold normSq; rw [one_re, one_im]; constructive_arith
theorem normSq_I : normSq (I : Cx α) = 1 := by unfold normSq I; constructive_arith

/-- Two paths: |z + w|² is |z|² + |w|² plus the interference term 2·Re(z·w̄). -/
theorem normSq_add (z w : Cx α) : normSq (z + w) = normSq z + normSq w + 2 * (z * conj w).re := by
  unfold normSq; simp; constructive_arith

/-- The two-state map (x, y) ↦ (a·x + b·y, −b̄·x + ā·y) multiplies the total squared size by |a|² + |b|². -/
theorem mix_norm (a b x y : Cx α) :
    normSq (a * x + b * y) + normSq (-(conj b) * x + conj a * y) = (normSq a + normSq b) * (normSq x + normSq y) := by
  unfold normSq; simp; constructive_arith

/-- So with |a|² + |b|² = 1 it keeps total probability: a reversible (unitary) step on two states. -/
theorem mix_unitary (a b x y : Cx α) (h : normSq a + normSq b = 1) :
    normSq (a * x + b * y) + normSq (-(conj b) * x + conj a * y) = normSq x + normSq y := by
  rw [mix_norm, h]; constructive_arith

end Ring

/-- A squared size is never negative. -/
theorem normSq_nonneg {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α] (z : Cx α) : 0 ≤ normSq z :=
  ConstructiveOrderedField.add_nonneg (ConstructiveOrderedField.mul_self_nonneg z.re)
    (ConstructiveOrderedField.mul_self_nonneg z.im)

section Order
-- Any ordered field whose order can be decided, such as the fractions.
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]

/-- Only zero has squared size zero. -/
theorem normSq_eq_zero (z : Cx α) (h : normSq z = 0) : z = 0 := by
  have a := OrderedFieldFacts.mul_self_nonneg z.re; have b := OrderedFieldFacts.mul_self_nonneg z.im
  unfold normSq at h
  have ha : z.re * z.re = 0 := by constructive_arith
  have hb : z.im * z.im = 0 := by constructive_arith
  have r0 : z.re = 0 := by cases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero ha <;> assumption
  have i0 : z.im = 0 := by cases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero hb <;> assumption
  exact ext' r0 i0

/-- A dark fringe: z and −z each have size, and together they have none. -/
theorem dark (z : Cx α) (h : z ≠ 0) : 0 < normSq z ∧ 0 < normSq (-z) ∧ normSq (z + -z) = 0 := by
  have hn := normSq_nonneg z
  have hz : normSq z ≠ 0 := fun e => h (normSq_eq_zero z e)
  refine ⟨by constructive_arith, by rw [normSq_neg]; constructive_arith, ?_⟩
  unfold normSq; simp; constructive_arith

/-- The Born rule's total: for a unit pair (x, y), the two outcomes' probabilities |x|² and |y|² are each between
0 and 1 and add to 1. -/
theorem born_total (x y : Cx α) (h : normSq x + normSq y = 1) :
    0 ≤ normSq x ∧ normSq x ≤ 1 ∧ 0 ≤ normSq y ∧ normSq y ≤ 1 := by
  have := normSq_nonneg x; have := normSq_nonneg y
  refine ⟨by constructive_arith, by constructive_arith, by constructive_arith, by constructive_arith⟩

/-- A ring identity in amplitudes, proved by `grind` through the instance above: a check that the kit can be used
as a theory's amplitudes. -/
example (z w : Cx α) : (z + w) * (z - w) = z * z - w * w := by constructive_arith

end Order

end Cx

end RealityCheck
