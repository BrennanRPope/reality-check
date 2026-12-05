/-!
# A shared kit: complex numbers with rational parts, as amplitudes

`Cx` is a number a + b·i with a and b rational (the Gaussian rationals), with the ring structure Lean's `grind`
understands (`Lean.Grind.CommRing`), so a theory can use it as the amplitudes of a quantum kit (`Quanta.Amp`) and
prove ring identities about them with `grind`. It has an i with i² = −1 (`Cx.I_mul_I`), a conjugate, and a squared
size |z|² = a² + b² that is never negative, is zero only for zero, and multiplies (`normSq_mul`).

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

/-- A complex number with rational real and imaginary parts. -/
structure Cx where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

namespace Cx

theorem ext' {z w : Cx} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp only at h1 h2; subst h1; subst h2; rfl

def ofRat (r : Rat) : Cx := ⟨r, 0⟩
/-- The imaginary unit. -/
def I : Cx := ⟨0, 1⟩
def add (z w : Cx) : Cx := ⟨z.re + w.re, z.im + w.im⟩
def mul (z w : Cx) : Cx := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def neg (z : Cx) : Cx := ⟨-z.re, -z.im⟩
def sub (z w : Cx) : Cx := ⟨z.re - w.re, z.im - w.im⟩
/-- The conjugate a − b·i. -/
def conj (z : Cx) : Cx := ⟨z.re, -z.im⟩
/-- The squared size a² + b². -/
def normSq (z : Cx) : Rat := z.re * z.re + z.im * z.im

instance : Add Cx := ⟨add⟩
instance : Mul Cx := ⟨mul⟩
instance : Neg Cx := ⟨neg⟩
instance : Sub Cx := ⟨sub⟩
instance : NatCast Cx := ⟨fun n => ofRat (((n : Int) : Rat))⟩
instance : IntCast Cx := ⟨fun n => ofRat (n : Rat)⟩
instance (n : Nat) : OfNat Cx n := ⟨ofRat (((n : Int) : Rat))⟩
instance : SMul Nat Cx := ⟨fun n z => ofRat (((n : Int) : Rat)) * z⟩
instance : SMul Int Cx := ⟨fun n z => ofRat (n : Rat) * z⟩

def npow (z : Cx) : Nat → Cx
  | 0 => 1
  | n + 1 => npow z n * z

instance : HPow Cx Nat Cx := ⟨npow⟩

@[simp] theorem add_re (z w : Cx) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : Cx) : (z + w).im = z.im + w.im := rfl
@[simp] theorem mul_re (z w : Cx) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : Cx) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem neg_re (z : Cx) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : Cx) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : Cx) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : Cx) : (z - w).im = z.im - w.im := rfl
@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : Cx).re = ((n : Int) : Rat) := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : Cx).im = 0 := rfl
@[simp] theorem natCast_re (n : Nat) : ((n : Cx)).re = ((n : Int) : Rat) := rfl
@[simp] theorem natCast_im (n : Nat) : ((n : Cx)).im = 0 := rfl
@[simp] theorem intCast_re (n : Int) : ((n : Cx)).re = (n : Rat) := rfl
@[simp] theorem intCast_im (n : Int) : ((n : Cx)).im = 0 := rfl
@[simp] theorem ofRat_re (r : Rat) : (ofRat r).re = r := rfl
@[simp] theorem ofRat_im (r : Rat) : (ofRat r).im = 0 := rfl
@[simp] theorem conj_re (z : Cx) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : Cx) : (conj z).im = -z.im := rfl

theorem zero_re : (0 : Cx).re = 0 := rfl
theorem zero_im : (0 : Cx).im = 0 := rfl
theorem one_re : (1 : Cx).re = 1 := rfl
theorem one_im : (1 : Cx).im = 0 := rfl

instance : Lean.Grind.Semiring Cx where
  add_zero z := ext' (by show z.re + 0 = z.re; grind) (by show z.im + 0 = z.im; grind)
  add_comm z w := ext' (by simp; grind) (by simp; grind)
  add_assoc z w v := ext' (by simp; grind) (by simp; grind)
  mul_assoc z w v := ext' (by simp; grind) (by simp; grind)
  mul_one z := ext' (by show z.re * 1 - z.im * 0 = z.re; grind) (by show z.re * 0 + z.im * 1 = z.im; grind)
  one_mul z := ext' (by show 1 * z.re - 0 * z.im = z.re; grind) (by show 1 * z.im + 0 * z.re = z.im; grind)
  left_distrib z w v := ext' (by simp; grind) (by simp; grind)
  right_distrib z w v := ext' (by simp; grind) (by simp; grind)
  zero_mul z := ext' (by show 0 * z.re - 0 * z.im = 0; grind) (by show 0 * z.im + 0 * z.re = 0; grind)
  mul_zero z := ext' (by show z.re * 0 - z.im * 0 = 0; grind) (by show z.re * 0 + z.im * 0 = 0; grind)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ a := ext' (by
    show (((a + 1 : Nat) : Int) : Rat) = ((a : Int) : Rat) + 1
    rw [show ((a + 1 : Nat) : Int) = (a : Int) + 1 from rfl, Rat.intCast_add]; rfl) (by
    show (0 : Rat) = 0 + 0; grind)
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl

instance : Lean.Grind.Ring Cx where
  neg_add_cancel z := ext' (by show -z.re + z.re = 0; grind) (by show -z.im + z.im = 0; grind)
  sub_eq_add_neg z w := ext' (by simp; grind) (by simp; grind)
  neg_zsmul i z := ext' (by
    show ((-i : Int) : Rat) * z.re - 0 * z.im = -((i : Rat) * z.re - 0 * z.im)
    rw [Rat.intCast_neg]; grind) (by
    show ((-i : Int) : Rat) * z.im + 0 * z.re = -((i : Rat) * z.im + 0 * z.re)
    rw [Rat.intCast_neg]; grind)
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg i := ext' (by show ((-i : Int) : Rat) = -(i : Rat); rw [Rat.intCast_neg]) (by
    show (0 : Rat) = -0; grind)

instance : Lean.Grind.CommRing Cx where
  mul_comm z w := ext' (by simp; grind) (by simp; grind)

/-- i² = −1. -/
theorem I_mul_I : I * I = -1 := ext' (by show (0:Rat) * 0 - 1 * 1 = -1; grind) (by show (0:Rat) * 1 + 1 * 0 = -0; grind)

theorem sq_nn (r : Rat) : 0 ≤ r * r := by
  rcases (@Rat.le_total 0 r) with h | h
  · exact Rat.mul_nonneg h h
  · have h1 : 0 ≤ -r := by grind
    have := Rat.mul_nonneg h1 h1
    grind

/-- A squared size is never negative. -/
theorem normSq_nonneg (z : Cx) : 0 ≤ normSq z := by
  have := sq_nn z.re; have := sq_nn z.im; unfold normSq; grind

/-- Squared sizes multiply: |z·w|² = |z|²·|w|². -/
theorem normSq_mul (z w : Cx) : normSq (z * w) = normSq z * normSq w := by
  unfold normSq; simp; grind

/-- Only zero has squared size zero. -/
theorem normSq_eq_zero (z : Cx) (h : normSq z = 0) : z = 0 := by
  have a := sq_nn z.re; have b := sq_nn z.im
  unfold normSq at h
  have ha : z.re * z.re = 0 := by grind
  have hb : z.im * z.im = 0 := by grind
  have r0 : z.re = 0 := by cases Rat.mul_eq_zero.mp ha <;> assumption
  have i0 : z.im = 0 := by cases Rat.mul_eq_zero.mp hb <;> assumption
  exact ext' r0 i0

/-- z times its conjugate is its squared size. -/
theorem mul_conj (z : Cx) : z * conj z = ofRat (normSq z) := ext' (by unfold normSq; simp; grind) (by simp; grind)

theorem normSq_conj (z : Cx) : normSq (conj z) = normSq z := by unfold normSq; simp; grind
theorem normSq_neg (z : Cx) : normSq (-z) = normSq z := by unfold normSq; simp; grind
theorem normSq_ofRat (r : Rat) : normSq (ofRat r) = r * r := by unfold normSq; simp; grind
theorem normSq_one : normSq 1 = 1 := by unfold normSq; rw [one_re, one_im]; grind
theorem normSq_I : normSq I = 1 := by unfold normSq I; grind

/-- Two paths: |z + w|² is |z|² + |w|² plus the interference term 2·Re(z·w̄). -/
theorem normSq_add (z w : Cx) : normSq (z + w) = normSq z + normSq w + 2 * (z * conj w).re := by
  unfold normSq; simp; grind

/-- A dark fringe: z and −z each have size, and together they have none. -/
theorem dark (z : Cx) (h : z ≠ 0) : 0 < normSq z ∧ 0 < normSq (-z) ∧ normSq (z + -z) = 0 := by
  have hn := normSq_nonneg z
  have hz : normSq z ≠ 0 := fun e => h (normSq_eq_zero z e)
  refine ⟨by grind, by rw [normSq_neg]; grind, ?_⟩
  unfold normSq; simp; grind

/-- The two-state map (x, y) ↦ (a·x + b·y, −b̄·x + ā·y) multiplies the total squared size by |a|² + |b|². -/
theorem mix_norm (a b x y : Cx) :
    normSq (a * x + b * y) + normSq (-(conj b) * x + conj a * y) = (normSq a + normSq b) * (normSq x + normSq y) := by
  unfold normSq; simp; grind

/-- So with |a|² + |b|² = 1 it keeps total probability: a reversible (unitary) step on two states. -/
theorem mix_unitary (a b x y : Cx) (h : normSq a + normSq b = 1) :
    normSq (a * x + b * y) + normSq (-(conj b) * x + conj a * y) = normSq x + normSq y := by
  rw [mix_norm, h]; grind

/-- The Born rule's total: for a unit pair (x, y), the two outcomes' probabilities |x|² and |y|² are each between
0 and 1 and add to 1. -/
theorem born_total (x y : Cx) (h : normSq x + normSq y = 1) :
    0 ≤ normSq x ∧ normSq x ≤ 1 ∧ 0 ≤ normSq y ∧ normSq y ≤ 1 := by
  have := normSq_nonneg x; have := normSq_nonneg y
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- A ring identity in amplitudes, proved by `grind` through the instance above: a check that the kit can be used
as a theory's amplitudes. -/
example (z w : Cx) : (z + w) * (z - w) = z * z - w * w := by grind

end Cx

end RealityCheck
