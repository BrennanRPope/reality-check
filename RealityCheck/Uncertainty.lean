import RealityCheck.Complex

/-!
# The uncertainty bound from the rules of an inner product alone

Give a theory states that add and scale, an inner product with the usual four rules (`InnerProduct`), and two observables
x and p with ⟨xs|ps⟩ − ⟨ps|xs⟩ = i·ħ in a unit state s. Then the spreads of x and p in s multiply to at least ħ/2. The
picture: take the parts of xs and ps off their means, u and v. The means drop out of the difference, so
⟨u|v⟩ − ⟨v|u⟩ is still iħ, which makes the imaginary part of ⟨u|v⟩ ħ/2; and an inner product can't be larger than the two
lengths multiplied (`cauchy_schwarz`).

The numbers are any ordered field whose order can be decided, the fractions among them: no square root and no limit is
taken, since the spreads are kept squared. Known mathematics (Cauchy and Schwarz; Robertson 1929). Core Lean only.
-/

namespace RealityCheck

open Lean.Grind Constructive

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE OrderedFieldFacts.decLtOfDecLE

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]

/-- States that add and scale, and an inner product: linear on the right, the conjugate when the two sides swap, and
never below zero for a state with itself. -/
structure InnerProduct (α S : Type) [Field α] [LE α] where
  add : S → S → S
  smul : Cx α → S → S
  inner : S → S → Cx α
  inner_add : ∀ s t u, inner s (add t u) = inner s t + inner s u
  inner_smul : ∀ s a t, inner s (smul a t) = a * inner s t
  inner_conj : ∀ s t, inner t s = Cx.conj (inner s t)
  inner_nonneg : ∀ s, 0 ≤ (inner s s).re

namespace InnerProduct
open Cx

theorem conj_add (z w : Cx α) : conj (z + w) = conj z + conj w := ext' (by simp) (by simp; constructive_ring)
theorem conj_mul (z w : Cx α) : conj (z * w) = conj z * conj w := ext' (by simp; constructive_ring) (by simp; constructive_ring)
theorem conj_conj (z : Cx α) : conj (conj z) = z := ext' (by simp) (by simp; constructive_ring)

variable {S : Type} (H : InnerProduct α S)

theorem add_inner (s t u : S) : H.inner (H.add s t) u = H.inner s u + H.inner t u := by
  rw [H.inner_conj u, H.inner_add, conj_add, ← H.inner_conj, ← H.inner_conj]
theorem smul_inner (a : Cx α) (s u : S) : H.inner (H.smul a s) u = conj a * H.inner s u := by
  rw [H.inner_conj u, H.inner_smul, conj_mul, ← H.inner_conj]

/-- A state's inner product with itself is a plain number. -/
theorem self_im (s : S) : (H.inner s s).im = 0 := by
  have h := congrArg Cx.im (H.inner_conj s s)
  have h : (H.inner s s).im = -(H.inner s s).im := h
  constructive_linarith

theorem self_eq (s : S) : H.inner s s = ofScalar (H.inner s s).re := ext' rfl (H.self_im s)

/-- ⟨a·s + b·t | a·s + b·t⟩, multiplied out. -/
theorem combo (a b : Cx α) (s t : S) : (H.inner (H.add (H.smul a s) (H.smul b t)) (H.add (H.smul a s) (H.smul b t))).re
    = normSq a * (H.inner s s).re + normSq b * (H.inner t t).re + 2 * (conj a * b * H.inner s t).re := by
  have e := H.inner_conj s t; have i1 := H.self_im s; have i2 := H.self_im t
  rw [H.inner_add, H.inner_smul, H.inner_smul, H.add_inner, H.add_inner, H.smul_inner, H.smul_inner, H.smul_inner,
    H.smul_inner, e]
  generalize H.inner s s = p at *; generalize H.inner t t = q at *; generalize H.inner s t = z at *
  unfold normSq; simp [i1, i2]; constructive_ring

/-- **Cauchy and Schwarz**: |⟨u|v⟩|² ≤ ⟨u|u⟩·⟨v|v⟩. If it failed, some mix of u and v would have a length below zero. -/
theorem cauchy_schwarz (u v : S) : normSq (H.inner u v) ≤ (H.inner u u).re * (H.inner v v).re := by
  have hu := H.inner_nonneg u; have hv := H.inner_nonneg v
  if h : normSq (H.inner u v) ≤ (H.inner u u).re * (H.inner v v).re then exact h
  else
    have h := OrderedFieldFacts.lt_of_not_le h
    -- with A = ⟨u|u⟩, B = ⟨v|v⟩, Z = |z|² for z = ⟨u|v⟩, the mix −(B + Z)z·u + Z(A + 1)·v has the squared length
    -- Z(AB − Z)(B + AZ + 2Z), so AB can't be below Z
    have m := H.inner_nonneg (H.add
      (H.smul (-(ofScalar ((H.inner v v).re + normSq (H.inner u v)) * H.inner u v)) u)
      (H.smul (ofScalar (normSq (H.inner u v) * ((H.inner u u).re + 1))) v))
    rw [H.combo, normSq_neg, normSq_mul, normSq_ofScalar, normSq_ofScalar] at m
    have e : ∀ (z : Cx α) (c d : α), (conj (-(ofScalar c * z)) * ofScalar d * z).re = -(c * d * normSq z) := by
      intro z c d; unfold normSq; simp; constructive_ring
    rw [e] at m
    have hz := normSq_nonneg (H.inner u v)
    generalize normSq (H.inner u v) = Z at *; generalize (H.inner u u).re = A at *; generalize (H.inner v v).re = B at *
    have hAB := OrderedFieldFacts.mul_nonneg hu hv
    have Zp : 0 < Z := by constructive_linarith
    have AZ := OrderedFieldFacts.mul_nonneg hu hz
    have k := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos Zp (OrderedFieldFacts.sub_pos_of_lt h))
      (show 0 < B + A * Z + 2 * Z by constructive_linarith)
    have r : (B + Z) * (B + Z) * Z * A + Z * (A + 1) * (Z * (A + 1)) * B + 2 * -((B + Z) * (Z * (A + 1)) * Z)
        = -(Z * (Z - A * B) * (B + A * Z + 2 * Z)) := by constructive_ring
    rw [r] at m
    generalize Z * (Z - A * B) * (B + A * Z + 2 * Z) = X at *
    exact absurd (OrderedFieldFacts.lt_irrefl X) (fun c => c (by constructive_linarith))

/-! ## The spreads -/

/-- The part of a state off its mean: xs − ⟨s|xs⟩·s. -/
def off (y s : S) : S := H.add y (H.smul (-(H.inner s y)) s)

/-- For an observable y = xs in a unit state (⟨s|y⟩ a plain number, `hr`), ⟨u|v⟩ drops only the means multiplied. -/
theorem off_inner (s y z : S) (unit : H.inner s s = 1) :
    H.inner (H.off y s) (H.off z s) = H.inner y z - H.inner y s * H.inner s z := by
  unfold off
  rw [H.inner_add, H.inner_smul, H.add_inner, H.add_inner, H.smul_inner, H.smul_inner, unit]
  have e := H.inner_conj s y
  rw [e, show conj (-(H.inner s y)) = -conj (H.inner s y) from ext' (by simp) (by simp)]
  constructive_ring

/-- The squared spread is at most the squared length of xs. -/
theorem off_le (s y : S) (unit : H.inner s s = 1) : (H.inner (H.off y s) (H.off y s)).re ≤ (H.inner y y).re := by
  rw [H.off_inner s y y unit, H.inner_conj s y]
  have h := normSq_nonneg (H.inner s y)
  have e : (conj (H.inner s y) * H.inner s y).re = normSq (H.inner s y) := by unfold normSq; simp; constructive_ring
  show (H.inner y y).re - (conj (H.inner s y) * H.inner s y).re ≤ _
  rw [e]; constructive_linarith

/-- **The uncertainty bound**: if ⟨xs|ps⟩ − ⟨ps|xs⟩ = i·ħ in a unit state s, with both means plain numbers, then
ħ²/4 ≤ (spread of x)²·(spread of p)², written ħ² ≤ 4·U·V. -/
theorem robertson (s y z : S) (hbar : α) (unit : H.inner s s = 1) (hy : (H.inner s y).im = 0) (hz : (H.inner s z).im = 0)
    (gap : H.inner y z - H.inner z y = I * ofScalar hbar) :
    hbar * hbar ≤ 4 * ((H.inner (H.off y s) (H.off y s)).re * (H.inner (H.off z s) (H.off z s)).re) := by
  have cs := H.cauchy_schwarz (H.off y s) (H.off z s)
  -- the imaginary part of ⟨u|v⟩ is ħ/2: the means' product is a plain number
  have im : 2 * (H.inner (H.off y s) (H.off z s)).im = hbar := by
    rw [H.off_inner s y z unit, H.inner_conj s y]
    have g := congrArg Cx.im gap
    rw [H.inner_conj y z] at g
    generalize H.inner y z = w at *; generalize H.inner s y = a at *; generalize H.inner s z = b at *
    have g : w.im - -w.im = 0 * 0 + 1 * hbar := g
    show 2 * (w.im - (a.re * b.im + -a.im * b.re)) = hbar
    rw [hy, hz, show 2 * (w.im - (a.re * 0 + -0 * b.re)) = w.im - -w.im by constructive_ring, g]; constructive_ring
  generalize H.inner (H.off y s) (H.off z s) = w at *
  have r := OrderedFieldFacts.mul_self_nonneg w.re
  have n : normSq w = w.re * w.re + w.im * w.im := rfl
  rw [n] at cs
  rw [← im, show 2 * w.im * (2 * w.im) = 4 * (w.im * w.im) by constructive_ring]
  generalize w.im * w.im = q at *; generalize w.re * w.re = q' at *
  generalize (H.inner (H.off y s) (H.off y s)).re * (H.inner (H.off z s) (H.off z s)).re = Q at *
  constructive_linarith

end InnerProduct
end RealityCheck
