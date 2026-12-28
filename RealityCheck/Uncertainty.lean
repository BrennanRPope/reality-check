import RealityCheck.Complex
import RealityCheck.Slope

/-!
# The uncertainty bound from the rules of an inner product alone

Give a theory states that add and scale, an inner product with the usual four rules (`InnerProduct`), and two observables
x and p with ⟨xs|ps⟩ − ⟨ps|xs⟩ = i·ħ in a unit state s. Then the spreads of x and p in s multiply to at least ħ/2. The
picture: take the parts of xs and ps off their means, u and v. The means drop out of the difference, so
⟨u|v⟩ − ⟨v|u⟩ is still iħ, which makes the imaginary part of ⟨u|v⟩ ħ/2; and an inner product can't be larger than the two
lengths multiplied (`cauchy_schwarz`).

The spreads may be taken about any two centres, not only the means (`about_bound`); the means give the smallest ones.

The numbers are any that a theory can bring (`ConstructiveOrderedField`), the fractions and the constructive reals among them: no
square root and no limit is taken, since the spreads are kept squared. Known mathematics (Cauchy and Schwarz; Robertson 1929). Core Lean only.
-/

namespace RealityCheck

open Lean.Grind Constructive ConstructiveOrderedField

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]

/-- States that add and scale, and an inner product: linear on the right, the conjugate when the two sides swap, and
never below zero for a state with itself. -/
structure InnerProduct (α S : Type) [CommRing α] [LE α] where
  add : S → S → S
  smul : Cx α → S → S
  inner : S → S → Cx α
  inner_add : ∀ s t u, inner s (add t u) = inner s t + inner s u
  inner_smul : ∀ s a t, inner s (smul a t) = a * inner s t
  inner_conj : ∀ s t, inner t s = Cx.conj (inner s t)
  inner_nonneg : ∀ s, 0 ≤ (inner s s).re

namespace InnerProduct
open Cx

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
  refine Slope.eq_zero_of_mul (a := 2) (.inr Slope.two_pos) ?_
  calc 2 * (H.inner s s).im = (H.inner s s).im + (H.inner s s).im := by constructive_ring
    _ = -(H.inner s s).im + (H.inner s s).im := by rw [← h]
    _ = 0 := by constructive_ring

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
  refine le_iff_not_lt.mpr fun h => ?_
  have hu := H.inner_nonneg u; have hv := H.inner_nonneg v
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
  have Zp : 0 < Z := lt_of_le_of_lt (mul_nonneg hu hv) h
  have rest : 0 < Z + Z + (B + A * Z) :=
    lt_of_lt_of_le (add_pos Zp Zp) (Slope.le_of_eq_add rfl (add_nonneg hv (mul_nonneg hu hz)))
  have k := mul_pos (mul_pos Zp (lt_iff_sub_pos.mp h)) rest
  have r : (B + Z) * (B + Z) * Z * A + Z * (A + 1) * (Z * (A + 1)) * B + 2 * -((B + Z) * (Z * (A + 1)) * Z)
      = 0 - Z * (Z - A * B) * (Z + Z + (B + A * Z)) := by constructive_ring
  rw [r] at m
  exact le_iff_not_lt.mp (le_iff_sub_nonneg.mpr m) k

/-! ## The spreads, about any centres -/

/-- The part of xs off the centre a: xs − a·s. -/
def about (a : α) (y s : S) : S := H.add y (H.smul (-(ofScalar a)) s)

/-- **The bound about any two centres.** In plain words: slide the readings of two observables by any amounts; what the two
orders of asking differ by doesn't change, and it is at most twice the two lengths multiplied. Formally, for y = xs and z = ps
with ⟨s|y⟩ and ⟨s|z⟩ plain numbers, |⟨y|z⟩ − ⟨z|y⟩|² ≤ 4·‖y − a·s‖²·‖z − b·s‖². -/
theorem about_bound (s y z : S) (a b : α) (hy : (H.inner s y).im = 0) (hz : (H.inner s z).im = 0) :
    normSq (H.inner y z - H.inner z y)
      ≤ 4 * ((H.inner (H.about a y s) (H.about a y s)).re * (H.inner (H.about b z s) (H.about b z s)).re) := by
  have cs := H.cauchy_schwarz (H.about a y s) (H.about b z s)
  -- sliding by plain numbers changes nothing in the difference, which is 2i times the imaginary part
  have gap : H.inner y z - H.inner z y = ⟨0, 2 * (H.inner (H.about a y s) (H.about b z s)).im⟩ := by
    unfold about
    rw [H.inner_add, H.inner_smul, H.add_inner, H.add_inner, H.smul_inner, H.smul_inner, H.inner_conj y z, H.inner_conj s y]
    have ss := H.self_im s
    generalize H.inner y z = w; generalize H.inner s y = p at *; generalize H.inner s z = q at *
    generalize H.inner s s = n at *
    refine ext' ?_ ?_
    · show w.re - w.re = 0; constructive_ring
    · show w.im - -w.im = _
      simp [ss, hy, hz]
      constructive_ring
  rw [gap]
  generalize (H.inner (H.about a y s) (H.about a y s)).re * (H.inner (H.about b z s) (H.about b z s)).re = Q at *
  generalize H.inner (H.about a y s) (H.about b z s) = w at *
  have n : normSq w = w.re * w.re + w.im * w.im := rfl
  rw [n] at cs
  show 0 * 0 + 2 * w.im * (2 * w.im) ≤ 4 * Q
  exact Slope.le_of_eq_add (c := 4 * ((Q - (w.re * w.re + w.im * w.im)) + w.re * w.re)) (by constructive_ring)
    (mul_nonneg (le_of_lt Slope.four_pos) (add_nonneg (le_iff_sub_nonneg.mp cs) (mul_self_nonneg w.re)))

/-- The part of xs off ⟨s|xs⟩, which is the mean when s has length 1: xs − ⟨s|xs⟩·s. -/
def off (y s : S) : S := H.add y (H.smul (-(H.inner s y)) s)

/-- For an observable, whose ⟨s|xs⟩ is a plain number, this is the part about the centre ⟨s|xs⟩. -/
theorem off_eq_about (s y : S) (hy : (H.inner s y).im = 0) : H.off y s = H.about (H.inner s y).re y s := by
  have e : ofScalar (H.inner s y).re = H.inner s y := ext' rfl hy.symm
  unfold off about; rw [e]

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
  have e : (conj (H.inner s y) * H.inner s y).re = normSq (H.inner s y) := by unfold normSq; simp; constructive_ring
  show (H.inner y y).re - (conj (H.inner s y) * H.inner s y).re ≤ _
  rw [e]
  exact Slope.le_of_eq_add (c := normSq (H.inner s y)) (by constructive_ring) (normSq_nonneg _)

/-- **The uncertainty bound**: if ⟨xs|ps⟩ − ⟨ps|xs⟩ = i·ħ in a state s, with ⟨s|xs⟩ and ⟨s|ps⟩ plain numbers, then ħ² ≤ 4·U·V, with U and V
the squared lengths of xs and ps taken off those two numbers. It holds for every state s. When s has length 1 the two numbers are
the means, and U and V the squared spreads, so ħ/2 ≤ (spread of x)·(spread of p). For a state of another length the bound about the
means is `about_bound`. -/
theorem robertson (s y z : S) (hbar : α) (hy : (H.inner s y).im = 0) (hz : (H.inner s z).im = 0)
    (gap : H.inner y z - H.inner z y = I * ofScalar hbar) :
    hbar * hbar ≤ 4 * ((H.inner (H.off y s) (H.off y s)).re * (H.inner (H.off z s) (H.off z s)).re) := by
  have h := H.about_bound s y z (H.inner s y).re (H.inner s z).re hy hz
  rw [gap, normSq_mul, normSq_I, normSq_ofScalar, ← H.off_eq_about s y hy, ← H.off_eq_about s z hz,
    show 1 * (hbar * hbar) = hbar * hbar by constructive_ring] at h
  exact h

end InnerProduct
end RealityCheck
