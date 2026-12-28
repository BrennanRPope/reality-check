import RealityCheck.Complex
import RealityCheck.Slope

/-!
# The uncertainty bound from the rules of an inner product alone

Give a theory states that add and scale, an inner product with the usual four rules (`InnerProduct`), and two observables
x and p with ⟨xs|ps⟩ − ⟨ps|xs⟩ = i·ħ in a unit state s. Then the spreads of x and p in s multiply to at least ħ/2. The
picture: take the parts of xs and ps off their means, u and v. The means drop out of the difference, so
⟨u|v⟩ − ⟨v|u⟩ is still iħ, which makes the imaginary part of ⟨u|v⟩ ħ/2; and an inner product can't be larger than the two
lengths multiplied (`cauchy_schwarz`).

A symmetric place X with a step up and a step down makes such a pair (`Ladder`), when the two steps mirror each other inside
overlaps and each moves X's readings by one spacing (`EvenSteps`): for momentum take the step up less the step down. In place of ħ
then stands the real part of how much the state looks like itself one step on, Re ⟨s|Us⟩ (`Ladder.gap`), and the bound follows
(`Ladder.uncertainty`). If the two steps don't mirror each other, the bound can fail. An even row of points is a ladder
(`GridWaves.grid_ladder`).

The spreads may be taken about any two centres, not only the means (`about_bound`); the means give the smallest ones.

The numbers are any that a theory can bring (`ConstructiveOrderedField`), the fractions and the constructive reals among them: no
square root and no limit is taken, since the spreads are kept squared (`lengths_bound` takes the roots, where there are some). Known
mathematics (Cauchy and Schwarz; Robertson 1929). Core Lean only.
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

/-- **From squares to lengths**: when u and v are lengths not below 0 with squares U and V, a number l whose square is at most 4·U·V lies
between −2uv and 2uv. On the constructive reals every U not below 0 has such a length (`ConstructiveReal.root_pow` at 1), so every
squared bound here can be read with its roots taken. -/
theorem _root_.RealityCheck.lengths_bound {l U V u v : α} (hu : 0 ≤ u) (hv : 0 ≤ v) (eu : u * u = U) (ev : v * v = V)
    (h : l * l ≤ 4 * (U * V)) : l ≤ 2 * (u * v) ∧ -(2 * (u * v)) ≤ l := by
  refine Slope.within_of_mul_self_le (mul_nonneg (le_of_lt Slope.two_pos) (mul_nonneg hu hv)) ?_
  rw [show 2 * (u * v) * (2 * (u * v)) = 4 * (u * u * (v * v)) by constructive_ring, eu, ev]; exact h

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

/-! ## Observables, and ladders of steps -/

/-- **A symmetric observable**: it may act on either side of an overlap. In formula, ⟨u|Av⟩ = ⟨Au|v⟩ for any two states u and v. -/
def Symmetric (A : S → S) : Prop := ∀ u v, H.inner u (A v) = H.inner (A u) v

/-- A symmetric observable's mean is a plain number. -/
theorem Symmetric.mean_im {A : S → S} (h : H.Symmetric A) (s : S) : (H.inner s (A s)).im = 0 := by
  have e : (H.inner s (A s)).im = -(H.inner s (A s)).im := by
    have k := congrArg Cx.im ((h s s).trans (H.inner_conj s (A s)))
    exact k
  refine Slope.eq_zero_of_mul (a := 2) (.inr Slope.two_pos) ?_
  calc 2 * (H.inner s (A s)).im = (H.inner s (A s)).im + (H.inner s (A s)).im := by constructive_ring
    _ = -(H.inner s (A s)).im + (H.inner s (A s)).im := by rw [← e]
    _ = 0 := by constructive_ring

/-- **Even steps**: a step up U and a step down D that move an X's readings by a. In plain words: overlapping with a state one step up is
the same as stepping the other state down, and reading X before or after a step differs by one spacing. The two orders are compared
inside overlaps, so nothing is asked of how states add. -/
structure EvenSteps (X U D : S → S) (a : α) : Prop where
  back : ∀ u v, H.inner u (U v) = H.inner (D u) v
  up : ∀ u v, H.inner u (X (U v)) - H.inner u (U (X v)) = -(ofScalar a * H.inner u (U v))
  down : ∀ u v, H.inner u (X (D v)) - H.inner u (D (X v)) = ofScalar a * H.inner u (D v)

/-- **A ladder**: even steps of an observable, an X that may act on either side of an overlap. -/
structure Ladder (X U D : S → S) (a : α) : Prop extends EvenSteps H X U D a where
  symm : H.Symmetric X

/-- **Momentum from steps**: −i·c times the step up less the step down. With c = 1/(2a), a the spacing, it is −i times the slope
between the two neighbours. -/
def stepMomentum (U D : S → S) (c : α) (s : S) : S := H.smul (-(I * ofScalar c)) (H.add (U s) (H.smul (-1) (D s)))

/-- Overlapping with a state's momentum: −i·c times the overlap one step up less the overlap one step down. -/
theorem inner_stepMomentum (U D : S → S) (c : α) (u v : S) :
    H.inner u (H.stepMomentum U D c v) = -(I * ofScalar c) * (H.inner u (U v) - H.inner u (D v)) := by
  unfold stepMomentum
  rw [H.inner_smul, H.inner_add, H.inner_smul]; constructive_ring

/-- The same with the momentum on the left, where i changes sign. -/
theorem stepMomentum_inner (U D : S → S) (c : α) (u v : S) :
    H.inner (H.stepMomentum U D c u) v = I * ofScalar c * (H.inner (U u) v - H.inner (D u) v) := by
  have e1 : conj (-(I * ofScalar c)) = I * ofScalar c :=
    ext' (show -((0 : α) * c - 1 * 0) = 0 * c - 1 * 0 by constructive_ring)
      (show -(-((0 : α) * 0 + 1 * c)) = 0 * 0 + 1 * c by constructive_ring)
  have e2 : conj (-1 : Cx α) = -1 := ext' rfl (show -(-(0 : α)) = -0 by constructive_ring)
  unfold stepMomentum
  rw [H.smul_inner, H.add_inner, H.smul_inner, e1, e2]; constructive_ring

variable {H}

/-- Stepping the left state up is stepping the right one down. -/
theorem step_other {U D : S → S} (back : ∀ u v, H.inner u (U v) = H.inner (D u) v) (u v : S) :
    H.inner (U u) v = H.inner u (D v) := by
  rw [H.inner_conj v (U u), back v u, ← H.inner_conj (D v) u]

/-- **Momentum from steps is symmetric**, when the two steps undo each other's overlaps. -/
theorem stepMomentum_symmetric {U D : S → S} (back : ∀ u v, H.inner u (U v) = H.inner (D u) v) (c : α) :
    H.Symmetric (H.stepMomentum U D c) := fun u v => by
  rw [H.inner_stepMomentum, H.stepMomentum_inner, step_other back u v, ← back u v]; constructive_ring

/-- **The two orders of place and even steps**: with spacing a and c = 1/(2a), stepping first and reading X after, less reading first and
stepping after, each weighed as momentum weighs its steps, is i times the real part of ⟨s | s moved up by one step⟩. The picture: each
link is met once going up and once going down, and the two meetings read places one step apart, so every place cancels and one
spacing per link is left. X need not be symmetric. -/
theorem EvenSteps.orders {X U D : S → S} {a c : α} (L : H.EvenSteps X U D a) (hc : 2 * (a * c) = 1) (s : S) :
    -(I * ofScalar c) * (H.inner s (X (U s)) - H.inner s (X (D s))) - -(I * ofScalar c) * (H.inner s (U (X s)) - H.inner s (D (X s)))
      = I * ofScalar (H.inner s (U s)).re := by
  have e1 := L.up s s
  have e2 := L.down s s
  have e3 : H.inner s (D s) = conj (H.inner s (U s)) := (step_other L.back s s).symm.trans (H.inner_conj s (U s))
  rw [e3] at e2
  generalize H.inner s (X (U s)) = p at *; generalize H.inner s (U (X s)) = p' at *
  generalize H.inner s (X (D s)) = q at *; generalize H.inner s (D (X s)) = q' at *
  generalize H.inner s (U s) = l at *
  have both : l + conj l = ofScalar (2 * l.re) :=
    ext' (show l.re + l.re = 2 * l.re by constructive_ring) (show l.im + -l.im = 0 by constructive_ring)
  calc -(I * ofScalar c) * (p - q) - -(I * ofScalar c) * (p' - q')
      = -(I * ofScalar c) * ((p - p') - (q - q')) := by constructive_ring
    _ = I * (ofScalar c * ofScalar a * (l + conj l)) := by rw [e1, e2]; constructive_ring
    _ = I * ofScalar (c * a * (2 * l.re)) := by rw [both, ← ofScalar_mul, ← ofScalar_mul]
    _ = I * ofScalar l.re := by
      rw [show c * a * (2 * l.re) = 2 * (a * c) * l.re by constructive_ring, hc, show 1 * l.re = l.re by constructive_ring]

/-- **The commutator of place and momentum**: ⟨s | XPs⟩ − ⟨s | PXs⟩ is i times the real part of ⟨s | s moved up by one step⟩, for an X that
keeps the one mix momentum makes: the step up less the step down, times a number. -/
theorem EvenSteps.commutator {X U D : S → S} {a c : α} (L : H.EvenSteps X U D a) (hc : 2 * (a * c) = 1) (s : S)
    (mix : ∀ (b : Cx α) (u v : S), H.inner s (X (H.smul b (H.add u (H.smul (-1) v)))) = b * (H.inner s (X u) - H.inner s (X v))) :
    H.inner s (X (H.stepMomentum U D c s)) - H.inner s (H.stepMomentum U D c (X s)) = I * ofScalar (H.inner s (U s)).re := by
  rw [H.inner_stepMomentum U D c s (X s), ← L.orders hc s]
  show H.inner s (X (H.smul (-(I * ofScalar c)) (H.add (U s) (H.smul (-1) (D s))))) - _ = _
  rw [mix]

/-- **The two orders on a ladder**: with spacing a and c = 1/(2a), ⟨Xs | Ps⟩ − ⟨Ps | Xs⟩ is i times the real part of ⟨s | s moved up by one
step⟩, since X may act on either side. -/
theorem Ladder.gap {X U D : S → S} {a c : α} (L : H.Ladder X U D a) (hc : 2 * (a * c) = 1) (s : S) :
    H.inner (X s) (H.stepMomentum U D c s) - H.inner (H.stepMomentum U D c s) (X s) = I * ofScalar (H.inner s (U s)).re := by
  rw [H.inner_stepMomentum, H.stepMomentum_inner, ← L.symm s (U s), ← L.symm s (D s), step_other L.back s (X s), ← L.back s (X s),
    ← L.toEvenSteps.orders hc s]
  constructive_ring

/-- **The uncertainty bound on any ladder.** With l = Re⟨s | s moved up by one step⟩, spacing a, c = 1/(2a) and any p and q:
l² ≤ 4·‖(X − p)s‖²·‖(P − q)s‖². -/
theorem Ladder.uncertainty {X U D : S → S} {a c : α} (L : H.Ladder X U D a) (hc : 2 * (a * c) = 1) (s : S) (p q : α) :
    (H.inner s (U s)).re * (H.inner s (U s)).re ≤
      4 * ((H.inner (H.about p (X s) s) (H.about p (X s) s)).re *
        (H.inner (H.about q (H.stepMomentum U D c s) s) (H.about q (H.stepMomentum U D c s) s)).re) := by
  have h := H.about_bound s (X s) (H.stepMomentum U D c s) p q (Symmetric.mean_im H L.symm s)
    (Symmetric.mean_im H (stepMomentum_symmetric L.back c) s)
  rw [L.gap hc s, normSq_mul, normSq_I, normSq_ofScalar] at h
  generalize (H.inner s (U s)).re = l at *
  rwa [show 1 * (l * l) = l * l by constructive_ring] at h

end InnerProduct
end RealityCheck
