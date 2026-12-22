import RealityCheck.Provers

/-!
# Reality Check: what a theory's numbers must be able to do

The goals compare numbers, so a theory's numbers need an order and the ring operations. They must not need more: asking
that any two numbers can be compared, or that every number has an inverse, already says of each number whether it is zero,
and a number known only by ever closer fractions can't promise that.

`ConstructiveOrderedField` is the whole list of what is asked. The two laws that differ from the ones usually written
down are the ones that make the difference:

- **A gap can be seen from any third number.** If a < b then every c is above a or below b. This stands in for "a ≤ b or
  b ≤ a": it asks for a comparison only where there is a gap to aim at.
- **A number above zero has a reciprocal.** This stands in for "every number has an inverse, 0's set to 0".

Every ordered field whose order can be decided gives one with nothing to prove (`ofOrderedField`): the fractions, core
Lean's `Rat`, and Mathlib's reals (whose decision uses choice). So do the constructive reals
(`RealityCheck/ConstructiveReal.lean`), for which the usual laws can't be had. So there is one interface, not two.

Two numbers are `Apart` when one is below the other. On a decided order that is the same as "not equal"
(`apart_iff_ne`); on constructive reals it says more, that some finite step shows the gap.

Known mathematics: the constructive ordered field, whose order is "less than" with these laws and whose "at most" is
its denial (Bridges, *Constructive mathematics: a foundation for computable analysis*, 1999; the same list is the ordered
field structure of the Coq library CoRN). Core Lean only, no choice.
-/

namespace RealityCheck

open Lean.Grind

/-- **What a theory's numbers must be able to do**: a commutative ring with an order whose laws can be used without
deciding anything about a number. In words, each law: less-than goes one way only; a gap a < b is seen from any third
number; at most means not more than; two numbers neither of which is more are equal; adding the same number keeps a gap;
products of numbers above zero are above zero; one is above zero; and a number above zero has a reciprocal, handed over and above
zero too. -/
class ConstructiveOrderedField (α : Type) [CommRing α] [LE α] [LT α] where
  lt_asymm : ∀ {a b : α}, a < b → ¬ b < a
  lt_or_lt : ∀ {a b : α}, a < b → ∀ c, a < c ∨ c < b
  le_iff_not_lt : ∀ {a b : α}, a ≤ b ↔ ¬ b < a
  le_antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b
  add_lt_add_right : ∀ {a b : α}, a < b → ∀ c, a + c < b + c
  mul_pos : ∀ {a b : α}, 0 < a → 0 < b → 0 < a * b
  zero_lt_one : (0 : α) < 1
  /-- The reciprocal of a number above zero. -/
  recip : (a : α) → 0 < a → α
  mul_recip : ∀ (a : α) (h : 0 < a), a * recip a h = 1
  recip_pos : ∀ (a : α) (h : 0 < a), 0 < recip a h

/-- Two numbers are **apart**: one is below the other. On numbers known by ever closer fractions this is stronger than
"not equal": a finite step shows the gap. -/
def Apart {α : Type} [LT α] (a b : α) : Prop := a < b ∨ b < a

namespace ConstructiveOrderedField
open Constructive
variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]

theorem lt_irrefl (a : α) : ¬ a < a := fun h => lt_asymm h h

theorem lt_trans {a b c : α} (h : a < b) (k : b < c) : a < c :=
  (lt_or_lt h c).resolve_right (lt_asymm k)

theorem le_of_lt {a b : α} (h : a < b) : a ≤ b := le_iff_not_lt.mpr (lt_asymm h)

theorem le_refl (a : α) : a ≤ a := le_iff_not_lt.mpr (lt_irrefl a)

theorem le_of_eq {a b : α} (h : a = b) : a ≤ b := h ▸ le_refl a

theorem lt_of_le_of_lt {a b c : α} (h : a ≤ b) (k : b < c) : a < c :=
  (lt_or_lt k a).resolve_left (le_iff_not_lt.mp h)

theorem lt_of_lt_of_le {a b c : α} (h : a < b) (k : b ≤ c) : a < c :=
  (lt_or_lt h c).resolve_right (le_iff_not_lt.mp k)

theorem le_trans {a b c : α} (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
  le_iff_not_lt.mpr fun g => le_iff_not_lt.mp k (lt_of_lt_of_le g h)

/-- Two numbers that are not apart are equal. -/
theorem eq_of_not_apart {a b : α} (h : ¬ Apart a b) : a = b :=
  le_antisymm (le_iff_not_lt.mpr fun k => h (.inr k)) (le_iff_not_lt.mpr fun k => h (.inl k))

theorem ne_of_apart {a b : α} (h : Apart a b) : a ≠ b := by
  rintro rfl; exact h.elim (lt_irrefl a) (lt_irrefl a)

theorem lt_of_add_lt_add_right {a b : α} (c : α) (h : a + c < b + c) : a < b := by
  have k := add_lt_add_right h (-c)
  rwa [show a + c + -c = a by constructive_ring, show b + c + -c = b by constructive_ring] at k

theorem lt_iff_sub_pos {a b : α} : a < b ↔ 0 < b - a := by
  constructor
  · intro h
    have k := add_lt_add_right h (-a)
    rwa [show a + -a = 0 by constructive_ring, show b + -a = b - a by constructive_ring] at k
  · intro h
    have k := add_lt_add_right h a
    rwa [show 0 + a = a by constructive_ring, show b - a + a = b by constructive_ring] at k

theorem le_iff_sub_nonneg {a b : α} : a ≤ b ↔ 0 ≤ b - a := by
  rw [le_iff_not_lt, le_iff_not_lt, lt_iff_sub_pos, lt_iff_sub_pos (a := b - a),
    show (0 : α) - (b - a) = a - b by constructive_ring]

theorem add_pos {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have := add_lt_add_right ha b
  rw [show 0 + b = b by constructive_ring] at this
  exact lt_trans hb this

theorem add_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  rw [le_iff_not_lt] at *
  intro h
  refine hb (lt_of_le_of_lt (le_iff_not_lt.mpr fun k => ?_) h)
  apply ha
  have := add_lt_add_right k (-b)
  rwa [show a + b + -b = a by constructive_ring, show b + -b = 0 by constructive_ring] at this

theorem add_le_add {a b c d : α} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d := by
  rw [le_iff_sub_nonneg] at *
  have := add_nonneg h k
  rwa [show b - a + (d - c) = b + d - (a + c) by constructive_ring] at this

/-- A product above zero with one part above zero has the other above zero. -/
theorem pos_of_mul_pos {a b : α} (ha : 0 < a) (h : 0 < a * b) : 0 < b := by
  have := mul_pos (recip_pos a ha) h
  rwa [show recip a ha * (a * b) = a * recip a ha * b by constructive_ring, mul_recip,
    show 1 * b = b by constructive_ring] at this

theorem mul_lt_mul_left {a b c : α} (hc : 0 < c) : c * a < c * b ↔ a < b := by
  rw [lt_iff_sub_pos, lt_iff_sub_pos (a := a), show c * b - c * a = c * (b - a) by constructive_ring]
  exact ⟨pos_of_mul_pos hc, mul_pos hc⟩

theorem mul_le_mul_left {a b c : α} (hc : 0 < c) : c * a ≤ c * b ↔ a ≤ b := by
  rw [le_iff_not_lt, le_iff_not_lt, mul_lt_mul_left hc]

theorem mul_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine le_iff_not_lt.mpr fun h => ?_
  -- a·b below 0 with a and b at least 0: then a isn't above 0, so a = 0 and the product is 0
  have a0 : ¬ 0 < a := fun k => le_iff_not_lt.mp hb (by
    have := (mul_lt_mul_left (α := α) k (a := b) (b := 0)).mp (by rwa [show a * 0 = 0 by constructive_ring])
    exact this)
  rw [le_antisymm (le_iff_not_lt.mpr a0) ha, show 0 * b = 0 by constructive_ring] at h
  exact lt_irrefl _ h

theorem mul_self_nonneg (a : α) : 0 ≤ a * a := by
  refine le_iff_not_lt.mpr fun h => ?_
  have pos : ¬ 0 < a := fun k => lt_asymm h (mul_pos k k)
  have neg : ¬ a < 0 := fun k => by
    have k := lt_iff_sub_pos.mp k
    have := mul_pos k k
    rw [show (0 - a) * (0 - a) = a * a by constructive_ring] at this
    exact lt_asymm h this
  rw [le_antisymm (le_iff_not_lt.mpr pos) (le_iff_not_lt.mpr neg), show (0 : α) * 0 = 0 by constructive_ring] at h
  exact lt_irrefl _ h

attribute [local instance] Semiring.natCast Ring.intCast

theorem natCast_pos (n : Nat) : 0 < (Nat.cast (n + 1) : α) := by
  induction n with
  | zero => rw [OrderedFieldFacts.natCast_add, Semiring.natCast_zero, Semiring.natCast_one,
      show (0 : α) + 1 = 1 by constructive_ring]; exact zero_lt_one
  | succ n ih => rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]; exact add_pos ih zero_lt_one

end ConstructiveOrderedField

section OrderedField
open Constructive
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]

/-- **Every ordered field whose order can be decided is one**, with nothing left to prove by hand: the usual laws give the
constructive ones. This is what lets a sheet go on writing `{ S := Fraction }` or `{ S := ℝ }`. -/
instance (priority := low) ConstructiveOrderedField.ofOrderedField : ConstructiveOrderedField α where
  lt_asymm h k := ((Std.LawfulOrderLT.lt_iff _ _).mp h).2 (OrderedFieldFacts.le_of_lt k)
  lt_or_lt {a b} h c :=
    if k : c ≤ a then .inr (OrderedFieldFacts.lt_of_le_of_lt k h) else .inl (OrderedFieldFacts.lt_of_not_le k)
  le_iff_not_lt := OrderedFieldFacts.not_lt.symm
  le_antisymm := Std.IsPartialOrder.le_antisymm _ _
  add_lt_add_right := OrderedFieldFacts.add_lt_add_right
  mul_pos := OrderedFieldFacts.mul_pos
  zero_lt_one := OrderedFieldFacts.zero_lt_one
  recip a _ := a⁻¹
  mul_recip a h := OrderedFieldFacts.mul_inv_cancel a (OrderedFieldFacts.ne_of_gt h)
  recip_pos _ h := OrderedFieldFacts.inv_pos_of_pos h

/-- On an order that can be decided, "apart" and "not equal" are the same. -/
theorem apart_iff_ne {a b : α} : Apart a b ↔ a ≠ b :=
  ⟨ConstructiveOrderedField.ne_of_apart, OrderedFieldFacts.lt_or_gt_of_ne⟩

end OrderedField

end RealityCheck
