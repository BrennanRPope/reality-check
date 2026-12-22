import RealityCheck.Provers

/-!
# Reality Check: a contextuality kit for target Q10

Theory-neutral facts any theory can lean on when it answers Q10 ("nine yes-or-no measurements in a square can't
all have had their results fixed in advance"). They are known mathematics (Bell 1966; Kochen and Specker 1967;
Peres 1990; Mermin 1990; Cabello 2008), written in core Lean so a theory can cite them. Using them does not meet
Q10 by itself: a theory still has to derive its own table of chances for the square.

The square has nine measurements, each with result +1 or −1. The test adds the average products of the three
rows and of the first two columns, and takes away the third column's.

1. `ksRow_bound`: if the nine results are fixed in advance, each measurement having one value whichever row or
   column it is measured in, the sum is between −4 and 4. (The product of all six row and column products is
   +1, since each value enters twice, so they can't be +1, +1, +1, +1, +1 and −1.)
2. `ks_mix`: any weighted mix of such fixed values stays within 4 times the total weight.
3. `noncontextual_misses_q10`: so with total weight 1 no such model reaches the 5.38 that goal Q10 asks for.

Q10 can still be passed by a table of chances written to fit, as Q5 can. What carries the content is this
bound: a table that passes is one that no assignment of fixed values, and no mix of them, can produce.
-/

namespace RealityCheck.Contextual

open Lean.Grind Constructive

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE OrderedFieldFacts.decLtOfDecLE

-- Any ordered field whose order can be decided, such as the fractions.
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]

/-- A fixed result as a rational, ±1. -/
def pmR (b : Bool) : α := if b then 1 else -1

/-- Nine results fixed in advance, row by row. -/
abbrev Fixed := (Bool × Bool × Bool) × (Bool × Bool × Bool) × (Bool × Bool × Bool)

/-- The test's sum for nine fixed results: the three row products and the first two column products, less the
third column's. -/
def ksRow (v : Fixed) : α :=
  pmR v.1.1 * pmR v.1.2.1 * pmR v.1.2.2 + pmR v.2.1.1 * pmR v.2.1.2.1 * pmR v.2.1.2.2
    + pmR v.2.2.1 * pmR v.2.2.2.1 * pmR v.2.2.2.2
    + pmR v.1.1 * pmR v.2.1.1 * pmR v.2.2.1 + pmR v.1.2.1 * pmR v.2.1.2.1 * pmR v.2.2.2.1
    - pmR v.1.2.2 * pmR v.2.1.2.2 * pmR v.2.2.2.2

/-- 1. Fixed results keep the sum within 4. -/
theorem ksRow_bound (v : Fixed) : -4 ≤ ksRow (α := α) v ∧ ksRow (α := α) v ≤ 4 := by
  -- checked once on whole numbers, all 512 ways, then carried over
  let pmI (b : Bool) : Int := if b then 1 else -1
  let sumI (a b c d e f g h i : Bool) : Int :=
    pmI a * pmI b * pmI c + pmI d * pmI e * pmI f + pmI g * pmI h * pmI i
      + pmI a * pmI d * pmI g + pmI b * pmI e * pmI h - pmI c * pmI f * pmI i
  have h : ∀ a b c d e f g h i : Bool, -4 ≤ sumI a b c d e f g h i ∧ sumI a b c d e f g h i ≤ 4 := by decide +kernel
  have hp : ∀ b : Bool, pmR (α := α) b = ((pmI b : Int) : α) := by
    intro b; cases b
    · show (-1 : α) = ((-1 : Int) : α); rw [Ring.intCast_neg, Ring.intCast_one]
    · show (1 : α) = ((1 : Int) : α); rw [Ring.intCast_one]
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, ⟨g, h', i⟩⟩ := v
  have hs : ksRow (α := α) ((a, b, c), (d, e, f), (g, h', i)) = ((sumI a b c d e f g h' i : Int) : α) := by
    simp only [ksRow, hp, sumI, Int.sub_eq_add_neg, OrderedFieldFacts.intCast_add, OrderedFieldFacts.intCast_mul,
      Ring.intCast_neg, Ring.sub_eq_add_neg]
  rw [hs]
  have l := OrderedFieldFacts.intCast_le_intCast_of_le (α := α) (h a b c d e f g h' i).1
  have u := OrderedFieldFacts.intCast_le_intCast_of_le (α := α) (h a b c d e f g h' i).2
  have e4 : ((4 : Int) : α) = 4 := Ring.intCast_ofNat 4
  have en4 : ((-4 : Int) : α) = -4 := by rw [Ring.intCast_neg, e4]
  rw [en4] at l; rw [e4] at u
  exact ⟨l, u⟩

/-- A model with values fixed in advance: sets of nine fixed results (a hidden cause), each with a weight. Its
sum is the weighted sum of theirs, and its total weight is the sum of the weights. -/
def mixSum : List (α × Fixed) → α
  | [] => 0
  | (w, v) :: rest => w * ksRow v + mixSum rest

def mixWeight : List (α × Fixed) → α
  | [] => 0
  | (w, _) :: rest => w + mixWeight rest

/-- 2. With weights that are not negative, the sum lies within 4 times the total weight. With total weight 1
(probabilities) that is the limit of 4, for every model with finitely many hidden causes. -/
theorem ks_mix (l : List (α × Fixed)) (h : ∀ x, x ∈ l → 0 ≤ x.1) :
    -(4 * mixWeight l) ≤ mixSum l ∧ mixSum l ≤ 4 * mixWeight l := by
  induction l with
  | nil => exact ⟨by show -(4 * (0:α)) ≤ 0; constructive_arith, by show (0:α) ≤ 4 * 0; constructive_arith⟩
  | cons x rest ih =>
    obtain ⟨w, v⟩ := x
    have hw : 0 ≤ w := h (w, v) (List.mem_cons_self)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have b := ksRow_bound (α := α) v
    have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.2 hw
    have u' := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.1 hw
    show -(4 * (w + mixWeight rest)) ≤ w * ksRow v + mixSum rest ∧ w * ksRow v + mixSum rest ≤ 4 * (w + mixWeight rest)
    constructor <;> constructive_arith

/-- 3. So no model with values fixed in advance reaches what goal Q10 asks for: with total weight 1, a hundred
times its sum is at most 400, short of 538. -/
theorem noncontextual_misses_q10 (l : List (α × Fixed)) (h : ∀ x, x ∈ l → 0 ≤ x.1)
    (h1 : mixWeight l = 1) : ¬ (538 ≤ 100 * mixSum l) := by
  have := (ks_mix l h).2; rw [h1] at this; constructive_arith

end RealityCheck.Contextual
