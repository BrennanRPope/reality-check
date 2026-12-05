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

/-- A fixed result as a rational, ±1. -/
def pmR (b : Bool) : Rat := if b then 1 else -1

/-- Nine results fixed in advance, row by row. -/
abbrev Fixed := (Bool × Bool × Bool) × (Bool × Bool × Bool) × (Bool × Bool × Bool)

/-- The test's sum for nine fixed results: the three row products and the first two column products, less the
third column's. -/
def ksRow (v : Fixed) : Rat :=
  pmR v.1.1 * pmR v.1.2.1 * pmR v.1.2.2 + pmR v.2.1.1 * pmR v.2.1.2.1 * pmR v.2.1.2.2
    + pmR v.2.2.1 * pmR v.2.2.2.1 * pmR v.2.2.2.2
    + pmR v.1.1 * pmR v.2.1.1 * pmR v.2.2.1 + pmR v.1.2.1 * pmR v.2.1.2.1 * pmR v.2.2.2.1
    - pmR v.1.2.2 * pmR v.2.1.2.2 * pmR v.2.2.2.2

/-- 1. Fixed results keep the sum within 4. -/
theorem ksRow_bound (v : Fixed) : -4 ≤ ksRow v ∧ ksRow v ≤ 4 := by
  have h : ∀ a b c d e f g h i : Bool,
      decide (-4 ≤ ksRow ((a, b, c), (d, e, f), (g, h, i)) ∧ ksRow ((a, b, c), (d, e, f), (g, h, i)) ≤ 4) = true := by
    decide +kernel
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, ⟨g, h', i⟩⟩ := v
  exact of_decide_eq_true (h a b c d e f g h' i)

/-- A model with values fixed in advance: sets of nine fixed results (a hidden cause), each with a weight. Its
sum is the weighted sum of theirs, and its total weight is the sum of the weights. -/
def mixSum : List (Rat × Fixed) → Rat
  | [] => 0
  | (w, v) :: rest => w * ksRow v + mixSum rest

def mixWeight : List (Rat × Fixed) → Rat
  | [] => 0
  | (w, _) :: rest => w + mixWeight rest

/-- 2. With weights that are not negative, the sum lies within 4 times the total weight. With total weight 1
(probabilities) that is the limit of 4, for every model with finitely many hidden causes. -/
theorem ks_mix (l : List (Rat × Fixed)) (h : ∀ x, x ∈ l → 0 ≤ x.1) :
    -(4 * mixWeight l) ≤ mixSum l ∧ mixSum l ≤ 4 * mixWeight l := by
  induction l with
  | nil => exact ⟨by show -(4 * (0:Rat)) ≤ 0; grind, by show (0:Rat) ≤ 4 * 0; grind⟩
  | cons x rest ih =>
    obtain ⟨w, v⟩ := x
    have hw : 0 ≤ w := h (w, v) (List.mem_cons_self)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have b := ksRow_bound v
    have u := Rat.mul_le_mul_of_nonneg_left b.2 hw
    have u' := Rat.mul_le_mul_of_nonneg_left b.1 hw
    show -(4 * (w + mixWeight rest)) ≤ w * ksRow v + mixSum rest ∧ w * ksRow v + mixSum rest ≤ 4 * (w + mixWeight rest)
    constructor <;> grind

/-- 3. So no model with values fixed in advance reaches what goal Q10 asks for: with total weight 1, a hundred
times its sum is at most 400, short of 538. -/
theorem noncontextual_misses_q10 (l : List (Rat × Fixed)) (h : ∀ x, x ∈ l → 0 ≤ x.1)
    (h1 : mixWeight l = 1) : ¬ (538 ≤ 100 * mixSum l) := by
  have := (ks_mix l h).2; rw [h1] at this; grind

end RealityCheck.Contextual
