import RealityCheck.Provers

/-!
# A shared kit: mixing never sharpens (an entropy-type fact for T2), and exact steps keep the count (T4)

Two facts that sit on either side of the second law, with no logarithms, so they hold in core Lean over the
rationals.

**Mixing.** Two cells hold shares p and q of something (probability, heat, particles). A mixing step moves a
fraction λ of each into the other. Then p + q stays (`mix_total`), the gap shrinks by the factor 1 − 2λ
(`mix_gap`), and the sharpness p² + q² falls by exactly 2λ(1 − λ)(p − q)² (`mix_sharpness`), which is never
negative for 0 ≤ λ ≤ 1 (`sharpness_falls`) and is positive unless the cells were already equal or nothing was
moved (`sharpness_falls_strictly`). So spread, measured as 1 − (p² + q²) (the linear, or Rényi-2, entropy), never
falls under mixing and rises whenever there is something to even out. `spread_never_falls` is that statement in
the shape T2 asks for.

**Counting.** A step that can be undone never merges two states (`undo_injective`), so it sends a list of
different states to a list of as many different states (`count_kept`): the fine-grained count, and any entropy
that is a function of it, stays exactly the same. That is why a theory with exactly reversible steps (T4) has to
get its rising entropy (T2) from a coarser description, and mixing between cells is the simplest one.

Known mathematics (Boltzmann; Liouville; majorization, Hardy, Littlewood and Pólya 1934). The kit hands over no
model.
-/

namespace RealityCheck.Mixing

open Lean.Grind Constructive

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE OrderedFieldFacts.decLtOfDecLE

-- Any ordered field whose order can be decided, such as the fractions.
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]


/-- One mixing step between two cells: a fraction l of each moves to the other. -/
def mix (l : α) (pq : α × α) : α × α := ((1 - l) * pq.1 + l * pq.2, l * pq.1 + (1 - l) * pq.2)

/-- Sharpness: p² + q². -/
def sharp (pq : α × α) : α := pq.1 * pq.1 + pq.2 * pq.2

/-- Spread: 1 − (p² + q²), the linear entropy of two shares that add to 1. -/
def spread (pq : α × α) : α := 1 - sharp pq

/-- Mixing keeps the total. -/
theorem mix_total (l : α) (pq : α × α) : (mix l pq).1 + (mix l pq).2 = pq.1 + pq.2 := by
  unfold mix; simp only; constructive_arith

/-- Mixing shrinks the gap by 1 − 2λ. -/
theorem mix_gap (l : α) (pq : α × α) : (mix l pq).1 - (mix l pq).2 = (1 - 2 * l) * (pq.1 - pq.2) := by
  unfold mix; simp only; constructive_arith

/-- The sharpness lost in one mixing step, exactly. -/
theorem mix_sharpness (l : α) (pq : α × α) :
    sharp pq - sharp (mix l pq) = 2 * l * (1 - l) * ((pq.1 - pq.2) * (pq.1 - pq.2)) := by
  unfold sharp mix; simp only; constructive_arith

/-- Mixing never sharpens. -/
theorem sharpness_falls (l : α) (h0 : 0 ≤ l) (h1 : l ≤ 1) (pq : α × α) : sharp (mix l pq) ≤ sharp pq := by
  have e := mix_sharpness l pq
  have a : 0 ≤ l * (1 - l) := OrderedFieldFacts.mul_nonneg h0 (by constructive_arith)
  have b := OrderedFieldFacts.mul_nonneg a (OrderedFieldFacts.mul_self_nonneg (pq.1 - pq.2))
  constructive_arith

/-- And it blunts whenever there is something to even out. -/
theorem sharpness_falls_strictly (l : α) (h0 : 0 < l) (h1 : l < 1) (pq : α × α) (hne : pq.1 ≠ pq.2) :
    sharp (mix l pq) < sharp pq := by
  have e := mix_sharpness l pq
  have a : 0 < l * (1 - l) := OrderedFieldFacts.mul_pos h0 (by constructive_arith)
  have d : pq.1 - pq.2 ≠ 0 := by constructive_arith
  have c : 0 < (pq.1 - pq.2) * (pq.1 - pq.2) := by
    have := OrderedFieldFacts.mul_self_nonneg (pq.1 - pq.2)
    have : (pq.1 - pq.2) * (pq.1 - pq.2) ≠ 0 := fun z => by cases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z <;> exact d ‹_›
    constructive_arith
  have b := OrderedFieldFacts.mul_pos a c
  constructive_arith

/-- A run of mixing steps with fractions l 0, l 1, … from a starting pair. -/
def run (l : Nat → α) (start : α × α) : Nat → α × α
  | 0 => start
  | n + 1 => mix (l n) (run l start n)

/-- Spread never falls along a run of mixing steps: the shape of T2's first half. -/
theorem spread_never_falls (l : Nat → α) (hl : ∀ n, 0 ≤ l n ∧ l n ≤ 1) (start : α × α) (n : Nat) :
    spread (run l start n) ≤ spread (run l start (n + 1)) := by
  have := sharpness_falls (l n) (hl n).1 (hl n).2 (run l start n)
  show 1 - sharp (run l start n) ≤ 1 - sharp (mix (l n) (run l start n))
  constructive_arith

/-- The total is the same all along the run. -/
theorem run_total (l : Nat → α) (start : α × α) (n : Nat) :
    (run l start n).1 + (run l start n).2 = start.1 + start.2 := by
  induction n with
  | zero => rfl
  | succ n ih => show (mix (l n) (run l start n)).1 + (mix (l n) (run l start n)).2 = _; rw [mix_total, ih]

/-! ## Counting: exact steps keep the number of states -/

/-- A step that can be undone never merges two states. -/
theorem undo_injective {α : Type} (step back : α → α) (h : ∀ x, back (step x) = x) (x y : α)
    (e : step x = step y) : x = y := by
  have := congrArg back e; rw [h, h] at this; exact this

/-- So it sends different states to as many different states: the fine-grained count is kept. -/
theorem count_kept {α : Type} (step back : α → α) (h : ∀ x, back (step x) = x) (l : List α)
    (hl : l.Pairwise (· ≠ ·)) : (l.map step).Pairwise (· ≠ ·) ∧ (l.map step).length = l.length :=
  ⟨List.Pairwise.map step (fun a b hab e => hab (undo_injective step back h a b e)) hl, List.length_map step⟩

end RealityCheck.Mixing
