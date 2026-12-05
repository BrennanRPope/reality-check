/-!
# A shared kit: the light cone of a local rule on a line (for L4)

A grid of cells on a line, written row by row: each cell's next entry is any function `F` of its own and its two
neighbours' entries in the latest row and its own entry one row further back. Rows 0 and 1 are given. `cone`
proves that two runs whose first two rows differ only at cell `j` agree, at row `n`, on every cell more than `n`
cells from `j`: a change spreads at most one cell per row, whatever `F` is. So in any theory whose world is written
this way, an influence `n` rows on lies within `n` cells, which is the "no farther than light" half of L4 with
c = one cell per row. Known mathematics (the light cone of a cellular automaton; von Neumann, Ulam).

The kit hands over no model, so it meets no target by itself: a theory meets L4 by handing over its own
displacements and influences, and can use `cone` to prove that its influences stay inside the cone. Which way is
forward is not settled by the cone: a rule that can be run backward has the same cone both ways.
-/

namespace RealityCheck.Cone

/-- A run of the rule `F` (left, own, right in the latest row; own one row back) from rows `r0` and `r1`. -/
def run {α : Type} (F : α → α → α → α → α) (r0 r1 : Int → α) : Nat → Int → α
  | 0 => r0
  | 1 => r1
  | n + 2 => fun i =>
    F (run F r0 r1 (n + 1) (i - 1)) (run F r0 r1 (n + 1) i) (run F r0 r1 (n + 1) (i + 1)) (run F r0 r1 n i)

/-- The light cone: a change at cell `j` in the first two rows reaches, by row `n`, no cell more than `n` away. -/
theorem cone {α : Type} (F : α → α → α → α → α) (r0 r1 s0 s1 : Int → α) (j : Int)
    (h0 : ∀ i, i ≠ j → r0 i = s0 i) (h1 : ∀ i, i ≠ j → r1 i = s1 i) :
    ∀ n : Nat, ∀ i : Int, (i - j > n ∨ j - i > n) → run F r0 r1 n i = run F s0 s1 n i := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n, ih with
    | 0, _ => intro i hi; exact h0 i (by omega)
    | 1, _ => intro i hi; exact h1 i (by omega)
    | m + 2, ih =>
      intro i hi
      simp only [run]
      rw [ih (m + 1) (by omega) (i - 1) (by omega), ih (m + 1) (by omega) i (by omega),
        ih (m + 1) (by omega) (i + 1) (by omega), ih m (by omega) i (by omega)]

/-- Read the other way: if the two runs differ at cell `i` in row `n`, then `i` is within `n` cells of `j`. -/
theorem inside {α : Type} (F : α → α → α → α → α) (r0 r1 s0 s1 : Int → α) (j : Int)
    (h0 : ∀ i, i ≠ j → r0 i = s0 i) (h1 : ∀ i, i ≠ j → r1 i = s1 i) (n : Nat) (i : Int)
    (h : run F r0 r1 n i ≠ run F s0 s1 n i) : i - j ≤ n ∧ j - i ≤ n :=
  Classical.byContradiction fun hc => h (cone F r0 r1 s0 s1 j h0 h1 n i (by omega))

end RealityCheck.Cone
