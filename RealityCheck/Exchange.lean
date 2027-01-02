import RealityCheck.Provers

/-!
# A shared kit: what stays the same when parts only trade (for C1 to C4)

Conservation in one sentence: if every change is a trade, one part's loss being another's gain, the total can't
change. This kit proves that in three forms, for amounts in any commutative ring (energy, a momentum component, a
charge, a count):

- `transfer_total`, `transfer_moves`: one part hands δ to another; the total stays, and each part's share changes
  when δ ≠ 0. This is the shape goals C1 to C4 ask for with two parts.
- `pairwise_total`: n parts, where part i gains f i j from part j and what i gains from j is what j loses to i
  (f i j + f j i = 0, Newton's third law when f is a force times a time). The gains summed over all parts are 0. So a double sum may
  be taken in either order (`sumTo_swap`).
- `iter_keeps`, `flow_keeps`: a quantity one step keeps is kept by any number of steps, and by a step and its
  undoing alike.

Known mathematics (Newton's third law; Noether's theorem is the deeper reason trades are all there is). The kit
hands over no model: a theory has to build its own system and show its changes are trades.
-/

namespace RealityCheck.Exchange

open Lean.Grind Constructive

set_option linter.unusedSectionVars false


section Ring
variable {R : Type} [CommRing R]

/-- One part hands δ to the other: the total stays. -/
theorem transfer_total (a b δ : R) : (a - δ) + (b + δ) = a + b := by constructive_arith

/-- And the giver's share changes when something was handed over. -/
theorem transfer_moves (a δ : R) (h : δ ≠ 0) : a - δ ≠ a := by
  intro e; apply h; constructive_arith

/-- The sum g 0 + g 1 + … + g (n − 1). -/
def sumTo (n : Nat) (g : Nat → R) : R :=
  match n with
  | 0 => 0
  | n + 1 => sumTo n g + g n

theorem sumTo_add (n : Nat) (g h : Nat → R) : sumTo n (fun i => g i + h i) = sumTo n g + sumTo n h := by
  induction n with
  | zero => show (0 : R) = 0 + 0; constructive_arith
  | succ n ih => show sumTo n (fun i => g i + h i) + (g n + h n) = sumTo n g + g n + (sumTo n h + h n); rw [ih]; constructive_arith

theorem sumTo_zero (n : Nat) (g : Nat → R) (h : ∀ i, g i = 0) : sumTo n g = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show sumTo n g + g n = 0; rw [ih, h n]; constructive_arith

/-- Sums of the same first n numbers are the same. -/
theorem sumTo_congr (n : Nat) {g h : Nat → R} (e : ∀ i, i < n → g i = h i) : sumTo n g = sumTo n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumTo n g + g n = sumTo n h + h n
    rw [ih fun i hi => e i (Nat.lt_succ_of_lt hi), e n (Nat.lt_succ_self n)]

/-- A common factor comes out of a sum. -/
theorem sumTo_scale (n : Nat) (c : R) (g : Nat → R) : sumTo n (fun i => c * g i) = c * sumTo n g := by
  induction n with
  | zero => show (0 : R) = c * 0; constructive_ring
  | succ n ih => show sumTo n (fun i => c * g i) + c * g n = c * (sumTo n g + g n); rw [ih]; constructive_ring

/-- Pairwise trades among n parts: if what i gains from j is what j loses to i, and nothing trades with itself,
then the gains of all the parts add to nothing. -/
theorem pairwise_total (f : Nat → Nat → R) (anti : ∀ i j, f i j + f j i = 0) (self : ∀ i, f i i = 0) (n : Nat) :
    sumTo n (fun i => sumTo n (f i)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumTo n (fun i => sumTo n (f i) + f i n) + (sumTo n (f n) + f n n) = 0
    rw [sumTo_add, ih, self n]
    have : sumTo n (fun i => f i n) + sumTo n (f n) = 0 := by
      rw [← sumTo_add]; exact sumTo_zero n _ (fun i => anti i n)
    constructive_arith

/-- **The order of a double sum doesn't matter**: add a square of numbers up by rows or by columns. The two totals differ by pairwise
trades, each number against its mirror image. -/
theorem sumTo_swap (F : Nat → Nat → R) (n : Nat) : sumTo n (fun i => sumTo n (F i)) = sumTo n fun j => sumTo n fun i => F i j := by
  have none : sumTo n (fun i => sumTo n fun j => F i j + -1 * F j i) = 0 :=
    pairwise_total (fun i j => F i j + -1 * F j i) (fun i j => by show F i j + -1 * F j i + (F j i + -1 * F i j) = 0; constructive_ring)
      (fun i => by show F i i + -1 * F i i = 0; constructive_ring) n
  rw [show (fun i => sumTo n fun j => F i j + -1 * F j i) = fun i => sumTo n (F i) + -1 * sumTo n (fun j => F j i) from
    funext fun i => by rw [sumTo_add n (F i) (fun j => -1 * F j i), sumTo_scale],
    sumTo_add n (fun i => sumTo n (F i)) (fun i => -1 * sumTo n fun j => F j i), sumTo_scale] at none
  generalize sumTo n (fun i => sumTo n (F i)) = A at *; generalize sumTo n (fun j => sumTo n fun i => F i j) = B at *
  calc A = A + -1 * B + B := by constructive_ring
    _ = B := by rw [none]; constructive_ring

/-- So the total after the trades is the total before. -/
theorem total_after_trades (p : Nat → R) (f : Nat → Nat → R) (anti : ∀ i j, f i j + f j i = 0)
    (self : ∀ i, f i i = 0) (n : Nat) : sumTo n (fun i => p i + sumTo n (f i)) = sumTo n p := by
  rw [sumTo_add, pairwise_total f anti self n]; constructive_arith

end Ring

/-- A step taken n times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

/-- What one step keeps, any number of steps keep. -/
theorem iter_keeps {α β : Type} (f : α → α) (Q : α → β) (h : ∀ x, Q (f x) = Q x) (n : Nat) (x : α) :
    Q (iter f n x) = Q x := by
  induction n with
  | zero => rfl
  | succ n ih => show Q (f (iter f n x)) = Q x; rw [h, ih]

/-- What a step keeps, its undoing keeps too. -/
theorem flow_keeps {α β : Type} (f back : α → α) (Q : α → β) (h : ∀ x, Q (f x) = Q x)
    (hb : ∀ x, f (back x) = x) (x : α) : Q (back x) = Q x := by
  have := h (back x); rw [hb] at this; exact this.symm

end RealityCheck.Exchange
