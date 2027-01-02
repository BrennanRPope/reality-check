import RealityCheck.ConstructiveFunctions
import RealityCheck.Exchange
import RealityCheck.Slope

/-!
# Growing twice multiplies: eᵃ⁺ᵇ = eᵃ·eᵇ, without choice

Grow for a time a and then for a time b, and the two factors multiply. The picture is a square. Lay the terms aⁱ/i! of eᵃ
along one side and the terms bʲ/j! of eᵇ along the other, n of each, and fill the square with their products.

- **The diagonals.** The products with i + j = k add up to (a + b)ᵏ/k!, the k-th term of eᵃ⁺ᵇ (`diagonal_term`). The reason
  is the product rule for slopes: k times the k-th diagonal is a + b times the one before (`product_rule`).
- **The triangle and the corner.** So the diagonals below n add up to the first n terms of eᵃ⁺ᵇ, and what is left of the
  square is the corner past them (`square`).
- **The corner shrinks away.** It is largest when both sides are positive, and then it fits inside the terms of the longer
  series from n to 2n (`square_le_triangle`), which come to at most twice the n-th (`corner_shrinks`, `gap`).

From it: eᵃ·e⁻ᵃ = 1 (`exp_mul_exp_neg`), eᵃ is above zero (`exp_pos`), 1 + a ≤ eᵃ for a not below zero (`one_add_le_exp`), and
the exponential rises (`exp_le_exp`).

Known mathematics (the Cauchy product of two series; Mertens 1875). The proof is the one in Root Composition's library
(github.com/BrennanRPope/root-composition, Apache 2.0, `Lean_9_2_5_4_4__SeriesProduct.lean`): the same diagonals, triangle and
corner, and a bound of the same shape, on one size B for both numbers where the source takes each one's own. It is carried
over to Reality Check's own numbers, with the sums built row by row so that no case split on
i + j is needed. The first section holds in any commutative ring. Core Lean only, no choice.
-/

namespace RealityCheck.SeriesProduct

open Lean.Grind Constructive Exchange

section Ring
variable {R : Type} [CommRing R]

/-- A list of numbers with its first one dropped. -/
def rest (u : Nat → R) : Nat → R := fun i => u (i + 1)

/-- The k-th diagonal of the square: the products u i · v j with i + j = k, added up. The first of them is u 0 · v k, and the
others are a diagonal of the square with its first row dropped. -/
def diagonal (u v : Nat → R) (k : Nat) : R :=
  match k with
  | 0 => u 0 * v 0
  | k + 1 => u 0 * v (k + 1) + diagonal (rest u) v k

/-- What the n × n square holds past its first n diagonals: the products with i + j ≥ n, counted row by row. -/
def corner (u v : Nat → R) (n : Nat) : R :=
  match n with
  | 0 => 0
  | n + 1 => corner (rest u) v n + sumTo n (rest u) * v n

theorem diagonal_add (v : Nat → R) : ∀ k (u w : Nat → R),
    diagonal (fun i => u i + w i) v k = diagonal u v k + diagonal w v k
  | 0, u, w => by show (u 0 + w 0) * v 0 = u 0 * v 0 + w 0 * v 0; constructive_ring
  | k + 1, u, w => by
    show (u 0 + w 0) * v (k + 1) + diagonal (fun i => rest u i + rest w i) v k
      = u 0 * v (k + 1) + diagonal (rest u) v k + (w 0 * v (k + 1) + diagonal (rest w) v k)
    rw [diagonal_add v k (rest u) (rest w)]; constructive_ring

theorem diagonal_scale_left (c : R) (v : Nat → R) : ∀ k (u : Nat → R),
    diagonal (fun i => c * u i) v k = c * diagonal u v k
  | 0, u => by show c * u 0 * v 0 = c * (u 0 * v 0); constructive_ring
  | k + 1, u => by
    show c * u 0 * v (k + 1) + diagonal (fun i => c * rest u i) v k = c * (u 0 * v (k + 1) + diagonal (rest u) v k)
    rw [diagonal_scale_left c v k (rest u)]; constructive_ring

theorem diagonal_scale_right (c : R) (v : Nat → R) : ∀ k (u : Nat → R),
    diagonal u (fun i => c * v i) k = c * diagonal u v k
  | 0, u => by show u 0 * (c * v 0) = c * (u 0 * v 0); constructive_ring
  | k + 1, u => by
    show u 0 * (c * v (k + 1)) + diagonal (rest u) (fun i => c * v i) k = c * (u 0 * v (k + 1) + diagonal (rest u) v k)
    rw [diagonal_scale_right c v k (rest u)]; constructive_ring

/-- **The product rule, on series.** In plain words: k times a product whose places add to k is i times it plus j times it.
Formally: with w k the whole number k, w (k+1) times the (k+1)-th diagonal of u and v is the k-th diagonal of u's slope and v,
plus that of u and v's slope, where the slope of a list u has the entries (i+1)·u (i+1). Familiar name: the Leibniz rule for
power series. -/
theorem product_rule (w : Nat → R) (w0 : w 0 = 0) (ws : ∀ k, w (k + 1) = w k + 1) (v : Nat → R) : ∀ k (u : Nat → R),
    w (k + 1) * diagonal u v (k + 1)
      = diagonal (fun i => w (i + 1) * u (i + 1)) v k + diagonal u (fun i => w (i + 1) * v (i + 1)) k
  | 0, u => by
    show w (0 + 1) * (u 0 * v (0 + 1) + u (0 + 1) * v 0) = w (0 + 1) * u (0 + 1) * v 0 + u 0 * (w (0 + 1) * v (0 + 1))
    constructive_ring
  | k + 1, u => by
    have ih := product_rule w w0 ws v k (rest u)
    have x : diagonal (rest u) v (k + 1) = u (0 + 1) * v (k + 1) + diagonal (rest (rest u)) v k := rfl
    have entries : (fun i => w (i + 1 + 1) * u (i + 1 + 1)) = fun i => w (i + 1) * rest u (i + 1) + rest (rest u) i :=
      funext fun i => by
        show w (i + 1 + 1) * u (i + 1 + 1) = w (i + 1) * u (i + 1 + 1) + u (i + 1 + 1)
        rw [ws (i + 1)]; constructive_ring
    have shifted : diagonal (fun i => w (i + 1 + 1) * u (i + 1 + 1)) v k
        = diagonal (fun i => w (i + 1) * rest u (i + 1)) v k + diagonal (rest (rest u)) v k := by
      rw [entries]; exact diagonal_add v k (fun i => w (i + 1) * rest u (i + 1)) (rest (rest u))
    show w (k + 1 + 1) * (u 0 * v (k + 1 + 1) + diagonal (rest u) v (k + 1))
      = w (0 + 1) * u (0 + 1) * v (k + 1) + diagonal (fun i => w (i + 1 + 1) * u (i + 1 + 1)) v k
        + (u 0 * (w (k + 1 + 1) * v (k + 1 + 1)) + diagonal (rest u) (fun i => w (i + 1) * v (i + 1)) k)
    rw [shifted, ws (k + 1), ws 0, w0]
    rw [x] at ih ⊢
    generalize diagonal (fun i => w (i + 1) * rest u (i + 1)) v k = A at ih ⊢
    generalize diagonal (rest u) (fun i => w (i + 1) * v (i + 1)) k = B at ih ⊢
    generalize diagonal (rest (rest u)) v k = E at ih ⊢
    calc (w (k + 1) + 1) * (u 0 * v (k + 1 + 1) + (u (0 + 1) * v (k + 1) + E))
        = u 0 * ((w (k + 1) + 1) * v (k + 1 + 1)) + (u (0 + 1) * v (k + 1) + E)
          + w (k + 1) * (u (0 + 1) * v (k + 1) + E) := by constructive_ring
      _ = u 0 * ((w (k + 1) + 1) * v (k + 1 + 1)) + (u (0 + 1) * v (k + 1) + E) + (A + B) := by rw [ih]
      _ = _ := by constructive_ring

/-- **The diagonals of two growing lists are the growing list of the sum.** A list grows at the rate p when it starts at 1
and k + 1 times the entry after the k-th is p times the k-th, as pᵏ/k! does. If t grows at the rate p, s at q, and z at
p + q, then the diagonals of t and s are z. -/
theorem diagonal_of_growing {w : Nat → R} (w0 : w 0 = 0) (ws : ∀ k, w (k + 1) = w k + 1)
    (inverse : ∀ k, ∃ r, r * w (k + 1) = 1) {t s z : Nat → R} {p q : R} (t0 : t 0 = 1) (s0 : s 0 = 1) (z0 : z 0 = 1)
    (ht : ∀ k, w (k + 1) * t (k + 1) = p * t k) (hs : ∀ k, w (k + 1) * s (k + 1) = q * s k)
    (hz : ∀ k, w (k + 1) * z (k + 1) = (p + q) * z k) : ∀ k, diagonal t s k = z k
  | 0 => by show t 0 * s 0 = z 0; rw [t0, s0, z0]; constructive_ring
  | k + 1 => by
    obtain ⟨r, hr⟩ := inverse k
    have l := product_rule w w0 ws s k t
    rw [show (fun i => w (i + 1) * t (i + 1)) = fun i => p * t i from funext ht,
      show (fun i => w (i + 1) * s (i + 1)) = fun i => q * s i from funext hs, diagonal_scale_left p s k t,
      diagonal_scale_right q s k t,
      diagonal_of_growing w0 ws inverse t0 s0 z0 ht hs hz k] at l
    calc diagonal t s (k + 1) = r * w (k + 1) * diagonal t s (k + 1) := by rw [hr]; constructive_ring
      _ = r * (w (k + 1) * diagonal t s (k + 1)) := by constructive_ring
      _ = r * (p * z k + q * z k) := by rw [l]
      _ = r * ((p + q) * z k) := by constructive_ring
      _ = r * (w (k + 1) * z (k + 1)) := by rw [hz]
      _ = r * w (k + 1) * z (k + 1) := by constructive_ring
      _ = z (k + 1) := by rw [hr]; constructive_ring

theorem sumTo_rest (u : Nat → R) : ∀ n, sumTo (n + 1) u = u 0 + sumTo n (rest u)
  | 0 => by show 0 + u 0 = u 0 + 0; constructive_ring
  | n + 1 => by
    show sumTo (n + 1) u + u (n + 1) = u 0 + (sumTo n (rest u) + u (n + 1))
    rw [sumTo_rest u n]; constructive_ring

/-- The first diagonals, added up: the first row, and the diagonals of the square without it. -/
theorem triangle_rest (u v : Nat → R) : ∀ n,
    sumTo (n + 1) (diagonal u v) = u 0 * sumTo (n + 1) v + sumTo n (diagonal (rest u) v)
  | 0 => by show 0 + u 0 * v 0 = u 0 * (0 + v 0) + 0; constructive_ring
  | n + 1 => by
    show sumTo (n + 1) (diagonal u v) + (u 0 * v (n + 1) + diagonal (rest u) v n)
      = u 0 * (sumTo (n + 1) v + v (n + 1)) + (sumTo n (diagonal (rest u) v) + diagonal (rest u) v n)
    rw [triangle_rest u v n]; constructive_ring

/-- **The square is its triangle and its corner**: the product of two sums of n terms is the first n diagonals and what lies
past them. -/
theorem square (v : Nat → R) : ∀ n (u : Nat → R), sumTo n u * sumTo n v = sumTo n (diagonal u v) + corner u v n
  | 0, u => by show (0 : R) * 0 = 0 + 0; constructive_ring
  | n + 1, u => by
    have ih := square v n (rest u)
    rw [triangle_rest u v n, sumTo_rest u n]
    show (u 0 + sumTo n (rest u)) * (sumTo n v + v n)
      = u 0 * (sumTo n v + v n) + sumTo n (diagonal (rest u) v) + (corner (rest u) v n + sumTo n (rest u) * v n)
    calc (u 0 + sumTo n (rest u)) * (sumTo n v + v n)
        = u 0 * (sumTo n v + v n) + sumTo n (rest u) * sumTo n v + sumTo n (rest u) * v n := by constructive_ring
      _ = _ := by rw [ih]; constructive_ring

end Ring

/-! ## The corner on the fractions -/

section Bounds
open OrderedFieldFacts WholeRoot ExpSeries

theorem sumTo_within {u U : Nat → Fraction} (h : ∀ i, u i ≤ U i ∧ -U i ≤ u i) : ∀ n,
    sumTo n u ≤ sumTo n U ∧ -sumTo n U ≤ sumTo n u
  | 0 => by show (0 : Fraction) ≤ 0 ∧ -(0 : Fraction) ≤ 0; decide +kernel
  | n + 1 => by
    obtain ⟨a, b⟩ := sumTo_within h n
    obtain ⟨c, d⟩ := h n
    show sumTo n u + u n ≤ sumTo n U + U n ∧ -(sumTo n U + U n) ≤ sumTo n u + u n
    constructor <;> constructive_linarith

/-- Entries of either sign leave a corner no larger than their sizes do. -/
theorem corner_within {v V : Nat → Fraction} (hv : ∀ i, v i ≤ V i ∧ -V i ≤ v i) : ∀ n {u U : Nat → Fraction},
    (∀ i, u i ≤ U i ∧ -U i ≤ u i) → corner u v n ≤ corner U V n ∧ -corner U V n ≤ corner u v n
  | 0, _, _, _ => by show (0 : Fraction) ≤ 0 ∧ -(0 : Fraction) ≤ 0; decide +kernel
  | n + 1, u, U, hu => by
    have hr : ∀ i, rest u i ≤ rest U i ∧ -rest U i ≤ rest u i := fun i => hu (i + 1)
    obtain ⟨a, b⟩ := corner_within hv n hr
    obtain ⟨c, d⟩ := abs_mul_le (sumTo_within hr n) (hv n)
    show corner (rest u) v n + sumTo n (rest u) * v n ≤ corner (rest U) V n + sumTo n (rest U) * V n ∧
      -(corner (rest U) V n + sumTo n (rest U) * V n) ≤ corner (rest u) v n + sumTo n (rest u) * v n
    generalize sumTo n (rest u) * v n = x at *; generalize sumTo n (rest U) * V n = X at *
    constructor <;> constructive_linarith

theorem sumTo_nonneg {U : Nat → Fraction} (h : ∀ i, 0 ≤ U i) : ∀ n, 0 ≤ sumTo n U
  | 0 => le_refl
  | n + 1 => add_nonneg (sumTo_nonneg h n) (h n)

/-- More terms not below zero add up to no less. -/
theorem sumTo_le {U : Nat → Fraction} (h : ∀ i, 0 ≤ U i) (n : Nat) : ∀ j, sumTo n U ≤ sumTo (n + j) U
  | 0 => le_refl
  | j + 1 => by
    have a := sumTo_le h n j; have b := h (n + j)
    show sumTo n U ≤ sumTo (n + j) U + U (n + j)
    constructive_linarith

theorem diagonal_nonneg {V : Nat → Fraction} (hV : ∀ i, 0 ≤ V i) : ∀ k {U : Nat → Fraction}, (∀ i, 0 ≤ U i) →
    0 ≤ diagonal U V k
  | 0, _, hU => mul_nonneg (hU 0) (hV 0)
  | k + 1, _, hU => add_nonneg (mul_nonneg (hU 0) (hV (k + 1))) (diagonal_nonneg hV k fun i => hU (i + 1))

/-- **A rectangle fits in a larger triangle**: with no entry below zero, n rows of m products are all among the first n + m
diagonals. -/
theorem square_le_triangle {V : Nat → Fraction} (hV : ∀ i, 0 ≤ V i) (m : Nat) : ∀ n {U : Nat → Fraction}, (∀ i, 0 ≤ U i) →
    sumTo n U * sumTo m V ≤ sumTo (n + m) (diagonal U V)
  | 0, U, hU => by
    show (0 : Fraction) * sumTo m V ≤ sumTo (0 + m) (diagonal U V)
    rw [OrderedFieldFacts.zero_mul]; exact sumTo_nonneg (fun k => diagonal_nonneg hV k hU) _
  | n + 1, U, hU => by
    have a := square_le_triangle hV m n (U := rest U) fun i => hU (i + 1)
    have b := sumTo_le hV m (n + 1)
    rw [show m + (n + 1) = n + m + 1 by rw [← Nat.add_assoc, Nat.add_comm m n]] at b
    have b := mul_le_mul_of_nonneg_left b (hU 0)
    rw [show n + 1 + m = n + m + 1 from Nat.add_right_comm n 1 m, triangle_rest U V (n + m), sumTo_rest U n]
    show (U 0 + sumTo n (rest U)) * sumTo m V ≤ U 0 * sumTo (n + m + 1) V + sumTo (n + m) (diagonal (rest U) V)
    rw [show (U 0 + sumTo n (rest U)) * sumTo m V = U 0 * sumTo m V + sumTo n (rest U) * sumTo m V by constructive_ring]
    generalize sumTo n (rest U) * sumTo m V = x at *; generalize U 0 * sumTo m V = y at *
    generalize U 0 * sumTo (n + m + 1) V = z at *
    constructive_linarith

/-! ## The exponential's series -/

theorem sum_eq (q : Fraction) : ∀ n, sum q n = sumTo n (term q)
  | 0 => rfl
  | n + 1 => by show sum q n + term q n = sumTo n (term q) + term q n; rw [sum_eq q n]

/-- The terms qᵏ/k! grow at the rate q. -/
theorem term_grows (q : Fraction) (k : Nat) : ((k + 1 : Nat) : Fraction) * term q (k + 1) = q * term q k := by
  have i := part_inv k
  show ((k + 1 : Nat) : Fraction) * (term q k * q * ((k + 1 : Nat) : Fraction)⁻¹) = q * term q k
  generalize ((k + 1 : Nat) : Fraction)⁻¹ = r at *; generalize ((k + 1 : Nat) : Fraction) = c at *
  calc c * (term q k * q * r) = c * r * (q * term q k) := by constructive_ring
    _ = q * term q k := by rw [i]; constructive_ring

/-- **The diagonals of eᵖ and e^q are the terms of eᵖ⁺^q**: the pⁱ/i! · qʲ/j! with i + j = k add up to (p + q)ᵏ/k!.
Familiar name: the binomial theorem, divided by k!. -/
theorem diagonal_term (p q : Fraction) (k : Nat) : diagonal (term p) (term q) k = term (p + q) k :=
  diagonal_of_growing (w := fun k => ((k : Nat) : Fraction))
    (show ((0 : Nat) : Fraction) = 0 by decide +kernel) cast_succ
    (fun k => ⟨((k + 1 : Nat) : Fraction)⁻¹, (OrderedFieldFacts.mul_comm _ _).trans (part_inv k)⟩) rfl rfl rfl
    (term_grows p) (term_grows q) (term_grows (p + q)) k

/-- The first n terms of each series, multiplied: the first n terms of the sum's, and the corner. -/
theorem sum_mul_sum (p q : Fraction) (n : Nat) :
    sum p n * sum q n = sum (p + q) n + corner (term p) (term q) n := by
  have s := square (term q) n (term p)
  rw [show diagonal (term p) (term q) = term (p + q) from funext (diagonal_term p q)] at s
  rw [sum_eq p, sum_eq q, sum_eq (p + q)]; exact s

/-- Past the start the terms only get smaller. -/
theorem term_le_term {B : Fraction} (hB : 0 ≤ B) {M : Nat} (hM : 2 * B ≤ ((M + 1 : Nat) : Fraction)) : ∀ j,
    term B (M + j) ≤ term B M
  | 0 => le_refl
  | j + 1 => by
    have a := term_le_term hB hM j; have c := term_nonneg hB (M + j + 1)
    have b := term_halves hB (k := M + j)
      (le_trans hM (natCast_le_natCast_of_le (Nat.succ_le_succ (Nat.le_add_right M j))))
    show term B (M + j + 1) ≤ term B M
    constructive_linarith

/-- **The corner shrinks away**: the corner of the square on the terms of e^B is at most twice the n-th term for 2B, once n is
past the start. -/
theorem corner_shrinks {B : Fraction} (hB : 0 ≤ B) {n : Nat} (hn : 2 * (B + B) ≤ ((n + 1 : Nat) : Fraction)) :
    corner (term B) (term B) n ≤ 2 * term (B + B) n := by
  have fits := square_le_triangle (term_nonneg hB) n n (term_nonneg hB)
  rw [show diagonal (term B) (term B) = term (B + B) from funext (diagonal_term B B), ← sum_eq, ← sum_eq, sum_mul_sum] at fits
  have tail := tail_le (add_nonneg hB hB) hn n
  constructive_linarith

/-- So for p and q between −B and B, the product of the two sums of n terms misses the sum's by no more than that. -/
theorem gap {p q B : Fraction} (hB : 0 ≤ B) (hp : p ≤ B ∧ -B ≤ p) (hq : q ≤ B ∧ -B ≤ q) {n : Nat}
    (hn : 2 * (B + B) ≤ ((n + 1 : Nat) : Fraction)) :
    sum p n * sum q n - sum (p + q) n ≤ 2 * term (B + B) n ∧ -(2 * term (B + B) n) ≤ sum p n * sum q n - sum (p + q) n := by
  have small := corner_within (term_le hq) n (term_le hp)
  have shrinks := corner_shrinks hB hn
  rw [sum_mul_sum p q]
  obtain ⟨a, b⟩ := small
  constructor <;> constructive_linarith

/-- For q no further than κ below zero, the sum is at least 1 + q, to within κ². -/
theorem one_add_le_sum {q κ : Fraction} (h0 : 0 ≤ κ) (h1 : 2 * κ ≤ 3) (hq : -κ ≤ q) {n : Nat} (hn : 2 ≤ n) :
    1 + q ≤ sum q n + κ * κ := by
  have sq := mul_nonneg h0 h0
  if up : 0 ≤ q then
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have a := sumTo_le (term_nonneg up) 2 j
    rw [← sum_eq, ← sum_eq] at a
    have s : sum q 2 = 1 + q := by
      show 0 + 1 + 1 * q * ((1 : Nat) : Fraction)⁻¹ = _
      rw [cast_one, inv_one]; constructive_ring
    rw [s] at a
    generalize κ * κ = K at *
    constructive_linarith
  else
    have down := le_of_lt (lt_of_not_le up)
    have a := (sum_near_zero h0 h1 ⟨le_trans down h0, hq⟩ n hn).2
    generalize κ * κ = K at *
    constructive_linarith

end Bounds

end RealityCheck.SeriesProduct

/-! ## The exponential on the constructive reals -/

namespace RealityCheck.ConstructiveReal

open Lean.Grind Constructive SettlingRun ConstructiveOrderedField

/-- **Growing twice multiplies**: eᵃ⁺ᵇ = eᵃ·eᵇ. In plain words: grow for a time a, then for a time b, and the two factors
multiply. Formally, for every two constructive reals a and b. -/
theorem exp_add (a b : ConstructiveReal) : exp (a + b) = exp a * exp b := by
  induction a using ind with | h x =>
  induction b using ind with | h y =>
  refine sound (x := runOf _ ExpSeries.evenly (add x y)) (y := mul (runOf _ ExpSeries.evenly x) (runOf _ ExpSeries.evenly y))
    fun ε hε => ?_
  obtain ⟨B, hB, bx, bY⟩ := bounded_two x y
  have hB' := OrderedFieldFacts.le_of_lt hB
  have hBB := OrderedFieldFacts.add_nonneg hB' hB'
  obtain ⟨M, hM, small⟩ := ExpSeries.term_small hBB (half_pos hε)
  refine ⟨M, fun n hn => ?_⟩
  have start : 2 * (B + B) ≤ ((n + 1 : Nat) : Fraction) :=
    OrderedFieldFacts.le_trans hM (OrderedFieldFacts.natCast_le_natCast_of_le (Nat.succ_le_succ hn))
  have less : ExpSeries.term (B + B) n ≤ ExpSeries.term (B + B) M := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact SeriesProduct.term_le_term hBB hM j
  obtain ⟨g1, g2⟩ := SeriesProduct.gap hB' (bx n) (bY n) start
  have e := half_add ε
  show ExpSeries.sum (x.at_ n + y.at_ n) n - ExpSeries.sum (x.at_ n) n * ExpSeries.sum (y.at_ n) n ≤ ε ∧
    ExpSeries.sum (x.at_ n) n * ExpSeries.sum (y.at_ n) n - ExpSeries.sum (x.at_ n + y.at_ n) n ≤ ε
  generalize ExpSeries.sum (x.at_ n) n * ExpSeries.sum (y.at_ n) n = P at *; generalize ε * (1 / 2) = h at *
  constructor <;> constructive_linarith

/-- Growing and then shrinking as much brings you back: eᵃ·e⁻ᵃ = 1. -/
theorem exp_mul_exp_neg (a : ConstructiveReal) : exp a * exp (-a) = 1 := by
  rw [← exp_add, show a + -a = 0 by constructive_ring, exp_zero]

/-- eᵃ is a square, so it is not below zero, and it has a reciprocal, so it is above zero. -/
theorem exp_pos (a : ConstructiveReal) : 0 < exp a := by
  have not_below : ∀ c : ConstructiveReal, 0 ≤ exp c := fun c => by
    obtain ⟨t, e⟩ : ∃ t : ConstructiveReal, 2 * t = 1 := ⟨ConstructiveOrderedField.recip _ Slope.two_pos, mul_recip _ Slope.two_pos⟩
    have half : c = c * t + c * t := by
      calc c = c * (2 * t) := by rw [e]; constructive_ring
        _ = c * t + c * t := by constructive_ring
    rw [half, exp_add]; exact mul_self_nonneg _
  have one := exp_mul_exp_neg a
  rcases lt_or_lt (zero_lt_one (α := ConstructiveReal)) (exp a) with h | h
  · exact h
  · -- eᵃ below 1 makes e⁻ᵃ at least 1, and eᵃ is one over it
    have big : 1 ≤ exp (-a) := by
      refine Slope.le_of_eq_add ?_ (mul_nonneg (not_below (-a)) (le_of_lt (lt_iff_sub_pos.mp h)))
      calc exp (-a) = exp a * exp (-a) + exp (-a) * (1 - exp a) := by constructive_ring
        _ = 1 + exp (-a) * (1 - exp a) := by rw [one]
    refine pos_of_mul_pos (lt_of_lt_of_le zero_lt_one big) ?_
    rw [show exp (-a) * exp a = exp a * exp (-a) by constructive_ring, one]
    exact zero_lt_one

/-- **Growth is at least a straight line's**: 1 + a ≤ eᵃ, for a not below zero. -/
theorem one_add_le_exp {a : ConstructiveReal} (h : 0 ≤ a) : 1 + a ≤ exp a := by
  induction a using ind with | h x =>
  refine (mk_le_mk_iff (x := add (const 1) x) (y := runOf _ ExpSeries.evenly x)).mpr fun ε hε => ?_
  obtain ⟨κ, hκ, κ1, κε⟩ : ∃ κ : Fraction, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ ε := by
    if k : ε ≤ 1 then exact ⟨ε, hε, k, OrderedFieldFacts.le_refl⟩
    else exact ⟨1, by decide +kernel, OrderedFieldFacts.le_refl, OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_not_le k)⟩
  have hκ' := OrderedFieldFacts.le_of_lt hκ
  obtain ⟨N, hN⟩ := (mk_le_mk_iff (x := const 0)).mp h κ hκ
  refine ⟨2 + N, fun n hn => ?_⟩
  have near : (0 : Fraction) ≤ x.at_ n + κ := hN n (Nat.le_trans (Nat.le_add_left N 2) hn)
  have low := SeriesProduct.one_add_le_sum (q := x.at_ n) hκ' (by constructive_linarith) (by constructive_linarith)
    (Nat.le_trans (Nat.le_add_right 2 N) hn)
  have sq := OrderedFieldFacts.mul_le_mul_of_nonneg_left κ1 hκ'
  rw [OrderedFieldFacts.mul_one] at sq
  show 1 + x.at_ n ≤ ExpSeries.sum (x.at_ n) n + ε
  generalize κ * κ = K at *
  constructive_linarith

/-- For a above zero, eᵃ is above 1. -/
theorem one_lt_exp {a : ConstructiveReal} (h : 0 < a) : 1 < exp a :=
  lt_of_lt_of_le (Slope.lt_of_eq_add rfl h) (one_add_le_exp (le_of_lt h))

/-- What e gains from a to b is eᵃ times what it gains from 0 to b − a. -/
theorem exp_gain (a b : ConstructiveReal) : exp b = exp a + exp a * (exp (b - a) - 1) := by
  calc exp b = exp (a + (b - a)) := by rw [show a + (b - a) = b by constructive_ring]
    _ = exp a + exp a * (exp (b - a) - 1) := by rw [exp_add]; constructive_ring

/-- **The exponential rises.** -/
theorem exp_le_exp {a b : ConstructiveReal} (h : a ≤ b) : exp a ≤ exp b := by
  have h := le_iff_sub_nonneg.mp h
  have up : 0 ≤ exp (b - a) - 1 := le_iff_sub_nonneg.mp (le_trans (Slope.le_of_eq_add rfl h) (one_add_le_exp h))
  exact Slope.le_of_eq_add (exp_gain a b) (mul_nonneg (le_of_lt (exp_pos a)) up)

/-- It rises strictly: a later number has a larger exponential. -/
theorem exp_lt_exp {a b : ConstructiveReal} (h : a < b) : exp a < exp b :=
  Slope.lt_of_eq_add (exp_gain a b) (mul_pos (exp_pos a) (lt_iff_sub_pos.mp (one_lt_exp (lt_iff_sub_pos.mp h))))

/-- **And back**: of two numbers the one with the larger exponential is larger. -/
theorem lt_of_exp_lt {a b : ConstructiveReal} (h : exp a < exp b) : a < b := by
  have gain := lt_iff_sub_pos.mp h
  rw [show exp b - exp a = exp a * (exp (b - a) - 1) by rw [exp_gain a b]; constructive_ring] at gain
  have up := pos_of_mul_pos (exp_pos a) gain
  refine lt_iff_sub_pos.mpr ?_
  generalize b - a = d at *
  have d0 : 0 ≤ d := le_iff_not_lt.mpr fun k => by
    have e := exp_lt_exp k
    rw [exp_zero] at e
    exact ConstructiveOrderedField.lt_irrefl _ (lt_trans (lt_iff_sub_pos.mpr up) e)
  -- either d is above 0 already, or it is below 1, where eᵈ is at most 1 + d + d²
  rcases lt_or_lt (zero_lt_one (α := ConstructiveReal)) d with k | k
  · exact k
  · have near := (exp_near_zero d0 (le_of_lt k) (le_refl d) (Slope.le_of_eq_add (c := d + d) (by constructive_ring) (add_nonneg d0 d0))).1
    refine pos_of_mul_pos (a := 1 + d) (lt_of_lt_of_le zero_lt_one (Slope.le_of_eq_add rfl d0))
      (lt_of_lt_of_le up (Slope.le_of_eq_add (c := 1 + d + d * d - exp d) (by constructive_ring) (le_iff_sub_nonneg.mp near)))

/-- For a above zero, e⁻ᵃ is below 1. -/
theorem exp_neg_lt_one {a : ConstructiveReal} (h : 0 < a) : exp (-a) < 1 := by
  have := exp_lt_exp (Slope.lt_of_eq_add (a := -a) (b := 0) (by constructive_ring) h)
  rwa [exp_zero] at this

end RealityCheck.ConstructiveReal
