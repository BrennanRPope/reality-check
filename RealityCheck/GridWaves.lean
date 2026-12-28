import RealityCheck.Uncertainty
import RealityCheck.Exchange
import RealityCheck.SeriesProduct
import RealityCheck.Turning

/-!
# Waves on a row of points, without choice

A wave on finitely many points, with a value at each: a number, a spinor, or anything with an inner product (`InnerProduct`). The
picture: beads on a string, evenly spaced. Position reads each bead's place; momentum compares each bead with its two neighbours.

- **The uncertainty bound on every grid** (`grid_uncertainty`). For any number of points, any even spacing and any two centres,
  ‖(x − p)ψ‖² · ‖(P − q)ψ‖² is at least a quarter of L², where L is the real part of ⟨ψ | ψ moved by one step⟩. The picture: walk
  along the string link by link. Each link is met once going up and once going down, and the two meetings read places one step
  apart, so in the difference of the two orders every place cancels and one spacing per link is left. For a wave that hardly
  changes over a step, L is nearly ‖ψ‖², and the bound is the usual one with ħ = 1.
- **Position and momentum are symmetric** between any two waves (`place_symmetric`, `momentum_symmetric`), and an even row of points is
  a ladder (`grid_ladder`): the bound is the one every ladder of steps has (`InnerProduct.Ladder.uncertainty`).
- **It needs that L** (`one_point_no_spread`): a wave sitting on one point has no spread in place at all, so the bound with ‖ψ‖² in
  place of L fails on every grid.
- **No finite table keeps the rule xp − px = c** (`no_finite_rule`). On finitely many points every product x·p on the diagonal is
  a trade between two points, and trades add up to nothing (`Exchange.pairwise_total`). So it holds over any field of
  characteristic 0 (`no_finite_rule_charZero`), as well as for amplitudes on any numbers a theory can bring.
- **What a ring keeps instead** (`ring_rule`): multiply the value at point j by ζʲ, where ζᴺ = 1, and move every value n points
  round the ring; the two orders differ by the factor ζⁿ, exactly. On the line it is the same with e^(ist) (`line_rule`). The ring's
  waves have one amplitude at each place, the line's any values amplitudes can scale; ζ is handed in, not built.

Known mathematics and physics (Weyl 1927; Robertson 1929; Schwinger 1960). It hands over no model. On any numbers a theory can
bring, the line's rule on the constructive reals; core Lean only, no choice.
-/

namespace RealityCheck.GridWaves

open Lean.Grind Constructive ConstructiveOrderedField Exchange

/-! ## Sums of amplitudes -/

section Waves
variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]

theorem conj_ofScalar (r : α) : Cx.conj (Cx.ofScalar r) = Cx.ofScalar r :=
  Cx.ext' rfl (show -(0 : α) = 0 by constructive_ring)

theorem sumTo_conj (n : Nat) (g : Nat → Cx α) : sumTo n (fun k => Cx.conj (g k)) = Cx.conj (sumTo n g) := by
  induction n with
  | zero => exact Cx.ext' rfl (show (0 : α) = -0 by constructive_ring)
  | succ n ih =>
    show sumTo n (fun k => Cx.conj (g k)) + Cx.conj (g n) = Cx.conj (sumTo n g + g n)
    rw [ih, Cx.conj_add]

theorem sumTo_re_nonneg (n : Nat) (g : Nat → Cx α) (h : ∀ k, 0 ≤ (g k).re) : 0 ≤ (sumTo n g).re := by
  induction n with
  | zero => exact le_refl (0 : α)
  | succ n ih => exact add_nonneg ih (h n)

/-! ## Waves on n points -/

variable {V : Type} (K : InnerProduct α V)

/-- **Waves on the first n points**, with values in V: add and scale at each point, and add up the values' inner products. -/
def onGrid (n : Nat) : InnerProduct α (Nat → V) where
  add ψ φ := fun k => K.add (ψ k) (φ k)
  smul a ψ := fun k => K.smul a (ψ k)
  inner ψ φ := sumTo n fun k => K.inner (ψ k) (φ k)
  inner_add ψ φ χ := (sumTo_congr n fun k _ => K.inner_add (ψ k) (φ k) (χ k)).trans (sumTo_add n _ _)
  inner_smul ψ a φ := (sumTo_congr n fun k _ => K.inner_smul (ψ k) a (φ k)).trans (sumTo_scale n a _)
  inner_conj ψ φ := (sumTo_congr n fun k _ => K.inner_conj (ψ k) (φ k)).trans (sumTo_conj n _)
  inner_nonneg ψ := sumTo_re_nonneg n _ fun k => K.inner_nonneg (ψ k)

/-- Position: the value at point k is multiplied by that point's place x k. -/
def place (x : Nat → α) (ψ : Nat → V) : Nat → V := fun k => K.smul (Cx.ofScalar (x k)) (ψ k)

/-- The wave moved by one step: the value at k is the one that was at k + 1, and nothing comes in past the last point n. -/
def up (n : Nat) (ψ : Nat → V) : Nat → V := fun k => if k < n then ψ (k + 1) else K.smul 0 (ψ k)

/-- The wave moved by one step the other way: the value at k + 1 is the one that was at k, and nothing comes in at 0. -/
def dn (ψ : Nat → V) : Nat → V
  | 0 => K.smul 0 (ψ 0)
  | k + 1 => ψ k

/-- Momentum on the points 0 to n: −i·c times the value one step on less the value one step back (`InnerProduct.stepMomentum`). With
c = 1/(2a), a the spacing, it is −i times the slope between the two neighbours. -/
def momentum (n : Nat) (c : α) : (Nat → V) → Nat → V := (onGrid K (n + 1)).stepMomentum (up K n) (dn K) c

theorem inner_nothing (s t : V) : K.inner s (K.smul 0 t) = 0 := by rw [K.inner_smul]; constructive_ring

theorem inner_up (n : Nat) (φ ψ : Nat → V) :
    (onGrid K (n + 1)).inner φ (up K n ψ) = sumTo n fun k => K.inner (φ k) (ψ (k + 1)) := by
  show sumTo n (fun k => K.inner (φ k) (up K n ψ k)) + K.inner (φ n) (up K n ψ n) = _
  rw [show up K n ψ n = K.smul 0 (ψ n) from if_neg (Nat.lt_irrefl n), inner_nothing,
    sumTo_congr n (g := fun k => K.inner (φ k) (up K n ψ k)) (h := fun k => K.inner (φ k) (ψ (k + 1))) fun k hk => congrArg (K.inner (φ k)) (if_pos hk)]
  constructive_ring

theorem inner_dn (n : Nat) (φ ψ : Nat → V) :
    (onGrid K (n + 1)).inner φ (dn K ψ) = sumTo n fun k => K.inner (φ (k + 1)) (ψ k) := by
  show sumTo (n + 1) (fun k => K.inner (φ k) (dn K ψ k)) = _
  rw [SeriesProduct.sumTo_rest]
  show K.inner (φ 0) (K.smul 0 (ψ 0)) + sumTo n (fun k => K.inner (φ (k + 1)) (ψ k)) = _
  rw [inner_nothing]; constructive_ring

/-- **Position is symmetric**: between any two waves, it may act on either. -/
theorem place_symmetric (n : Nat) (x : Nat → α) : (onGrid K n).Symmetric (place K x) := fun φ ψ => by
  refine sumTo_congr n fun k _ => ?_
  show K.inner (φ k) (K.smul (Cx.ofScalar (x k)) (ψ k)) = K.inner (K.smul (Cx.ofScalar (x k)) (φ k)) (ψ k)
  rw [K.inner_smul, K.smul_inner, conj_ofScalar]

/-- Overlapping with a wave moved one way is overlapping the other wave moved back. -/
theorem up_back (n : Nat) (φ ψ : Nat → V) : (onGrid K (n + 1)).inner φ (up K n ψ) = (onGrid K (n + 1)).inner (dn K φ) ψ := by
  rw [(onGrid K (n + 1)).inner_conj ψ (dn K φ), inner_up, inner_dn, ← sumTo_conj]
  exact sumTo_congr n fun k _ => K.inner_conj (ψ (k + 1)) (φ k)

/-- **Momentum is symmetric** too, on every grid and between any two waves. -/
theorem momentum_symmetric (n : Nat) (c : α) : (onGrid K (n + 1)).Symmetric (momentum K n c) :=
  InnerProduct.stepMomentum_symmetric (up_back K n) c

/-- **An evenly spaced row of points is a ladder**: stepping along it moves the place by one spacing a. -/
theorem grid_ladder (n : Nat) {x : Nat → α} {a : α} (even : ∀ k, x (k + 1) = x k + a) :
    (onGrid K (n + 1)).Ladder (place K x) (up K n) (dn K) a where
  symm := place_symmetric K (n + 1) x
  back := up_back K n
  up φ ψ := by
    have links : (sumTo n fun k => K.inner (φ k) (place K x ψ (k + 1)))
        = (sumTo n fun k => K.inner (place K x φ k) (ψ (k + 1))) + Cx.ofScalar a * sumTo n fun k => K.inner (φ k) (ψ (k + 1)) := by
      rw [← sumTo_scale, ← sumTo_add]
      refine sumTo_congr n fun k _ => ?_
      show K.inner (φ k) (K.smul (Cx.ofScalar (x (k + 1))) (ψ (k + 1)))
        = K.inner (K.smul (Cx.ofScalar (x k)) (φ k)) (ψ (k + 1)) + Cx.ofScalar a * K.inner (φ k) (ψ (k + 1))
      rw [K.inner_smul, K.smul_inner, conj_ofScalar, even k, Cx.ofScalar_add]; constructive_ring
    rw [place_symmetric K (n + 1) x φ (up K n ψ), inner_up, inner_up, inner_up, links]; constructive_ring
  down φ ψ := by
    have links : (sumTo n fun k => K.inner (place K x φ (k + 1)) (ψ k))
        = (sumTo n fun k => K.inner (φ (k + 1)) (place K x ψ k)) + Cx.ofScalar a * sumTo n fun k => K.inner (φ (k + 1)) (ψ k) := by
      rw [← sumTo_scale, ← sumTo_add]
      refine sumTo_congr n fun k _ => ?_
      show K.inner (K.smul (Cx.ofScalar (x (k + 1))) (φ (k + 1))) (ψ k)
        = K.inner (φ (k + 1)) (K.smul (Cx.ofScalar (x k)) (ψ k)) + Cx.ofScalar a * K.inner (φ (k + 1)) (ψ k)
      rw [K.inner_smul, K.smul_inner, conj_ofScalar, even k, Cx.ofScalar_add]; constructive_ring
    rw [place_symmetric K (n + 1) x φ (dn K ψ), inner_dn, inner_dn, inner_dn, links]; constructive_ring

/-- **The two orders on a grid**: with even spacing a and c = 1/(2a), ⟨xψ | Pψ⟩ − ⟨Pψ | xψ⟩ is i times the real part of
⟨ψ | ψ moved by one step⟩. Every place cancels; each link leaves one spacing. -/
theorem grid_gap (n : Nat) {x : Nat → α} {a c : α} (even : ∀ k, x (k + 1) = x k + a) (hc : 2 * (a * c) = 1) (ψ : Nat → V) :
    (onGrid K (n + 1)).inner (place K x ψ) (momentum K n c ψ) - (onGrid K (n + 1)).inner (momentum K n c ψ) (place K x ψ)
      = Cx.I * Cx.ofScalar ((onGrid K (n + 1)).inner ψ (up K n ψ)).re := (grid_ladder K n even).gap hc ψ

/-- **The uncertainty bound on every grid.** In plain words: on any even row of points, the spread in place times the spread in
momentum, about any two centres, is at least half of how much the wave looks like itself moved by one step. Formally, in squares,
with L = Re⟨ψ | ψ moved by one step⟩, spacing a, c = 1/(2a) and any p and q: L² ≤ 4·‖(x − p)ψ‖²·‖(P − q)ψ‖². For the plain lengths in
place of their squares, use `lengths_bound`. The grid has at least one point; with none, every overlap is an empty sum and both sides
are 0. -/
theorem grid_uncertainty (n : Nat) {x : Nat → α} {a c : α} (even : ∀ k, x (k + 1) = x k + a) (hc : 2 * (a * c) = 1)
    (ψ : Nat → V) (p q : α) :
    ((onGrid K (n + 1)).inner ψ (up K n ψ)).re * ((onGrid K (n + 1)).inner ψ (up K n ψ)).re ≤
      4 * (((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about p (place K x ψ) ψ) ((onGrid K (n + 1)).about p (place K x ψ) ψ)).re *
        ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about q (momentum K n c ψ) ψ)
          ((onGrid K (n + 1)).about q (momentum K n c ψ) ψ)).re) :=
  (grid_ladder K n even).uncertainty hc ψ p q

/-! ## A wave on one point -/

/-- A wave with the value s at the point 0 and nothing elsewhere. -/
def onePoint (s : V) : Nat → V
  | 0 => s
  | _ + 1 => K.smul 0 s

/-- **On one point there is no spread in place**: the wave has the length of s, its spread about its own point is 0, and it looks
nothing like itself moved by a step. So for any s with a length above 0, the bound with ‖ψ‖² in place of L would fail on every grid. -/
theorem one_point_no_spread (n : Nat) (x : Nat → α) (s : V) :
    (onGrid K (n + 1)).inner (onePoint K s) (onePoint K s) = K.inner s s ∧
      (onGrid K (n + 1)).inner ((onGrid K (n + 1)).about (x 0) (place K x (onePoint K s)) (onePoint K s))
        ((onGrid K (n + 1)).about (x 0) (place K x (onePoint K s)) (onePoint K s)) = 0 ∧
      (onGrid K (n + 1)).inner (onePoint K s) (up K n (onePoint K s)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · show sumTo (n + 1) (fun k => K.inner (onePoint K s k) (onePoint K s k)) = _
    rw [SeriesProduct.sumTo_rest]
    show K.inner s s + sumTo n (fun _ => K.inner (K.smul 0 s) (K.smul 0 s)) = K.inner s s
    rw [sumTo_zero n (fun _ => K.inner (K.smul 0 s) (K.smul 0 s)) fun _ => inner_nothing K (K.smul 0 s) s]
    constructive_ring
  · refine sumTo_zero (n + 1) _ fun k => ?_
    cases k with
    | zero =>
      show K.inner _ (K.add (K.smul (Cx.ofScalar (x 0)) s) (K.smul (-(Cx.ofScalar (x 0))) s)) = 0
      rw [K.inner_add, K.inner_smul, K.inner_smul]; constructive_ring
    | succ k =>
      show K.inner _ (K.add (K.smul (Cx.ofScalar (x (k + 1))) (K.smul 0 s)) (K.smul (-(Cx.ofScalar (x 0))) (K.smul 0 s))) = 0
      rw [K.inner_add, K.inner_smul, K.inner_smul, K.inner_smul, K.inner_smul]; constructive_ring
  · rw [inner_up]
    exact sumTo_zero n _ fun k => inner_nothing K _ s

end Waves

/-! ## The rule xp − px = c has no finite table -/

section Table

/-- Read down the diagonal of xp − px on n + 1 points: each product x(i, j)·p(j, i) is met once with a plus and once with a minus, a
trade between i and j, and trades add to nothing. The rule's right side adds to c once per point. So as many c's as there are points
add up to 0, whatever the numbers are. -/
theorem points_times_rule {R : Type} [CommRing R] (n : Nat) (x p : Nat → Nat → R) (c : R)
    (rule : ∀ i, i < n + 1 → sumTo (n + 1) (fun j => x i j * p j i - p i j * x j i) = c) :
    c * sumTo (n + 1) (fun _ => (1 : R)) = 0 := by
  have none : sumTo (n + 1) (fun i => sumTo (n + 1) fun j => x i j * p j i - p i j * x j i) = 0 :=
    pairwise_total (fun i j => x i j * p j i - p i j * x j i)
      (fun i j => show x i j * p j i - p i j * x j i + (x j i * p i j - p j i * x i j) = 0 by constructive_ring)
      (fun i => show x i i * p i i - p i i * x i i = 0 by constructive_ring) (n + 1)
  rw [sumTo_congr (n + 1) (h := fun _ => c * 1) fun i hi => (rule i hi).trans (by constructive_ring), sumTo_scale] at none
  exact none

/-- Adding up n ones gives the number n, in any commutative ring. -/
theorem ones_count {R : Type} [CommRing R] (n : Nat) : sumTo n (fun _ => (1 : R)) = (OfNat.ofNat n : R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumTo n (fun _ => (1 : R)) + 1 = (OfNat.ofNat (n + 1) : R)
    exact (congrArg (· + 1) ih).trans (Semiring.ofNat_succ n).symm

/-- **No finite table keeps the rule xp − px = c**, unless c is 0, over any field in which that many ones don't add up to 0. That is asked
for a reason: where 1 + 1 = 0, two points do keep the rule with c = 1. -/
theorem no_finite_rule_field {K : Type} [Field K] (n : Nat) (ones : sumTo (n + 1) (fun _ => (1 : K)) ≠ 0) (x p : Nat → Nat → K) (c : K)
    (rule : ∀ i, i < n + 1 → sumTo (n + 1) (fun j => x i j * p j i - p i j * x j i) = c) : c = 0 := by
  have none := points_times_rule n x p c rule
  have over := OrderedFieldFacts.mul_inv_cancel _ ones
  generalize sumTo (n + 1) (fun _ => (1 : K)) = N at *
  calc c = c * (N * N⁻¹) := by rw [over]; constructive_ring
    _ = c * N * N⁻¹ := by constructive_ring
    _ = 0 := by rw [none]; constructive_ring

/-- **Over a field of characteristic 0**, where counting up never comes back to 0, no finite table keeps the rule for any number of
points. The points may carry any names: when a list `name` runs through them once each, a table X over the names is x i j = X (name i)
(name j). -/
theorem no_finite_rule_charZero {K : Type} [Field K] [IsCharP K 0] (n : Nat) (x p : Nat → Nat → K) (c : K)
    (rule : ∀ i, i < n + 1 → sumTo (n + 1) (fun j => x i j * p j i - p i j * x j i) = c) : c = 0 :=
  no_finite_rule_field n (fun h => OrderedFieldFacts.charZero_ofNat_ne_zero n ((ones_count (n + 1)).symm.trans h)) x p c rule

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]

theorem ones_pos (n : Nat) : 0 < sumTo (n + 1) fun _ => (1 : α) := by
  induction n with
  | zero => show (0 : α) < 0 + 1; rw [show (0 : α) + 1 = 1 by constructive_ring]; exact zero_lt_one
  | succ n ih => exact add_pos ih zero_lt_one

omit [LE α] [LT α] [ConstructiveOrderedField α] in
/-- Adding up ones is the same among amplitudes as among plain numbers. -/
theorem ones_plain (n : Nat) : sumTo n (fun _ => (1 : Cx α)) = Cx.ofScalar (sumTo n fun _ => (1 : α)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumTo n (fun _ => (1 : Cx α)) + 1 = Cx.ofScalar (sumTo n (fun _ => (1 : α)) + 1)
    rw [ih, Cx.ofScalar_add]; rfl

/-- **No finite table of amplitudes keeps the rule xp − px = c**, unless c is 0, on any numbers a theory can bring, where a number not
0 need not have a reciprocal in hand. -/
theorem no_finite_rule (n : Nat) (x p : Nat → Nat → Cx α) (c : Cx α)
    (rule : ∀ i, i < n + 1 → sumTo (n + 1) (fun j => x i j * p j i - p i j * x j i) = c) : c = 0 := by
  have none := points_times_rule n x p c rule
  rw [ones_plain] at none
  have many := ones_pos (α := α) n
  generalize (sumTo (n + 1) fun _ => (1 : α)) = N at none many
  have re : c.re * N - c.im * 0 = 0 := congrArg Cx.re none
  have im : c.re * 0 + c.im * N = 0 := congrArg Cx.im none
  rw [show c.re * N - c.im * 0 = N * c.re by constructive_ring] at re
  rw [show c.re * 0 + c.im * N = N * c.im by constructive_ring] at im
  exact Cx.ext' (Slope.eq_zero_of_mul (.inr many) re) (Slope.eq_zero_of_mul (.inr many) im)

end Table

/-! ## What a ring of points keeps, and the line -/

section Ring
variable {R : Type} [CommRing R]

/-- The clock: the value at point j is multiplied by ζʲ. -/
def clock (ζ : R) (f : Nat → R) : Nat → R := fun j => ζ ^ j * f j

/-- The shift: every value moves n points round a ring of N points. -/
def shift (N n : Nat) (f : Nat → R) : Nat → R := fun j => f ((j + n) % N)

theorem pow_pow (ζ : R) (m : Nat) : ∀ n : Nat, (ζ ^ m) ^ n = ζ ^ (m * n)
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by rw [Semiring.pow_succ, pow_pow ζ m n, Nat.mul_succ, OrderedFieldFacts.pow_add]

/-- Going round the ring any number of times changes no power of ζ. -/
theorem pow_round {ζ : R} {N : Nat} (h : ζ ^ N = 1) (k : Nat) : ζ ^ (k % N) = ζ ^ k := by
  have e : ζ ^ k = ζ ^ (k % N) * (ζ ^ N) ^ (k / N) := by
    rw [pow_pow, ← OrderedFieldFacts.pow_add, Nat.mod_add_div]
  rw [e, h, OrderedFieldFacts.one_pow, Semiring.mul_one]

/-- **Clock and shift on a ring** (Weyl): the two orders differ by the factor ζⁿ, exactly, for every wave and every number of
points N with ζᴺ = 1. -/
theorem ring_rule {ζ : R} {N : Nat} (h : ζ ^ N = 1) (n : Nat) (f : Nat → R) (j : Nat) :
    shift N n (clock ζ f) j = ζ ^ n * clock ζ (shift N n f) j := by
  show ζ ^ ((j + n) % N) * f ((j + n) % N) = ζ ^ n * (ζ ^ j * f ((j + n) % N))
  rw [pow_round h, OrderedFieldFacts.pow_add]
  generalize ζ ^ j = u; generalize ζ ^ n = v; generalize f ((j + n) % N) = w
  constructive_ring

/-- With m ticks of the clock at once, ζ = ωᵐ, the factor is ω^(m·n). -/
theorem ring_rule_ticks {ω : R} {N : Nat} (h : ω ^ N = 1) (m n : Nat) (f : Nat → R) (j : Nat) :
    shift N n (clock (ω ^ m) f) j = ω ^ (m * n) * clock (ω ^ m) (shift N n f) j := by
  have root : (ω ^ m) ^ N = 1 := by rw [pow_pow, Nat.mul_comm, ← pow_pow, h, OrderedFieldFacts.one_pow]
  rw [ring_rule root, pow_pow]

end Ring

section Line
open ConstructiveReal
local notation "R" => ConstructiveReal

variable {V : Type} (scale : Cx R → V → V)

/-- A wave on the line with its value at x turned by s·x. The values are anything amplitudes can scale: one amplitude, a spinor. -/
def turned (s : R) (f : R → V) : R → V := fun x => scale (turn (s * x)) (f x)

/-- A wave on the line moved by t. -/
def moved (t : R) (f : R → V) : R → V := fun x => f (x + t)

/-- **Turning and moving on the line**: the two orders differ by the factor e^(ist), at every place, for every wave whose values
amplitudes can scale, one after the other like their product. This is the rule xp − px = iħ (with ħ = 1) said with whole moves in
place of slopes. One amplitude at each place is `scale := (· * ·)`. -/
theorem line_rule (twice : ∀ a b v, scale a (scale b v) = scale (a * b) v) (s t : R) (f : R → V) (x : R) :
    moved t (turned scale s f) x = scale (turn (s * t)) (turned scale s (moved t f) x) := by
  show scale (turn (s * (x + t))) (f (x + t)) = scale (turn (s * t)) (scale (turn (s * x)) (f (x + t)))
  rw [twice, ← turn_add, show s * (x + t) = s * t + s * x by constructive_ring]

end Line

end RealityCheck.GridWaves
