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
- **It needs that L** (`one_point_no_spread`): a wave sitting on one point has no spread in place at all, so the bound with ‖ψ‖² in
  place of L fails on every grid.
- **No finite table keeps the rule xp − px = c** (`no_finite_rule`). On finitely many points every product x·p on the diagonal is
  a trade between two points, and trades add up to nothing (`Exchange.pairwise_total`).
- **What a ring keeps instead** (`ring_rule`): multiply the value at point j by ζʲ, where ζᴺ = 1, and move every value n points
  round the ring; the two orders differ by the factor ζⁿ, exactly. On the line it is the same with e^(ist) (`line_rule`). Both are
  for waves with one amplitude at each place, and ζ is handed in, not built.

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

theorem sumTo_im_zero (n : Nat) (g : Nat → Cx α) (h : ∀ k, (g k).im = 0) : (sumTo n g).im = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show (sumTo n g).im + (g n).im = 0; rw [ih, h n]; constructive_ring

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

/-- Momentum on the points 0 to n: −i·c times the value one step on less the value one step back. With c = 1/(2a), a the
spacing, it is −i times the slope between the two neighbours. -/
def momentum (n : Nat) (c : α) (ψ : Nat → V) : Nat → V := fun k =>
  K.smul (-(Cx.I * Cx.ofScalar c)) (K.add (up K n ψ k) (K.smul (-1) (dn K ψ k)))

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

/-- Momentum's inner products are sums over the links between neighbours, met once going up and once going down. -/
theorem inner_momentum (n : Nat) (c : α) (φ ψ : Nat → V) :
    (onGrid K (n + 1)).inner φ (momentum K n c ψ) = -(Cx.I * Cx.ofScalar c) *
      ((sumTo n fun k => K.inner (φ k) (ψ (k + 1))) - sumTo n fun k => K.inner (φ (k + 1)) (ψ k)) := by
  have h : momentum K n c ψ = (onGrid K (n + 1)).smul (-(Cx.I * Cx.ofScalar c))
      ((onGrid K (n + 1)).add (up K n ψ) ((onGrid K (n + 1)).smul (-1) (dn K ψ))) := rfl
  rw [h, (onGrid K (n + 1)).inner_smul, (onGrid K (n + 1)).inner_add, (onGrid K (n + 1)).inner_smul, inner_up, inner_dn]
  constructive_ring

/-- The links of a wave with itself, met going down, are the mirror of the links met going up. -/
theorem links_back (n : Nat) (ψ : Nat → V) :
    (sumTo n fun k => K.inner (ψ (k + 1)) (ψ k)) = Cx.conj (sumTo n fun k => K.inner (ψ k) (ψ (k + 1))) :=
  (sumTo_congr n fun k _ => K.inner_conj (ψ k) (ψ (k + 1))).trans (sumTo_conj n _)

/-- Position's mean is a plain number. -/
theorem place_mean (n : Nat) (x : Nat → α) (ψ : Nat → V) : ((onGrid K n).inner ψ (place K x ψ)).im = 0 := by
  refine sumTo_im_zero n _ fun k => ?_
  show (K.inner (ψ k) (K.smul (Cx.ofScalar (x k)) (ψ k))).im = 0
  rw [K.inner_smul]
  show x k * (K.inner (ψ k) (ψ k)).im + 0 * (K.inner (ψ k) (ψ k)).re = 0
  rw [K.self_im]; constructive_ring

/-- Momentum's mean is a plain number. -/
theorem momentum_mean (n : Nat) (c : α) (ψ : Nat → V) : ((onGrid K (n + 1)).inner ψ (momentum K n c ψ)).im = 0 := by
  rw [inner_momentum, links_back]
  generalize (sumTo n fun k => K.inner (ψ k) (ψ (k + 1))) = L
  show -(0 * c - 1 * 0) * (L.im - -L.im) + -(0 * 0 + 1 * c) * (L.re - L.re) = 0
  constructive_ring

/-- **The two orders on a grid**: with even spacing a and c = 1/(2a), ⟨xψ | Pψ⟩ − ⟨Pψ | xψ⟩ is i times the real part of
⟨ψ | ψ moved by one step⟩. Every place cancels; each link leaves one spacing. -/
theorem grid_gap (n : Nat) {x : Nat → α} {a c : α} (even : ∀ k, x (k + 1) = x k + a) (hc : 2 * (a * c) = 1) (ψ : Nat → V) :
    (onGrid K (n + 1)).inner (place K x ψ) (momentum K n c ψ) - (onGrid K (n + 1)).inner (momentum K n c ψ) (place K x ψ)
      = Cx.I * Cx.ofScalar ((onGrid K (n + 1)).inner ψ (up K n ψ)).re := by
  rw [(onGrid K (n + 1)).inner_conj (place K x ψ) (momentum K n c ψ), inner_momentum, inner_up]
  have going : (sumTo n fun k => K.inner (place K x ψ k) (ψ (k + 1)))
      = sumTo n fun k => Cx.ofScalar (x k) * K.inner (ψ k) (ψ (k + 1)) := sumTo_congr n fun k _ => by
    show K.inner (K.smul (Cx.ofScalar (x k)) (ψ k)) (ψ (k + 1)) = _
    rw [K.smul_inner, conj_ofScalar]
  have coming : (sumTo n fun k => K.inner (place K x ψ (k + 1)) (ψ k))
      = Cx.conj (sumTo n fun k => Cx.ofScalar (x k) * K.inner (ψ k) (ψ (k + 1)))
        + Cx.ofScalar a * Cx.conj (sumTo n fun k => K.inner (ψ k) (ψ (k + 1))) := by
    rw [← sumTo_conj, ← sumTo_conj, ← sumTo_scale, ← sumTo_add]
    refine sumTo_congr n fun k _ => ?_
    show K.inner (K.smul (Cx.ofScalar (x (k + 1))) (ψ (k + 1))) (ψ k)
      = Cx.conj (Cx.ofScalar (x k) * K.inner (ψ k) (ψ (k + 1))) + Cx.ofScalar a * Cx.conj (K.inner (ψ k) (ψ (k + 1)))
    rw [K.smul_inner, conj_ofScalar, even k, Cx.ofScalar_add, K.inner_conj (ψ k) (ψ (k + 1)), Cx.conj_mul, conj_ofScalar]
    constructive_ring
  rw [going, coming]
  generalize (sumTo n fun k => Cx.ofScalar (x k) * K.inner (ψ k) (ψ (k + 1))) = M
  generalize (sumTo n fun k => K.inner (ψ k) (ψ (k + 1))) = L
  have half : (-(Cx.I * Cx.ofScalar c) * (M - (Cx.conj M + Cx.ofScalar a * Cx.conj L))).im = a * c * L.re := by
    show -(0 * c - 1 * 0) * (M.im - (-M.im + (a * -L.im + 0 * L.re)))
      + -(0 * 0 + 1 * c) * (M.re - (M.re + (a * L.re - 0 * -L.im))) = a * c * L.re
    constructive_ring
  generalize -(Cx.I * Cx.ofScalar c) * (M - (Cx.conj M + Cx.ofScalar a * Cx.conj L)) = w at half ⊢
  refine Cx.ext' ?_ ?_
  · show w.re - w.re = 0 * L.re - 1 * 0; constructive_ring
  · show w.im - -w.im = 0 * 0 + 1 * L.re
    rw [half]
    calc a * c * L.re - -(a * c * L.re) = 2 * (a * c) * L.re := by constructive_ring
      _ = 0 * 0 + 1 * L.re := by rw [hc]; constructive_ring

/-- **The uncertainty bound on every grid.** In plain words: on any even row of points, the spread in place times the spread in
momentum, about any two centres, is at least half of how much the wave looks like itself moved by one step. Formally, in squares,
with L = Re⟨ψ | ψ moved by one step⟩, spacing a, c = 1/(2a) and any p and q: L² ≤ 4·‖(x − p)ψ‖²·‖(P − q)ψ‖². -/
theorem grid_uncertainty (n : Nat) {x : Nat → α} {a c : α} (even : ∀ k, x (k + 1) = x k + a) (hc : 2 * (a * c) = 1)
    (ψ : Nat → V) (p q : α) :
    ((onGrid K (n + 1)).inner ψ (up K n ψ)).re * ((onGrid K (n + 1)).inner ψ (up K n ψ)).re ≤
      4 * (((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about p (place K x ψ) ψ) ((onGrid K (n + 1)).about p (place K x ψ) ψ)).re *
        ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about q (momentum K n c ψ) ψ)
          ((onGrid K (n + 1)).about q (momentum K n c ψ) ψ)).re) := by
  have h := (onGrid K (n + 1)).about_bound ψ (place K x ψ) (momentum K n c ψ) p q (place_mean K _ x ψ) (momentum_mean K n c ψ)
  rw [grid_gap K n even hc ψ, Cx.normSq_mul, Cx.normSq_I, Cx.normSq_ofScalar] at h
  generalize ((onGrid K (n + 1)).inner ψ (up K n ψ)).re = L at *
  rwa [show 1 * (L * L) = L * L by constructive_ring] at h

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

/-! ## The rule xp − px = c has no finite table -/

omit [LE α] [LT α] [ConstructiveOrderedField α] in
theorem add_up_same (n : Nat) (c : Cx α) : sumTo n (fun _ => c) = Cx.ofScalar (sumTo n fun _ => (1 : α)) * c := by
  induction n with
  | zero => show (0 : Cx α) = Cx.ofScalar 0 * c; rw [show Cx.ofScalar (0 : α) = 0 from rfl]; constructive_ring
  | succ n ih =>
    show sumTo n (fun _ => c) + c = Cx.ofScalar (sumTo n (fun _ => (1 : α)) + 1) * c
    rw [ih, Cx.ofScalar_add, show Cx.ofScalar (1 : α) = 1 from rfl]; constructive_ring

theorem ones_pos (n : Nat) : 0 < sumTo (n + 1) fun _ => (1 : α) := by
  induction n with
  | zero => show (0 : α) < 0 + 1; rw [show (0 : α) + 1 = 1 by constructive_ring]; exact zero_lt_one
  | succ n ih => exact add_pos ih zero_lt_one

/-- **No finite table keeps the rule xp − px = c**, unless c is 0. The picture: read down the diagonal, each product x(i, j)·p(j, i)
is met once with a plus and once with a minus, a trade between i and j; trades add to nothing, while the rule's right side adds to
c as many times as there are points. -/
theorem no_finite_rule (n : Nat) (x p : Nat → Nat → Cx α) (c : Cx α)
    (rule : ∀ i, i < n + 1 → sumTo (n + 1) (fun j => x i j * p j i - p i j * x j i) = c) : c = 0 := by
  have none : sumTo (n + 1) (fun i => sumTo (n + 1) fun j => x i j * p j i - p i j * x j i) = 0 :=
    pairwise_total (fun i j => x i j * p j i - p i j * x j i)
      (fun i j => show x i j * p j i - p i j * x j i + (x j i * p i j - p j i * x i j) = 0 by constructive_ring)
      (fun i => show x i i * p i i - p i i * x i i = 0 by constructive_ring) (n + 1)
  rw [sumTo_congr (n + 1) (h := fun _ => c) rule, add_up_same] at none
  have many := ones_pos (α := α) n
  generalize (sumTo (n + 1) fun _ => (1 : α)) = N at none many
  have re : N * c.re - 0 * c.im = 0 := congrArg Cx.re none
  have im : N * c.im + 0 * c.re = 0 := congrArg Cx.im none
  rw [show N * c.re - 0 * c.im = N * c.re by constructive_ring] at re
  rw [show N * c.im + 0 * c.re = N * c.im by constructive_ring] at im
  exact Cx.ext' (Slope.eq_zero_of_mul (.inr many) re) (Slope.eq_zero_of_mul (.inr many) im)

end Waves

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

/-- A wave on the line with its value at x turned by s·x. -/
def turned (s : R) (f : R → Cx R) : R → Cx R := fun x => turn (s * x) * f x

/-- A wave on the line moved by t. -/
def moved (t : R) (f : R → Cx R) : R → Cx R := fun x => f (x + t)

/-- **Turning and moving on the line**: the two orders differ by the factor e^(ist), at every place, for every wave. This is
the rule xp − px = iħ (with ħ = 1) said with whole moves in place of slopes. -/
theorem line_rule (s t : R) (f : R → Cx R) (x : R) :
    moved t (turned s f) x = turn (s * t) * turned s (moved t f) x := by
  show turn (s * (x + t)) * f (x + t) = turn (s * t) * (turn (s * x) * f (x + t))
  rw [show s * (x + t) = s * t + s * x by constructive_ring, turn_add]
  constructive_ring

end Line

end RealityCheck.GridWaves
