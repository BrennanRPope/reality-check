import RealityCheck.SeriesProduct
import RealityCheck.Complex

/-!
# Turning: cosine and sine, without choice

A hand of length 1 that turns at a steady rate points, after a time a, to the place cos a + i·sin a. Turn for a time a and then
for a time b, and the two places multiply (`turn_add`). It is the exponential's rule, run along i: growing by i times yourself
moves you sideways, so you go round instead of out.

- **The series.** cos a + i·sin a is 1 + ia + (ia)²/2 + …, so cosine and sine are the exponential's terms weighted by the real
  and imaginary parts of 1, i, −1, −i, 1, … (`iPow`), and `ConstructiveReal.ofSeries` makes them functions.
- **Turning twice.** The terms (ia)ᵏ/k! grow at the rate ia, so the diagonals of the square on two such series are the terms of
  the sum's (`SeriesProduct.diagonal_of_growing`, which holds in any commutative ring), and the corner is no more than the
  exponential's leaves (`corner_small`).
- **Turning back.** The hand after −a is the mirror image of the hand after a (`conj_turn`), so its length stays 1
  (`normSq_turn`).
- **A short turn** moves the hand from 1 to 1 + ia, to within a² each way (`turn_tick`): the hand turns at the rate 1.
- cos 2 is below 0 (`cos_two_neg`): by then the hand has passed the quarter turn. Nothing here needs π.

Known mathematics (Euler's formula; the addition formulas). Root Composition's library has the same facts on its own numbers
(github.com/BrennanRPope/root-composition, Apache 2.0, `Lean_9_2_5_4_10__CosOfNumber.lean`, `Lean_9_2_5_4_13__EulerIdentity.lean`);
here they come from this project's one proof for both the exponential and the turn. Core Lean only, no choice.
-/

namespace RealityCheck.TurnSeries

open Lean.Grind Constructive OrderedFieldFacts WholeRoot ExpSeries SeriesProduct Exchange

/-- The powers of i: 1, i, −1, −i, 1, …. Each is the one before, turned a quarter. -/
def iPow : Nat → Cx Fraction
  | 0 => ⟨1, 0⟩
  | k + 1 => ⟨-(iPow k).im, (iPow k).re⟩

/-- Both parts are at most `r` in size. -/
def Small (z : Cx Fraction) (r : Fraction) : Prop := (z.re ≤ r ∧ -r ≤ z.re) ∧ (z.im ≤ r ∧ -r ≤ z.im)

theorem iPow_small : ∀ k, Small (iPow k) 1
  | 0 => by
    show ((1 : Fraction) ≤ 1 ∧ -(1 : Fraction) ≤ 1) ∧ ((0 : Fraction) ≤ 1 ∧ -(1 : Fraction) ≤ 0)
    decide +kernel
  | k + 1 => by
    obtain ⟨re, im1, im2⟩ := iPow_small k
    refine ⟨⟨?_, ?_⟩, re⟩
    · show -(iPow k).im ≤ 1; constructive_linarith
    · show -1 ≤ -(iPow k).im; constructive_linarith

/-- The weights of cosine, 1, 0, −1, 0, …, and of sine, 0, 1, 0, −1, …. -/
def cosWeight (k : Nat) : Fraction := (iPow k).re
def sinWeight (k : Nat) : Fraction := (iPow k).im

theorem cosWeight_within : WithinOne cosWeight := fun k => (iPow_small k).1
theorem sinWeight_within : WithinOne sinWeight := fun k => (iPow_small k).2

/-- The k-th term of the turn, (iq)ᵏ/k!. -/
def turnTerm (q : Fraction) (k : Nat) : Cx Fraction := ⟨cosWeight k * term q k, sinWeight k * term q k⟩

theorem turnTerm_small {q B : Fraction} (h : q ≤ B ∧ -B ≤ q) (k : Nat) : Small (turnTerm q k) (term B k) :=
  ⟨weighted_term_le cosWeight_within h k, weighted_term_le sinWeight_within h k⟩

/-- The terms (iq)ᵏ/k! grow at the rate iq. -/
theorem turnTerm_grows (q : Fraction) (k : Nat) :
    Cx.ofScalar ((k + 1 : Nat) : Fraction) * turnTerm q (k + 1) = (⟨0, q⟩ : Cx Fraction) * turnTerm q k := by
  have g := term_grows q k
  refine Cx.ext' ?_ ?_
  · show ((k + 1 : Nat) : Fraction) * (-(iPow k).im * term q (k + 1)) - 0 * ((iPow k).re * term q (k + 1))
      = 0 * ((iPow k).re * term q k) - q * ((iPow k).im * term q k)
    calc _ = -(iPow k).im * (((k + 1 : Nat) : Fraction) * term q (k + 1)) := by constructive_ring
      _ = -(iPow k).im * (q * term q k) := by rw [g]
      _ = _ := by constructive_ring
  · show ((k + 1 : Nat) : Fraction) * ((iPow k).re * term q (k + 1)) + 0 * (-(iPow k).im * term q (k + 1))
      = 0 * ((iPow k).im * term q k) + q * ((iPow k).re * term q k)
    calc _ = (iPow k).re * (((k + 1 : Nat) : Fraction) * term q (k + 1)) := by constructive_ring
      _ = (iPow k).re * (q * term q k) := by rw [g]
      _ = _ := by constructive_ring

theorem turnTerm_zero (q : Fraction) : turnTerm q 0 = 1 :=
  Cx.ext' (show (1 : Fraction) * 1 = 1 by decide +kernel) (show (0 : Fraction) * 1 = 0 by decide +kernel)

/-- Two rates of turning add. -/
theorem add_rates (p q : Fraction) : (⟨0, p + q⟩ : Cx Fraction) = ⟨0, p⟩ + ⟨0, q⟩ :=
  Cx.ext' (show (0 : Fraction) = 0 + 0 by decide +kernel) rfl

/-- **The diagonals of two turns are the terms of the turn by the sum.** -/
theorem diagonal_turnTerm (p q : Fraction) (k : Nat) : diagonal (turnTerm p) (turnTerm q) k = turnTerm (p + q) k := by
  refine diagonal_of_growing (R := Cx Fraction) (w := fun k => Cx.ofScalar ((k : Nat) : Fraction)) (p := ⟨0, p⟩) (q := ⟨0, q⟩)
    ?_ (fun k => ?_) (fun k => ?_) (turnTerm_zero p) (turnTerm_zero q) (turnTerm_zero (p + q)) (turnTerm_grows p)
    (turnTerm_grows q) (fun k => ?_) k
  · exact Cx.ext' (show ((0 : Nat) : Fraction) = 0 by decide +kernel) rfl
  · exact Cx.ext' (cast_succ k) (show (0 : Fraction) = 0 + 0 by decide +kernel)
  · refine ⟨Cx.ofScalar (((k + 1 : Nat) : Fraction)⁻¹), Cx.ext' ?_ ?_⟩
    · show ((k + 1 : Nat) : Fraction)⁻¹ * ((k + 1 : Nat) : Fraction) - 0 * 0 = 1
      rw [show ((k + 1 : Nat) : Fraction)⁻¹ * ((k + 1 : Nat) : Fraction) = 1 from
        (OrderedFieldFacts.mul_comm _ _).trans (part_inv k)]
      decide +kernel
    · show ((k + 1 : Nat) : Fraction)⁻¹ * 0 + 0 * ((k + 1 : Nat) : Fraction) = 0
      constructive_ring
  · exact (turnTerm_grows (p + q) k).trans (congrArg (fun x : Cx Fraction => x * turnTerm (p + q) k) (add_rates p q))

/-- The first n terms of the turn: the first n of cosine and of sine. -/
theorem sumTo_turnTerm (q : Fraction) : ∀ n, sumTo n (turnTerm q) = ⟨weighted cosWeight q n, weighted sinWeight q n⟩
  | 0 => rfl
  | n + 1 => by
    show sumTo n (turnTerm q) + turnTerm q n = _
    rw [sumTo_turnTerm q n]; rfl

theorem sumTo_small {u : Nat → Cx Fraction} {U : Nat → Fraction} (h : ∀ i, Small (u i) (U i)) : ∀ n,
    Small (sumTo n u) (sumTo n U)
  | 0 => by
    show ((0 : Fraction) ≤ 0 ∧ -(0 : Fraction) ≤ 0) ∧ ((0 : Fraction) ≤ 0 ∧ -(0 : Fraction) ≤ 0)
    decide +kernel
  | n + 1 => by
    obtain ⟨⟨a, b⟩, c, d⟩ := sumTo_small h n
    obtain ⟨⟨e, f⟩, g, l⟩ := h n
    show ((sumTo n u).re + (u n).re ≤ sumTo n U + U n ∧ -(sumTo n U + U n) ≤ (sumTo n u).re + (u n).re) ∧
      ((sumTo n u).im + (u n).im ≤ sumTo n U + U n ∧ -(sumTo n U + U n) ≤ (sumTo n u).im + (u n).im)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> constructive_linarith

/-- A corner of complex entries is no larger, each way, than twice the corner of their sizes. -/
theorem corner_small {v : Nat → Cx Fraction} {V : Nat → Fraction} (hv : ∀ i, Small (v i) (V i)) : ∀ n {u : Nat → Cx Fraction}
    {U : Nat → Fraction}, (∀ i, Small (u i) (U i)) → Small (corner u v n) (2 * corner U V n)
  | 0, _, _, _ => by
    show ((0 : Fraction) ≤ 2 * 0 ∧ -(2 * 0 : Fraction) ≤ 0) ∧ ((0 : Fraction) ≤ 2 * 0 ∧ -(2 * 0 : Fraction) ≤ 0)
    decide +kernel
  | n + 1, u, U, hu => by
    have hr : ∀ i, Small (rest u i) (rest U i) := fun i => hu (i + 1)
    obtain ⟨⟨a, b⟩, c, d⟩ := corner_small hv n hr
    obtain ⟨sr, si⟩ := sumTo_small hr n
    obtain ⟨vr, vi⟩ := hv n
    obtain ⟨p1, p2⟩ := abs_mul_le sr vr; obtain ⟨q1, q2⟩ := abs_mul_le si vi
    obtain ⟨r1, r2⟩ := abs_mul_le sr vi; obtain ⟨s1, s2⟩ := abs_mul_le si vr
    show ((corner (rest u) v n).re + ((sumTo n (rest u)).re * (v n).re - (sumTo n (rest u)).im * (v n).im)
          ≤ 2 * (corner (rest U) V n + sumTo n (rest U) * V n) ∧
        -(2 * (corner (rest U) V n + sumTo n (rest U) * V n))
          ≤ (corner (rest u) v n).re + ((sumTo n (rest u)).re * (v n).re - (sumTo n (rest u)).im * (v n).im)) ∧
      ((corner (rest u) v n).im + ((sumTo n (rest u)).re * (v n).im + (sumTo n (rest u)).im * (v n).re)
          ≤ 2 * (corner (rest U) V n + sumTo n (rest U) * V n) ∧
        -(2 * (corner (rest U) V n + sumTo n (rest U) * V n))
          ≤ (corner (rest u) v n).im + ((sumTo n (rest u)).re * (v n).im + (sumTo n (rest u)).im * (v n).re))
    generalize (sumTo n (rest u)).re * (v n).re = x1 at *; generalize (sumTo n (rest u)).im * (v n).im = x2 at *
    generalize (sumTo n (rest u)).re * (v n).im = x3 at *; generalize (sumTo n (rest u)).im * (v n).re = x4 at *
    generalize sumTo n (rest U) * V n = X at *
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> constructive_linarith

/-- For p and q between −B and B, the product of two turns of n terms misses the turn by the sum by at most four times the n-th
term for 2B, each way. -/
theorem turn_gap {p q B : Fraction} (hB : 0 ≤ B) (hp : p ≤ B ∧ -B ≤ p) (hq : q ≤ B ∧ -B ≤ q) {n : Nat}
    (hn : 2 * (B + B) ≤ ((n + 1 : Nat) : Fraction)) :
    (weighted cosWeight p n * weighted cosWeight q n - weighted sinWeight p n * weighted sinWeight q n
          ≤ weighted cosWeight (p + q) n + 4 * term (B + B) n ∧
        weighted cosWeight (p + q) n
          ≤ weighted cosWeight p n * weighted cosWeight q n - weighted sinWeight p n * weighted sinWeight q n + 4 * term (B + B) n) ∧
      (weighted cosWeight p n * weighted sinWeight q n + weighted sinWeight p n * weighted cosWeight q n
          ≤ weighted sinWeight (p + q) n + 4 * term (B + B) n ∧
        weighted sinWeight (p + q) n
          ≤ weighted cosWeight p n * weighted sinWeight q n + weighted sinWeight p n * weighted cosWeight q n
            + 4 * term (B + B) n) := by
  have s := square (turnTerm q) n (turnTerm p)
  rw [show diagonal (turnTerm p) (turnTerm q) = turnTerm (p + q) from funext (diagonal_turnTerm p q), sumTo_turnTerm,
    sumTo_turnTerm, sumTo_turnTerm] at s
  have sr : weighted cosWeight p n * weighted cosWeight q n - weighted sinWeight p n * weighted sinWeight q n
      = weighted cosWeight (p + q) n + (corner (turnTerm p) (turnTerm q) n).re := congrArg Cx.re s
  have si : weighted cosWeight p n * weighted sinWeight q n + weighted sinWeight p n * weighted cosWeight q n
      = weighted sinWeight (p + q) n + (corner (turnTerm p) (turnTerm q) n).im := congrArg Cx.im s
  obtain ⟨⟨a, b⟩, c, d⟩ := corner_small (turnTerm_small hq) n (turnTerm_small hp)
  have shrinks := corner_shrinks hB hn
  rw [sr, si]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> constructive_linarith

/-- Turning the other way mirrors each term: the even ones stay, the odd ones change sign. -/
theorem term_mirror (q : Fraction) : ∀ k, (iPow k).re * term (-q) k = (iPow k).re * term q k ∧
    (iPow k).im * term (-q) k = -((iPow k).im * term q k)
  | 0 => by show (1 : Fraction) * 1 = 1 * 1 ∧ (0 : Fraction) * 1 = -(0 * 1); decide +kernel
  | k + 1 => by
    obtain ⟨c, s⟩ := term_mirror q k
    show -(iPow k).im * (term (-q) k * -q * ((k + 1 : Nat) : Fraction)⁻¹) = -(iPow k).im * (term q k * q * ((k + 1 : Nat) : Fraction)⁻¹) ∧
      (iPow k).re * (term (-q) k * -q * ((k + 1 : Nat) : Fraction)⁻¹) = -((iPow k).re * (term q k * q * ((k + 1 : Nat) : Fraction)⁻¹))
    generalize ((k + 1 : Nat) : Fraction)⁻¹ = r
    constructor
    · calc _ = (iPow k).im * term (-q) k * (q * r) := by constructive_ring
        _ = -((iPow k).im * term q k) * (q * r) := by rw [s]
        _ = _ := by constructive_ring
    · calc _ = -((iPow k).re * term (-q) k * (q * r)) := by constructive_ring
        _ = -((iPow k).re * term q k * (q * r)) := by rw [c]
        _ = _ := by constructive_ring

theorem cos_mirror (q : Fraction) : ∀ n, weighted cosWeight (-q) n = weighted cosWeight q n
  | 0 => rfl
  | n + 1 => by
    show weighted cosWeight (-q) n + (iPow n).re * term (-q) n = weighted cosWeight q n + (iPow n).re * term q n
    rw [cos_mirror q n, (term_mirror q n).1]

theorem sin_mirror (q : Fraction) : ∀ n, weighted sinWeight (-q) n = -weighted sinWeight q n
  | 0 => by show (0 : Fraction) = -0; decide +kernel
  | n + 1 => by
    show weighted sinWeight (-q) n + (iPow n).im * term (-q) n = -(weighted sinWeight q n + (iPow n).im * term q n)
    rw [sin_mirror q n, (term_mirror q n).2]; constructive_ring

end RealityCheck.TurnSeries

/-! ## Cosine, sine and the turn on the constructive reals -/

namespace RealityCheck.ConstructiveReal

open Lean.Grind Constructive SettlingRun ConstructiveOrderedField ExpSeries TurnSeries

/-- **Cosine** and **sine**: 1 − a²/2 + a⁴/24 − … and a − a³/6 + a⁵/120 − …. -/
def cos : ConstructiveReal → ConstructiveReal := ofSeries cosWeight_within
def sin : ConstructiveReal → ConstructiveReal := ofSeries sinWeight_within

theorem cos_zero : cos 0 = 1 := ofSeries_zero cosWeight_within
theorem sin_zero : sin 0 = 0 := ofSeries_zero sinWeight_within

theorem cos_neg (a : ConstructiveReal) : cos (-a) = cos a := by
  induction a using ind with | h x =>
  exact eq_of (x := runOf _ (evenly_weighted cosWeight_within) (neg x)) (y := runOf _ (evenly_weighted cosWeight_within) x)
    fun n => cos_mirror (x.at_ n) n

theorem sin_neg (a : ConstructiveReal) : sin (-a) = -sin a := by
  induction a using ind with | h x =>
  exact eq_of (x := runOf _ (evenly_weighted sinWeight_within) (neg x)) (y := neg (runOf _ (evenly_weighted sinWeight_within) x))
    fun n => sin_mirror (x.at_ n) n

/-- Along two runs, the product of the turns settles on the turn by the sum. -/
theorem turn_runs (x y : SettlingRun) {ε : Fraction} (hε : 0 < ε) : ∃ N, ∀ n, N ≤ n →
    (weighted cosWeight (x.at_ n) n * weighted cosWeight (y.at_ n) n - weighted sinWeight (x.at_ n) n * weighted sinWeight (y.at_ n) n
          ≤ weighted cosWeight (x.at_ n + y.at_ n) n + ε ∧
        weighted cosWeight (x.at_ n + y.at_ n) n ≤ weighted cosWeight (x.at_ n) n * weighted cosWeight (y.at_ n) n
          - weighted sinWeight (x.at_ n) n * weighted sinWeight (y.at_ n) n + ε) ∧
      (weighted cosWeight (x.at_ n) n * weighted sinWeight (y.at_ n) n + weighted sinWeight (x.at_ n) n * weighted cosWeight (y.at_ n) n
          ≤ weighted sinWeight (x.at_ n + y.at_ n) n + ε ∧
        weighted sinWeight (x.at_ n + y.at_ n) n ≤ weighted cosWeight (x.at_ n) n * weighted sinWeight (y.at_ n) n
          + weighted sinWeight (x.at_ n) n * weighted cosWeight (y.at_ n) n + ε) := by
  obtain ⟨B, hB, bx, bY⟩ := bounded_two x y
  have hB' := OrderedFieldFacts.le_of_lt hB
  have hBB := OrderedFieldFacts.add_nonneg hB' hB'
  obtain ⟨M, hM, small⟩ := term_small hBB (half_pos (half_pos hε))
  refine ⟨M, fun n hn => ?_⟩
  have start : 2 * (B + B) ≤ ((n + 1 : Nat) : Fraction) :=
    OrderedFieldFacts.le_trans hM (OrderedFieldFacts.natCast_le_natCast_of_le (Nat.succ_le_succ hn))
  have less : term (B + B) n ≤ term (B + B) M := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact SeriesProduct.term_le_term hBB hM j
  have e := half_add ε; have e' := half_add (ε * (1 / 2))
  have looser : ∀ {a b : Fraction}, a ≤ b + 4 * term (B + B) n → a ≤ b + ε := fun h => by
    generalize ε * (1 / 2) * (1 / 2) = w at *; generalize ε * (1 / 2) = u at *; constructive_linarith
  obtain ⟨⟨a, b⟩, c, d⟩ := turn_gap hB' (bx n) (bY n) start
  exact ⟨⟨looser a, looser b⟩, looser c, looser d⟩

theorem cos_add (a b : ConstructiveReal) : cos (a + b) = cos a * cos b - sin a * sin b := by
  induction a using ind with | h x =>
  induction b using ind with | h y =>
  refine sound (x := runOf _ (evenly_weighted cosWeight_within) (add x y))
    (y := add (mul (runOf _ (evenly_weighted cosWeight_within) x) (runOf _ (evenly_weighted cosWeight_within) y))
      (neg (mul (runOf _ (evenly_weighted sinWeight_within) x) (runOf _ (evenly_weighted sinWeight_within) y)))) fun ε hε => ?_
  obtain ⟨N, h⟩ := turn_runs x y hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨a, b⟩, _⟩ := h n hn
  show weighted cosWeight (x.at_ n + y.at_ n) n - (weighted cosWeight (x.at_ n) n * weighted cosWeight (y.at_ n) n
      + -(weighted sinWeight (x.at_ n) n * weighted sinWeight (y.at_ n) n)) ≤ ε ∧
    weighted cosWeight (x.at_ n) n * weighted cosWeight (y.at_ n) n
      + -(weighted sinWeight (x.at_ n) n * weighted sinWeight (y.at_ n) n) - weighted cosWeight (x.at_ n + y.at_ n) n ≤ ε
  generalize weighted cosWeight (x.at_ n) n * weighted cosWeight (y.at_ n) n = P at *
  generalize weighted sinWeight (x.at_ n) n * weighted sinWeight (y.at_ n) n = Q at *
  constructor <;> constructive_linarith

theorem sin_add (a b : ConstructiveReal) : sin (a + b) = cos a * sin b + sin a * cos b := by
  induction a using ind with | h x =>
  induction b using ind with | h y =>
  refine sound (x := runOf _ (evenly_weighted sinWeight_within) (add x y))
    (y := add (mul (runOf _ (evenly_weighted cosWeight_within) x) (runOf _ (evenly_weighted sinWeight_within) y))
      (mul (runOf _ (evenly_weighted sinWeight_within) x) (runOf _ (evenly_weighted cosWeight_within) y))) fun ε hε => ?_
  obtain ⟨N, h⟩ := turn_runs x y hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨_, a, b⟩ := h n hn
  show weighted sinWeight (x.at_ n + y.at_ n) n - (weighted cosWeight (x.at_ n) n * weighted sinWeight (y.at_ n) n
      + weighted sinWeight (x.at_ n) n * weighted cosWeight (y.at_ n) n) ≤ ε ∧
    weighted cosWeight (x.at_ n) n * weighted sinWeight (y.at_ n) n
      + weighted sinWeight (x.at_ n) n * weighted cosWeight (y.at_ n) n - weighted sinWeight (x.at_ n + y.at_ n) n ≤ ε
  generalize weighted cosWeight (x.at_ n) n * weighted sinWeight (y.at_ n) n = P at *
  generalize weighted sinWeight (x.at_ n) n * weighted cosWeight (y.at_ n) n = Q at *
  constructor <;> constructive_linarith

/-- **The turn**: where a hand of length 1 points after turning for a time a, cos a + i·sin a. Familiar name: e^(ia). -/
def turn (a : ConstructiveReal) : Cx ConstructiveReal := ⟨cos a, sin a⟩

theorem turn_zero : turn 0 = 1 := Cx.ext' cos_zero sin_zero

/-- **Turning twice multiplies.** In plain words: turn for a time a, then for a time b, and the two places multiply. Formally,
turn (a + b) = turn a · turn b for every two constructive reals; its two parts are the addition formulas. -/
theorem turn_add (a b : ConstructiveReal) : turn (a + b) = turn a * turn b := Cx.ext' (cos_add a b) (sin_add a b)

/-- Turning back is the mirror image. -/
theorem conj_turn (a : ConstructiveReal) : Cx.conj (turn a) = turn (-a) := Cx.ext' (cos_neg a).symm (sin_neg a).symm

/-- **The hand keeps its length**: cos² a + sin² a = 1. -/
theorem normSq_turn (a : ConstructiveReal) : Cx.normSq (turn a) = 1 := by
  show cos a * cos a + sin a * sin a = 1
  calc cos a * cos a + sin a * sin a = cos a * cos (-a) - sin a * sin (-a) := by rw [cos_neg, sin_neg]; constructive_ring
    _ = cos (a + -a) := (cos_add a (-a)).symm
    _ = 1 := by rw [show a + -a = 0 by constructive_ring, cos_zero]

/-- **A short turn**: over a tick t from 0 to 1 the hand moves from 1 to 1 + it, to within t² each way. -/
theorem turn_tick {t : ConstructiveReal} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (cos t ≤ 1 + t * t ∧ 1 + -(t * t) ≤ cos t) ∧ (sin t ≤ t + t * t ∧ t + -(t * t) ≤ sin t) := by
  have down : -t ≤ t := Slope.le_of_eq_add (c := t + t) (by constructive_ring) (add_nonneg h0 h0)
  have c := ofSeries_near_zero cosWeight_within h0 h1 (le_refl t) down
  have s := ofSeries_near_zero sinWeight_within h0 h1 (le_refl t) down
  have flat : ofFraction (cosWeight 1) = 0 := eq_of (x := const (cosWeight 1)) (y := const 0) fun _ =>
    show cosWeight 1 = 0 by decide +kernel
  rw [flat] at c
  change cos t ≤ 1 + 0 * t + t * t ∧ 1 + 0 * t + -(t * t) ≤ cos t at c
  change sin t ≤ 0 + 1 * t + t * t ∧ 0 + 1 * t + -(t * t) ≤ sin t at s
  rw [show (1 : ConstructiveReal) + 0 * t = 1 by constructive_ring] at c
  rw [show (0 : ConstructiveReal) + 1 * t = t by constructive_ring] at s
  exact ⟨c, s⟩

/-- **Past the quarter turn**: cos 2 is below 0. -/
theorem cos_two_neg : cos 2 < 0 :=
  show Lt (runOf _ (evenly_weighted cosWeight_within) (const 2)) (const 0) from ⟨1 / 10, by decide +kernel, 6, fun n hn => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have a := (weighted_tail cosWeight_within (q := 2) (B := 2) (by decide +kernel) (by decide +kernel) (M := 6)
      (by decide +kernel) j).1
    have b : weighted cosWeight 2 6 + 2 * term 2 6 + 1 / 10 ≤ 0 := by decide +kernel
    show weighted cosWeight 2 (6 + j) + 1 / 10 ≤ 0
    constructive_linarith⟩

end RealityCheck.ConstructiveReal
