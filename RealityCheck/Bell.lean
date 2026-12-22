import RealityCheck.Provers

/-!
# Reality Check: a Bell kit for target Q5

Theory-neutral facts any theory can lean on when it answers Q5 ("Entangled pairs beat Bell's limit of 2, up to
2√2, and still send no signal"). They are known mathematics (Bell 1964; Clauser, Horne, Shimony and Holt 1969;
Tsirelson 1980), written in core Lean so a theory can cite them or copy the pattern for its own reading rule.
Using them does not meet Q5 by itself: a theory still has to derive, from its own starting points, that its pairs
have fixed answers (then it stops at 2) or correlations that are dot products of unit directions (then it can
reach 2√2 and no further).

1. `chsh_fixed`: answers fixed in advance (±1 at each of two settings per side) give a CHSH sum of exactly ±2,
   so any mix of them averages within 2. This is Bell's limit.
2. `chsh_sos`: for correlations that are dot products E(x, y) = x·y of directions in space, with
   S = a·b + a·d + c·b − c·d, the number 2(|a|²|b+d|² + |c|²|b−d|²) − S² is a sum of squares, in any commutative
   ring.
3. `tsirelson`: with unit directions, 8 − S² is that sum of squares, so S² ≤ 8 wherever squares are not negative
   (the reals): never past 2√2.
4. `tsirelson_reached`: a = (1,0,0), c = (0,1,0), b = (s,s,0), d = (s,−s,0) with 2s² = 1 (s = 1/√2) are unit
   directions with S = 4s, so S² = 8: 2√2 is reached.

5. `chsh_triangle`, `chsh_345`: settings from the 3-4-5 triangle are unit directions with rational parts and
   S = 2.8, so a theory whose numbers are the rationals can pass Bell's limit and meet Q5's "at least 2.8".
6. `chsh_mix`, `local_misses_q5`: any weighted mix of fixed-answer rows (any local model with finitely many hidden
   causes) has −2 ≤ S ≤ 2, so it can't meet Q5.
7. `lagrange`, `dot_within_one`, `tsirelson_le`: over the rationals the identities become the bounds Q5 states:
   every such correlation lies in [−1, 1] and S² ≤ 8.

Core Lean has no real numbers, so 2√2 appears through s with 2s² = 1 and the bound as a sum of squares.
-/

namespace RealityCheck.Bell

open Lean.Grind Constructive

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE OrderedFieldFacts.decLtOfDecLE

-- Any ordered field whose order can be decided, such as the fractions.
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]


/-- A fixed answer, ±1. -/
def pm (b : Bool) : Int := if b then 1 else -1

/-- The CHSH sum for answers fixed in advance: Alice's at settings a, c and Bob's at settings b, d. -/
def chshFixed (a c b d : Bool) : Int := pm a * pm b + pm a * pm d + pm c * pm b - pm c * pm d

/-- 1. Bell's limit: fixed answers give exactly ±2. -/
theorem chsh_fixed (a c b d : Bool) : chshFixed a c b d = 2 ∨ chshFixed a c b d = -2 := by
  cases a <;> cases c <;> cases b <;> cases d <;> decide

section Vectors
variable {R : Type} [CommRing R]

/-- Dot product of two directions in space. -/
def dot (x₁ x₂ x₃ y₁ y₂ y₃ : R) : R := x₁ * y₁ + x₂ * y₂ + x₃ * y₃

/-- Squared length of the cross product of two directions in space. -/
def crossSq (x₁ x₂ x₃ y₁ y₂ y₃ : R) : R :=
  (x₂ * y₃ - x₃ * y₂) * (x₂ * y₃ - x₃ * y₂) + (x₃ * y₁ - x₁ * y₃) * (x₃ * y₁ - x₁ * y₃)
    + (x₁ * y₂ - x₂ * y₁) * (x₁ * y₂ - x₂ * y₁)

/-- The CHSH sum of dot-product correlations: S = a·(b + d) + c·(b − d). -/
def chshDot (a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃ : R) : R :=
  dot a₁ a₂ a₃ (b₁ + d₁) (b₂ + d₂) (b₃ + d₃) + dot c₁ c₂ c₃ (b₁ - d₁) (b₂ - d₂) (b₃ - d₃)

/-- 2. The sum-of-squares certificate behind Tsirelson's bound, in any commutative ring. -/
theorem chsh_sos (a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃ : R) :
    2 * (dot a₁ a₂ a₃ a₁ a₂ a₃ * dot (b₁+d₁) (b₂+d₂) (b₃+d₃) (b₁+d₁) (b₂+d₂) (b₃+d₃)
       + dot c₁ c₂ c₃ c₁ c₂ c₃ * dot (b₁-d₁) (b₂-d₂) (b₃-d₃) (b₁-d₁) (b₂-d₂) (b₃-d₃))
    - chshDot a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃ * chshDot a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃
    = 2 * crossSq a₁ a₂ a₃ (b₁+d₁) (b₂+d₂) (b₃+d₃) + 2 * crossSq c₁ c₂ c₃ (b₁-d₁) (b₂-d₂) (b₃-d₃)
      + (dot a₁ a₂ a₃ (b₁+d₁) (b₂+d₂) (b₃+d₃) - dot c₁ c₂ c₃ (b₁-d₁) (b₂-d₂) (b₃-d₃))
        * (dot a₁ a₂ a₃ (b₁+d₁) (b₂+d₂) (b₃+d₃) - dot c₁ c₂ c₃ (b₁-d₁) (b₂-d₂) (b₃-d₃)) := by
  unfold chshDot dot crossSq
  constructive_arith

/-- 3. Tsirelson's bound: with unit directions, 8 − S² is a sum of squares. -/
theorem tsirelson (a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃ : R)
    (ha : dot a₁ a₂ a₃ a₁ a₂ a₃ = 1) (hc : dot c₁ c₂ c₃ c₁ c₂ c₃ = 1)
    (hb : dot b₁ b₂ b₃ b₁ b₂ b₃ = 1) (hd : dot d₁ d₂ d₃ d₁ d₂ d₃ = 1) :
    8 - chshDot a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃ * chshDot a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃
    = 2 * crossSq a₁ a₂ a₃ (b₁+d₁) (b₂+d₂) (b₃+d₃) + 2 * crossSq c₁ c₂ c₃ (b₁-d₁) (b₂-d₂) (b₃-d₃)
      + (dot a₁ a₂ a₃ (b₁+d₁) (b₂+d₂) (b₃+d₃) - dot c₁ c₂ c₃ (b₁-d₁) (b₂-d₂) (b₃-d₃))
        * (dot a₁ a₂ a₃ (b₁+d₁) (b₂+d₂) (b₃+d₃) - dot c₁ c₂ c₃ (b₁-d₁) (b₂-d₂) (b₃-d₃)) := by
  have h := chsh_sos a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃
  rw [ha, hc] at h
  have hsum : dot (b₁+d₁) (b₂+d₂) (b₃+d₃) (b₁+d₁) (b₂+d₂) (b₃+d₃)
      + dot (b₁-d₁) (b₂-d₂) (b₃-d₃) (b₁-d₁) (b₂-d₂) (b₃-d₃)
      = 2 * dot b₁ b₂ b₃ b₁ b₂ b₃ + 2 * dot d₁ d₂ d₃ d₁ d₂ d₃ := by
    unfold dot; constructive_arith
  rw [hb, hd] at hsum
  constructive_arith

/-- 4. 2√2 is reached: with 2s² = 1, the usual settings are unit directions and S = 4s, so S² = 8. -/
theorem tsirelson_reached (s : R) (hs : 2 * (s * s) = 1) :
    dot s s 0 s s 0 = 1 ∧ dot s (-s) 0 s (-s) 0 = 1 ∧
    chshDot 1 0 0 0 1 0 s s 0 s (-s) 0 = 4 * s ∧ (4 * s) * (4 * s) = 8 := by
  unfold chshDot dot
  refine ⟨by constructive_arith, by constructive_arith, by constructive_arith, by constructive_arith⟩

/-- Lagrange's identity: |x|²|y|² − (x·y)² is the squared length of the cross product. So a dot product of unit
directions has square at most 1 wherever squares are not negative. -/
theorem lagrange (x₁ x₂ x₃ y₁ y₂ y₃ : R) :
    dot x₁ x₂ x₃ x₁ x₂ x₃ * dot y₁ y₂ y₃ y₁ y₂ y₃ - dot x₁ x₂ x₃ y₁ y₂ y₃ * dot x₁ x₂ x₃ y₁ y₂ y₃
    = crossSq x₁ x₂ x₃ y₁ y₂ y₃ := by
  unfold dot crossSq; constructive_arith

/-- 5. Settings from any right triangle: with p² + q² = 1, the directions b = (p, q, 0) and d = (q, −p, 0) are
unit, and with a = (1, 0, 0), c = (0, 1, 0) the CHSH sum is 2(p + q). With p = 3/5, q = 4/5 that is 2.8, past
Bell's limit of 2 with rational numbers only (`chsh_345`). -/
theorem chsh_triangle (p q : R) (h : p * p + q * q = 1) :
    dot p q 0 p q 0 = 1 ∧ dot q (-p) 0 q (-p) 0 = 1 ∧ chshDot 1 0 0 0 1 0 p q 0 q (-p) 0 = 2 * (p + q) := by
  unfold chshDot dot
  refine ⟨by constructive_arith, by constructive_arith, by constructive_arith⟩

end Vectors

/-! ## Over the rationals: the bounds as inequalities, and a mix of fixed answers

Goal Q5 asks for inequalities. In the rationals squares are not negative, so the identities above become bounds. -/

section Rational

theorem crossSq_nn (x₁ x₂ x₃ y₁ y₂ y₃ : α) : 0 ≤ crossSq x₁ x₂ x₃ y₁ y₂ y₃ := by
  unfold crossSq
  have := OrderedFieldFacts.mul_self_nonneg (x₂ * y₃ - x₃ * y₂); have := OrderedFieldFacts.mul_self_nonneg (x₃ * y₁ - x₁ * y₃); have := OrderedFieldFacts.mul_self_nonneg (x₁ * y₂ - x₂ * y₁)
  constructive_arith

/-- A number whose square is at most 1 lies between −1 and 1. -/
theorem within_one (x : α) (h : x * x ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · rcases (OrderedFieldFacts.le_total (a := (-1)) (b := x)) with a | a
    · exact a
    · have h1 : (1:α) ≤ -x := by constructive_arith
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_left h1 (show (0:α) ≤ -x by constructive_arith)
      have e : x * x = 1 := by constructive_arith
      have : (x + 1) * (x - 1) = 0 := by constructive_arith
      cases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this <;> constructive_arith
  · rcases (OrderedFieldFacts.le_total (a := x) (b := 1)) with a | a
    · exact a
    · have := OrderedFieldFacts.mul_le_mul_of_nonneg_left a (show (0:α) ≤ x by constructive_arith)
      have e : x * x = 1 := by constructive_arith
      have : (x + 1) * (x - 1) = 0 := by constructive_arith
      cases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this <;> constructive_arith

/-- A dot product of unit directions is a correlation: it lies between −1 and 1. -/
theorem dot_within_one (x₁ x₂ x₃ y₁ y₂ y₃ : α) (hx : dot x₁ x₂ x₃ x₁ x₂ x₃ = 1) (hy : dot y₁ y₂ y₃ y₁ y₂ y₃ = 1) :
    -1 ≤ dot x₁ x₂ x₃ y₁ y₂ y₃ ∧ dot x₁ x₂ x₃ y₁ y₂ y₃ ≤ 1 := by
  apply within_one
  have := lagrange x₁ x₂ x₃ y₁ y₂ y₃
  have := crossSq_nn x₁ x₂ x₃ y₁ y₂ y₃
  rw [hx, hy] at *
  constructive_arith

/-- Tsirelson's bound as an inequality: with unit directions, S² ≤ 8. -/
theorem tsirelson_le (a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃ : α)
    (ha : dot a₁ a₂ a₃ a₁ a₂ a₃ = 1) (hc : dot c₁ c₂ c₃ c₁ c₂ c₃ = 1)
    (hb : dot b₁ b₂ b₃ b₁ b₂ b₃ = 1) (hd : dot d₁ d₂ d₃ d₁ d₂ d₃ = 1) :
    chshDot a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃ * chshDot a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃ ≤ 8 := by
  have h := tsirelson a₁ a₂ a₃ c₁ c₂ c₃ b₁ b₂ b₃ d₁ d₂ d₃ ha hc hb hd
  have := crossSq_nn a₁ a₂ a₃ (b₁+d₁) (b₂+d₂) (b₃+d₃)
  have := crossSq_nn c₁ c₂ c₃ (b₁-d₁) (b₂-d₂) (b₃-d₃)
  have := OrderedFieldFacts.mul_self_nonneg (dot a₁ a₂ a₃ (b₁+d₁) (b₂+d₂) (b₃+d₃) - dot c₁ c₂ c₃ (b₁-d₁) (b₂-d₂) (b₃-d₃))
  constructive_arith

/-- The 3-4-5 settings reach 2.8: five times the CHSH sum is 14. -/
theorem chsh_345 (p q : α) (hp : 5 * p = 3) (hq : 5 * q = 4) :
    5 * chshDot 1 0 0 0 1 0 p q 0 q (-p) 0 = 14 := by
  unfold chshDot dot; constructive_arith

/-- A fixed answer as a rational, ±1. -/
def pmR (b : Bool) : α := if b then 1 else -1

/-- The CHSH sum of one row of fixed answers, as a rational. -/
def chshRow (r : Bool × Bool × Bool × Bool) : α :=
  pmR r.1 * pmR r.2.2.1 + pmR r.1 * pmR r.2.2.2 + pmR r.2.1 * pmR r.2.2.1 - pmR r.2.1 * pmR r.2.2.2

theorem chshRow_bound (r : Bool × Bool × Bool × Bool) : -2 ≤ chshRow (α := α) r ∧ chshRow (α := α) r ≤ 2 := by
  obtain ⟨a, c, b, d⟩ := r
  cases a <;> cases c <;> cases b <;> cases d <;> 
    (simp only [chshRow, pmR, if_true, Bool.false_eq_true, if_false]; constructor <;> constructive_arith)

/-- A local model: rows of fixed answers (a hidden cause), each with a weight. Its CHSH sum is the weighted sum of
the rows', and its total weight is the sum of the weights. -/
def mixSum : List (α × (Bool × Bool × Bool × Bool)) → α
  | [] => 0
  | (w, r) :: rest => w * chshRow r + mixSum rest

def mixWeight : List (α × (Bool × Bool × Bool × Bool)) → α
  | [] => 0
  | (w, _) :: rest => w + mixWeight rest

/-- 6. Bell's theorem for any mix: with weights that are not negative, the CHSH sum lies within 2 times the total
weight. With total weight 1 (probabilities) that is Bell's limit, −2 ≤ S ≤ 2, for every local model with finitely
many hidden causes. -/
theorem chsh_mix (l : List (α × (Bool × Bool × Bool × Bool))) (h : ∀ x, x ∈ l → 0 ≤ x.1) :
    -(2 * mixWeight l) ≤ mixSum l ∧ mixSum l ≤ 2 * mixWeight l := by
  induction l with
  | nil => exact ⟨by show -(2 * (0:α)) ≤ 0; constructive_arith, by show (0:α) ≤ 2 * 0; constructive_arith⟩
  | cons x rest ih =>
    obtain ⟨w, r⟩ := x
    have hw : 0 ≤ w := h (w, r) (List.mem_cons_self)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have b := chshRow_bound (α := α) r
    have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.2 hw
    have v := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.1 hw
    show -(2 * (w + mixWeight rest)) ≤ w * chshRow r + mixSum rest ∧ w * chshRow r + mixSum rest ≤ 2 * (w + mixWeight rest)
    constructor <;> constructive_arith

/-- So no local model reaches what goal Q5 asks for: with total weight 1, five times its CHSH sum is at most 10,
short of 14. -/
theorem local_misses_q5 (l : List (α × (Bool × Bool × Bool × Bool))) (h : ∀ x, x ∈ l → 0 ≤ x.1)
    (h1 : mixWeight l = 1) : ¬ (14 ≤ 5 * mixSum l) := by
  have := (chsh_mix l h).2; rw [h1] at this; constructive_arith

end Rational


end RealityCheck.Bell
