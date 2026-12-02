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

Core Lean has no real numbers, so 2√2 appears through s with 2s² = 1 and the bound as a sum of squares.
-/

namespace RealityCheck.Bell

open Lean.Grind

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
  grind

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
    unfold dot; grind
  rw [hb, hd] at hsum
  grind

/-- 4. 2√2 is reached: with 2s² = 1, the usual settings are unit directions and S = 4s, so S² = 8. -/
theorem tsirelson_reached (s : R) (hs : 2 * (s * s) = 1) :
    dot s s 0 s s 0 = 1 ∧ dot s (-s) 0 s (-s) 0 = 1 ∧
    chshDot 1 0 0 0 1 0 s s 0 s (-s) 0 = 4 * s ∧ (4 * s) * (4 * s) = 8 := by
  unfold chshDot dot
  refine ⟨by grind, by grind, by grind, by grind⟩

end Vectors

end RealityCheck.Bell
