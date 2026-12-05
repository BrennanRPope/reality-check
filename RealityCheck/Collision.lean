import RealityCheck.Basic

/-!
# A shared kit: two bodies colliding elastically on a line (Newton)

Two bodies with masses m₁, m₂ > 0 meet head-on and bounce. Newton's elastic collision gives the velocities after,
v₁' = ((m₁ − m₂)v₁ + 2m₂v₂)/(m₁ + m₂) and v₂' = ((m₂ − m₁)v₂ + 2m₁v₁)/(m₁ + m₂). `collide_energy` and
`collide_momentum` prove the kinetic energy ½mv² and the momentum mv summed over the two are the same after.

The kit has no ready-made model, so it meets no target by itself: a theory meets C1 or C2 by handing over its own
evolution and proving the goals for it. The Newton sheet (`Theories/Newton.lean`) shows one way: each body is one
part, and energy and momentum pass between them in the bounce. Known mathematics (Huygens and Wren, 1669; Newton).
-/

namespace RealityCheck.Collision

/-- Two bodies on a line: masses and velocities. -/
structure Pair where
  m1 : Rat
  m2 : Rat
  v1 : Rat
  v2 : Rat

/-- The elastic bounce. -/
def collide (x : Pair) : Pair :=
  { x with
    v1 := ((x.m1 - x.m2) * x.v1 + 2 * x.m2 * x.v2) / (x.m1 + x.m2)
    v2 := ((x.m2 - x.m1) * x.v2 + 2 * x.m1 * x.v1) / (x.m1 + x.m2) }

def ke (m v : Rat) : Rat := m * v * v / 2

theorem cancel (x y d : Rat) (hd : d ≠ 0) (h : x * d = y * d) : x = y := by
  have h2 : (x - y) * d = 0 := by grind
  cases Rat.mul_eq_zero.mp h2 with
  | inl a => grind
  | inr a => exact absurd a hd

/-- Momentum is the same after the bounce. -/
theorem collide_momentum (x : Pair) (h : x.m1 + x.m2 ≠ 0) :
    x.m1 * (collide x).v1 + x.m2 * (collide x).v2 = x.m1 * x.v1 + x.m2 * x.v2 := by
  simp only [collide]
  generalize hS : x.m1 + x.m2 = S at h
  have e1 : ((x.m1 - x.m2) * x.v1 + 2 * x.m2 * x.v2) / S * S = (x.m1 - x.m2) * x.v1 + 2 * x.m2 * x.v2 :=
    Rat.div_mul_cancel h
  have e2 : ((x.m2 - x.m1) * x.v2 + 2 * x.m1 * x.v1) / S * S = (x.m2 - x.m1) * x.v2 + 2 * x.m1 * x.v1 :=
    Rat.div_mul_cancel h
  generalize ((x.m1 - x.m2) * x.v1 + 2 * x.m2 * x.v2) / S = a at e1
  generalize ((x.m2 - x.m1) * x.v2 + 2 * x.m1 * x.v1) / S = b at e2
  apply cancel _ _ S h
  grind

/-- Kinetic energy is the same after the bounce. -/
theorem collide_energy (x : Pair) (h : x.m1 + x.m2 ≠ 0) :
    ke x.m1 (collide x).v1 + ke x.m2 (collide x).v2 = ke x.m1 x.v1 + ke x.m2 x.v2 := by
  simp only [collide, ke]
  generalize hS : x.m1 + x.m2 = S at h
  have e1 : ((x.m1 - x.m2) * x.v1 + 2 * x.m2 * x.v2) / S * S = (x.m1 - x.m2) * x.v1 + 2 * x.m2 * x.v2 :=
    Rat.div_mul_cancel h
  have e2 : ((x.m2 - x.m1) * x.v2 + 2 * x.m1 * x.v1) / S * S = (x.m2 - x.m1) * x.v2 + 2 * x.m1 * x.v1 :=
    Rat.div_mul_cancel h
  generalize ((x.m1 - x.m2) * x.v1 + 2 * x.m2 * x.v2) / S = a at e1
  generalize ((x.m2 - x.m1) * x.v2 + 2 * x.m1 * x.v1) / S = b at e2
  have h2 : S * S ≠ 0 := by
    intro e; cases Rat.mul_eq_zero.mp e with
    | inl a => exact h a
    | inr a => exact h a
  apply cancel _ _ (2 * (S * S)) (by grind)
  have ea : a * S = (x.m1 - x.m2) * x.v1 + 2 * x.m2 * x.v2 := e1
  have eb : b * S = (x.m2 - x.m1) * x.v2 + 2 * x.m1 * x.v1 := e2
  have hd : ∀ y : Rat, y / 2 * 2 = y := fun y => Rat.div_mul_cancel (by grind)
  have k1 := hd (x.m1 * a * a); have k2 := hd (x.m2 * b * b)
  have k3 := hd (x.m1 * x.v1 * x.v1); have k4 := hd (x.m2 * x.v2 * x.v2)
  generalize x.m1 * a * a / 2 = A at k1
  generalize x.m2 * b * b / 2 = B at k2
  generalize x.m1 * x.v1 * x.v1 / 2 = C at k3
  generalize x.m2 * x.v2 * x.v2 / 2 = D at k4
  rw [← hS] at ea eb ⊢
  grind

end RealityCheck.Collision
