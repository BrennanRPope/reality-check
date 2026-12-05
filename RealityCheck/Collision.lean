import RealityCheck.Basic

/-!
# A shared kit: two bodies colliding elastically on a line (Newton)

Two bodies with masses m₁, m₂ > 0 meet head-on and bounce. Newton's elastic collision gives the velocities after,
v₁' = ((m₁ − m₂)v₁ + 2m₂v₂)/(m₁ + m₂) and v₂' = ((m₂ − m₁)v₂ + 2m₁v₁)/(m₁ + m₂). `collide_energy` and
`collide_momentum` prove the kinetic energy ½mv² and the momentum mv summed over the two are the same after, and
`kit` hands this over as a Reality Check conservation kit (each body is one part) in which `c1` and `c2` meet
targets C1 and C2: the totals stay, and energy and momentum pass from one body to the other.

It shows the conservation goals can be met, and what meeting them takes: an evolution where something is exchanged.
Known mathematics (Huygens and Wren, 1669; Newton). A theory meets C1 or C2 by proving them for its own evolution;
a theory whose collisions are these can use the kit as it stands. Angular momentum and charge are not exchanged here,
so C3 and C4 are not met by it.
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

/-- The state: a pair of bodies with positive masses. Over any positive time the bodies have met and bounced. -/
structure Sys where
  p : Pair
  pos1 : 0 < p.m1
  pos2 : 0 < p.m2

theorem sum_ne (x : Sys) : x.p.m1 + x.p.m2 ≠ 0 := by have := x.pos1; have := x.pos2; grind

def evolve (t : Rat) (x : Sys) : Sys :=
  if 0 < t then ⟨collide x.p, x.pos1, x.pos2⟩ else x

def kit : Conserved ratScalars where
  Sys := Sys
  evolve := evolve
  energyOf i x := if i = 0 then ke x.p.m1 x.p.v1 else ke x.p.m2 x.p.v2
  momentumOf i x j := if j = 0 then (if i = 0 then x.p.m1 * x.p.v1 else x.p.m2 * x.p.v2) else 0
  angMomOf _ _ _ := 0
  chargeOf _ _ := 0

def model : Model := { conserved := some kit }

/-- Equal masses, the first moving at 1 and the second at rest: after the bounce they trade velocities. -/
def sample : Sys := ⟨⟨1, 1, 1, 0⟩, by grind, by grind⟩

theorem energy_eq (x : Sys) : kit.energy x = ke x.p.m1 x.p.v1 + ke x.p.m2 x.p.v2 := rfl
theorem energy0 (x : Sys) : kit.energyOf 0 x = ke x.p.m1 x.p.v1 := rfl
theorem momentum_eq (x : Sys) : kit.momentum x 0 = x.p.m1 * x.p.v1 + x.p.m2 * x.p.v2 := rfl
theorem momentum0 (x : Sys) : kit.momentumOf 0 x 0 = x.p.m1 * x.p.v1 := rfl
theorem momentum_side (x : Sys) (j : Fin 3) (hj : j ≠ 0) : kit.momentum x j = 0 := by
  show (if j = 0 then _ else 0) + (if j = 0 then _ else 0) = (0:Rat)
  simp [hj]; grind

theorem evolve_pos (t : Rat) (ht : 0 < t) (x : Sys) : (evolve t x).p = collide x.p := by simp [evolve, ht]
theorem evolve_nonpos (t : Rat) (ht : ¬ 0 < t) (x : Sys) : evolve t x = x := by simp [evolve, ht]

theorem half_zero : ((1:Rat) - 1 + 0) / (1 + 1) = 0 := by
  rw [show (1:Rat) - 1 + 0 = 0 by grind, Rat.div_def, Rat.zero_mul]

theorem keeps_energy (t : Rat) (x : Sys) : kit.energy (evolve t x) = kit.energy x := by
  by_cases ht : (0:Rat) < t
  · rw [energy_eq, energy_eq, evolve_pos t ht]; exact collide_energy x.p (sum_ne x)
  · rw [evolve_nonpos t ht]

theorem keeps_momentum (t : Rat) (x : Sys) (j : Fin 3) : kit.momentum (evolve t x) j = kit.momentum x j := by
  by_cases hj : j = 0
  · subst hj
    by_cases ht : (0:Rat) < t
    · rw [momentum_eq, momentum_eq, evolve_pos t ht]; exact collide_momentum x.p (sum_ne x)
    · rw [evolve_nonpos t ht]
  · rw [momentum_side _ j hj, momentum_side _ j hj]

theorem trades_energy : kit.energyOf 0 (evolve 1 sample) ≠ kit.energyOf 0 sample := by
  rw [energy0, energy0, evolve_pos 1 (by grind)]
  simp [sample, collide, ke]
  rw [half_zero, Rat.zero_mul, Rat.div_def (0:Rat), Rat.zero_mul]
  intro e
  have h : (1:Rat) / 2 * 2 = 1 := Rat.div_mul_cancel (by grind)
  rw [← e] at h; grind

theorem trades_momentum : kit.momentumOf 0 (evolve 1 sample) 0 ≠ kit.momentumOf 0 sample 0 := by
  rw [momentum0, momentum0, evolve_pos 1 (by grind)]
  simp [sample, collide]
  rw [half_zero]; grind

/-- C1: the total kinetic energy stays, and the first body's energy changes in the bounce. -/
theorem c1 : Statement .C1 model := ⟨fun t x => keeps_energy t x, ⟨(1:Rat), sample, trades_energy⟩⟩

/-- C2: the total momentum stays, and the first body's momentum changes in the bounce. -/
theorem c2 : Statement .C2 model := ⟨fun t x j => keeps_momentum t x j, ⟨(1:Rat), sample, 0, trades_momentum⟩⟩

end RealityCheck.Collision
