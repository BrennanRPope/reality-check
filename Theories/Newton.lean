import RealityCheck.Basic
import RealityCheck.Collision

/-!
# Newton's mechanics and gravity (1687): a first-pass answer sheet

Newton's three laws of motion and universal gravitation, in absolute space and absolute time. Sources: Newton,
Philosophiæ Naturalis Principia Mathematica (1687); Soldner (1801) for light bending treated as particles; Le Verrier
(1859) for Mercury's leftover turn; Will, Living Reviews in Relativity (2014).

Where Newton's theory predicts something other than what is measured, the answer is ruled out; where it says
nothing, not yet.

A first pass, written Dec 3, 2026, to show how far a past theory got under the same rule as any other
Corrections welcome.
Only a target proved in Lean counts as met. The pieces below meet C1 and C2 for Newton's
elastic collision on a line (Dec 5, 2026); the rest stay checked or ruled out.
-/

namespace Theories

open RealityCheck

/-! ## Newton's own pieces: two bodies bouncing on a line

Handed over here, not in the shared kit RealityCheck.Collision (which holds only the algebra of the bounce), so
citing the kit gives no theory a score. Positions are left out: over any positive time the bodies have met and
bounced, which is all C1 and C2 ask about. -/

namespace NewtonPieces

open RealityCheck.Collision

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

/-- Both bodies at rest: no energy, no momentum. -/
def rest : Sys := ⟨⟨1, 1, 0, 0⟩, by grind, by grind⟩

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

/-- The moving pair carries energy; the pair at rest carries none. -/
theorem differs_energy : kit.energy sample ≠ kit.energy rest := by
  rw [energy_eq, energy_eq]
  simp [sample, rest, ke]
  have z : (0:Rat) / 2 = 0 := by rw [Rat.div_def, Rat.zero_mul]
  rw [z]
  intro e
  have h : (1:Rat) / 2 * 2 = 1 := Rat.div_mul_cancel (by grind)
  have e' : (1:Rat) / 2 = 0 := by grind
  rw [e'] at h; grind

/-- The moving pair carries momentum; the pair at rest carries none. -/
theorem differs_momentum : kit.momentum sample 0 ≠ kit.momentum rest 0 := by
  rw [momentum_eq, momentum_eq]; simp [sample, rest]; grind

/-- C1: no time, no change; the total kinetic energy stays, it differs between states, and the first body's energy changes in the
bounce. -/
theorem c1 : Statement .C1 model :=
  ⟨fun x => evolve_nonpos 0 (by grind) x, fun t x => keeps_energy t x, ⟨sample, rest, differs_energy⟩, ⟨(1:Rat), sample, trades_energy⟩⟩

/-- C2: no time, no change; the total momentum stays, it differs between states, and the first body's momentum changes in the
bounce. -/
theorem c2 : Statement .C2 model :=
  ⟨fun x => evolve_nonpos 0 (by grind) x, fun t x j => keeps_momentum t x j, ⟨sample, rest, 0, differs_momentum⟩, ⟨(1:Rat), sample, 0, trades_momentum⟩⟩

end NewtonPieces

def newton : Theory := {
  name := "Newton's mechanics and gravity (1687)",
  about := "Newton's three laws of motion and universal gravitation, in absolute space and time, as in the Principia (1687). It gets falling, orbits and the conservation laws right, and predicts something else for light bending, Mercury, clocks, top speed and anything quantum. Sources: Newton, Principia (1687); Soldner (1801) on light bending; Le Verrier (1859) on Mercury; Will, Living Reviews in Relativity (2014).",
  model := NewtonPieces.model,
  met := [⟨.C1, NewtonPieces.c1⟩, ⟨.C2, NewtonPieces.c2⟩],
  answers := [
  { id := "M1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M7", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M9", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M10", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M12", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F1", evidence := .notYet,
    note := "No electric force in Newton's theory; Coulomb's 1/r² law (1785) was added from outside." },
  { id := "F2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G1", evidence := .checked,
    note := "Gravitational and inertial mass are equal, so everything falls alike; Newton tested it with pendulums." },
  { id := "G2", evidence := .checked,
    note := "The law of universal gravitation: always attractive, proportional to the masses, 1/r²." },
  { id := "G3", evidence := .ruledOut, value := some 875000,
    note := "Treating light as particles gives 0.875 arcseconds, half the measured value (Soldner 1801)." },
  { id := "G4", evidence := .ruledOut, value := some 0,
    note := "Newton's pull from the other planets leaves about 43 arcseconds a century unexplained (Le Verrier 1859)." },
  { id := "G5", evidence := .ruledOut,
    note := "Time is absolute, so clocks run alike at every height." },
  { id := "G6", evidence := .ruledOut,
    note := "Gravity acts instantly; there are no waves and orbits don't decay." },
  { id := "G7", evidence := .partly,
    note := "Michell (1783) and Laplace saw that a dense enough star could trap light; nothing on mergers, ringing or horizons." },
  { id := "G8", evidence := .ruledOut,
    note := "A spinning mass pulls exactly like a still one; no dragging." },
  { id := "G9", evidence := .ruledOut,
    note := "Visible matter gives orbital speeds that fall with distance." },
  { id := "L1", evidence := .ruledOut,
    note := "Speeds add without limit." },
  { id := "L2", evidence := .partly,
    note := "Mechanics is the same in every uniformly moving frame (Galilean relativity), but light's speed changes from frame to frame." },
  { id := "L3", evidence := .forcedFit,
    note := "Three space directions and absolute time are assumed." },
  { id := "L4", evidence := .ruledOut,
    note := "Gravity acts instantly at any distance." },
  { id := "L5", evidence := .ruledOut,
    note := "Time and length are absolute." },
  { id := "L6", evidence := .ruledOut,
    note := "Galilean boosts combine into a boost with no rotation." },
  { id := "Q1", evidence := .ruledOut,
    note := "Measurements don't disturb each other, so order doesn't matter." },
  { id := "Q2", evidence := .ruledOut,
    note := "Particles follow single paths and don't interfere." },
  { id := "Q3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q5", evidence := .ruledOut,
    note := "A local classical theory stays within Bell's 2." },
  { id := "Q6", evidence := .checked,
    note := "Every measurement has a definite result by construction." },
  { id := "Q7", evidence := .ruledOut,
    note := "Energy varies continuously." },
  { id := "Q8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q9", evidence := .ruledOut,
    note := "Position and momentum can both be exact." },
  { id := "T1", evidence := .notYet,
    note := "The laws run the same backwards; no arrow." },
  { id := "T2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T4", evidence := .checked,
    note := "Motion is deterministic and can be run backwards exactly." },
  { id := "C1", evidence := .proved, proofs := [``Collision.collide_energy, ``NewtonPieces.c1],
    note := "Energy is conserved for conservative forces (stated later, from Newton's laws). Proved for an elastic collision on a line, where energy passes between the two bodies." },
  { id := "C2", evidence := .proved, proofs := [``Collision.collide_momentum, ``NewtonPieces.c2],
    note := "From the third law. Proved for an elastic collision on a line, where momentum passes between the two bodies." },
  { id := "C3", evidence := .checked,
    note := "From central forces." },
  { id := "C4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K5", evidence := .partly,
    note := "Jeans (1902) showed with Newtonian gravity that small lumps grow; the history of galaxies needs more." },
  { id := "K6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N5", evidence := .notYet,
    note := "Says nothing about this." }
] }

end Theories
