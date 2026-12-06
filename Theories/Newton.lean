import RealityCheck.Basic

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

Domains: gravity, and spacetime and motion. That is what the Principia claims: how bodies move and how they
attract. It says nothing about light as a wave, atoms, particles, heat or the universe as a whole, so those
targets are shown as outside its domain and count neither for nor against it. Its wrong answers inside its own
domains (light bending, Mercury, clocks, the top speed) still count as ruled out.
-/

namespace Theories

open RealityCheck

/-! ## Newton's own pieces: two bodies on a line, pushed apart by a constant force

Two bodies of mass 2 on a line with a constant force of 4 between them (equal and opposite, Newton's third law),
so the first speeds up at 2 and the second at −2, and the pair has potential energy 4·(x₂ − x₁). Positions are in
the state, so the evolution is a real flow: evolving for t and then s is evolving for s + t. Everything is a
polynomial in the time, so the rationals are enough. Handed over here, not in a shared kit. -/

namespace NewtonPieces

/-- The state: the two positions and the two velocities. -/
structure Sys where
  x1 : Rat
  x2 : Rat
  v1 : Rat
  v2 : Rat

/-- Newton's second law, solved: constant accelerations 2 and −2. -/
def evolve (t : Rat) (s : Sys) : Sys :=
  ⟨s.x1 + s.v1 * t + t * t, s.x2 + s.v2 * t - t * t, s.v1 + 2 * t, s.v2 - 2 * t⟩

/-- The first part is the first body (its kinetic energy and momentum); the second part is the second body
together with the pair's potential energy. -/
def energyOf (i : Fin 2) (s : Sys) : Rat := if i = 0 then s.v1 * s.v1 else s.v2 * s.v2 + 4 * (s.x2 - s.x1)
def momentumOf (i : Fin 2) (s : Sys) (j : Fin 3) : Rat :=
  if j = 0 then (if i = 0 then 2 * s.v1 else 2 * s.v2) else 0

def kit : Conserved ratScalars where
  Sys := Sys
  evolve := evolve
  energyOf := energyOf
  momentumOf := momentumOf
  angMomOf _ _ _ := (0 : Rat)

def model : Model := { conserved := some kit }

/-- Both bodies at rest at the same place: no energy, no momentum. -/
def rest : Sys := ⟨0, 0, 0, 0⟩

/-- The first moving at 1 and the second at rest. -/
def sample : Sys := ⟨0, 0, 1, 0⟩

theorem energy_eq (s : Sys) : kit.energy s = (s.v1 * s.v1 + (s.v2 * s.v2 + 4 * (s.x2 - s.x1)) : Rat) := rfl
theorem energy0 (s : Sys) : kit.energyOf 0 s = (s.v1 * s.v1 : Rat) := rfl
theorem momentum_eq (s : Sys) : kit.momentum s 0 = (2 * s.v1 + 2 * s.v2 : Rat) := rfl
theorem momentum0 (s : Sys) : kit.momentumOf 0 s 0 = (2 * s.v1 : Rat) := rfl
theorem momentum_side (s : Sys) (j : Fin 3) (hj : j ≠ 0) : kit.momentum s j = (0 : Rat) := by
  show momentumOf 0 s j + momentumOf 1 s j = (0:Rat)
  simp only [momentumOf, hj, ite_false]; decide +kernel

theorem evolve_zero (s : Sys) : evolve 0 s = s := by
  cases s; simp only [evolve]; congr 1 <;> grind

/-- The evolution is a flow. -/
theorem evolve_add (a b : Rat) (s : Sys) : evolve (a + b) s = evolve a (evolve b s) := by
  cases s; simp only [evolve]; congr 1 <;> grind

theorem flow : kit.flow := ⟨evolve_zero, fun a b s _ _ => evolve_add a b s⟩

theorem keeps_energy (t : Rat) (s : Sys) : kit.energy (evolve t s) = kit.energy s := by
  rw [energy_eq, energy_eq]; simp only [evolve]; grind

theorem keeps_momentum (t : Rat) (s : Sys) (j : Fin 3) : kit.momentum (evolve t s) j = kit.momentum s j := by
  by_cases hj : j = 0
  · subst hj; rw [momentum_eq, momentum_eq]; simp only [evolve]; grind
  · rw [momentum_side _ j hj, momentum_side _ j hj]

theorem trades_energy : kit.energyOf 0 (evolve 1 sample) ≠ kit.energyOf 0 sample := by
  rw [energy0, energy0]; simp only [evolve, sample]; grind

theorem trades_momentum : kit.momentumOf 0 (evolve 1 sample) 0 ≠ kit.momentumOf 0 sample 0 := by
  rw [momentum0, momentum0]; simp only [evolve, sample]; grind

/-- The moving pair carries energy; the pair at rest carries none. -/
theorem differs_energy : kit.energy sample ≠ kit.energy rest := by
  rw [energy_eq, energy_eq]; simp only [sample, rest]; grind

/-- The moving pair carries momentum; the pair at rest carries none. -/
theorem differs_momentum : kit.momentum sample 0 ≠ kit.momentum rest 0 := by
  rw [momentum_eq, momentum_eq]; simp only [sample, rest]; grind

/-- C1: the evolution is a flow; the total energy (kinetic plus potential) stays, it differs between states,
and the first body's kinetic energy changes as the force acts. -/
theorem c1 : Statement .C1 model :=
  ⟨flow, fun t s => keeps_energy t s, ⟨sample, rest, differs_energy⟩, ⟨(1:Rat), sample, trades_energy⟩⟩

/-- C2: the evolution is a flow; the total momentum stays (the two forces are equal and opposite), it differs
between states, and the first body's momentum changes. -/
theorem c2 : Statement .C2 model :=
  ⟨flow, fun t s j => keeps_momentum t s j, ⟨sample, rest, 0, differs_momentum⟩, ⟨(1:Rat), sample, 0, trades_momentum⟩⟩

end NewtonPieces

def newton : Theory := {
  name := "Newton's mechanics and gravity (1687)",
  domains := [.gravity, .motion],
  about := "Newton's three laws of motion and universal gravitation, in absolute space and time, as in the Principia (1687). It gets falling, orbits and the conservation laws right, and predicts something else for light bending, Mercury, clocks, top speed and anything quantum. Sources: Newton, Principia (1687); Soldner (1801) on light bending; Le Verrier (1859) on Mercury; Will, Living Reviews in Relativity (2014).",
  model := NewtonPieces.model,
  met := [⟨.C1, NewtonPieces.c1⟩, ⟨.C2, NewtonPieces.c2⟩],
  answers := [
  { id := "M1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M2", evidence := .notYet,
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
  { id := "M14", evidence := .notYet,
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
  { id := "F6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G1", evidence := .established,
    note := "Gravitational and inertial mass are equal, so everything falls alike; Newton tested it with pendulums.",
    origin := "Newton, Principia (1687); Goldstein, Classical Mechanics (1980)" },
  { id := "G2", evidence := .established,
    note := "The law of universal gravitation: always attractive, proportional to the masses, 1/r².",
    origin := "Newton, Principia (1687); Goldstein, Classical Mechanics (1980)" },
  { id := "G3", evidence := .ruledOut, value := some 875000,
    note := "Treating light as particles gives 0.875 arcseconds, half the measured value (Soldner 1801)." },
  { id := "G4", evidence := .ruledOut, value := some 0,
    note := "Newton's pull from the other planets leaves about 43 arcseconds a century unexplained (Le Verrier 1859)." },
  { id := "G5", evidence := .ruledOut,
    note := "Time is absolute, so clocks run alike at every height." },
  { id := "G6", evidence := .ruledOut,
    note := "Gravity acts instantly; there are no waves and orbits don't decay." },
  { id := "G7", evidence := .ruledOut,
    note := "No ringing black holes: gravity acts instantly and nothing rings." },
  { id := "G8", evidence := .ruledOut,
    note := "A spinning mass pulls exactly like a still one; no dragging." },
  { id := "G9", evidence := .ruledOut,
    note := "Visible matter gives orbital speeds that fall with distance." },
  { id := "G10", evidence := .ruledOut, value := some 0,
    note := "Gravity acts instantly and there are no waves to carry energy off, so two bodies keep their orbital period: it predicts no change." },
  { id := "G11", evidence := .ruledOut, value := some 0,
    note := "Time is absolute and nothing slows a signal near a mass, so no delay is predicted." },
  { id := "G13", evidence := .ruledOut,
    note := "A particle carries no wave, so there are no fringes for gravity to shift. The size of the measured shift does use Newton's potential energy m·g·h." },
  { id := "G14", evidence := .ruledOut,
    note := "A ball bouncing on a floor can have any height, however small, so every slit would let some through." },
  { id := "L1", evidence := .ruledOut,
    note := "Speeds add without limit." },
  { id := "L2", evidence := .ruledOut,
    note := "Mechanics is the same in every uniformly moving frame (Galilean relativity), but light's speed changes from frame to frame." },
  { id := "L3", evidence := .forcedFit,
    note := "Three space directions and absolute time are assumed." },
  { id := "L4", evidence := .ruledOut,
    note := "Gravity acts instantly at any distance." },
  { id := "L5", evidence := .ruledOut,
    note := "Time and length are absolute." },
  { id := "L7", evidence := .ruledOut,
    note := "Mass is conserved on its own: a body that gives off energy keeps its mass." },
  { id := "Q1", evidence := .ruledOut,
    note := "Measurements don't disturb each other, so order doesn't matter." },
  { id := "Q2", evidence := .ruledOut,
    note := "Particles follow single paths and don't interfere." },
  { id := "Q3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q5", evidence := .ruledOut,
    note := "A local classical theory stays within Bell's 2." },
  { id := "Q6", evidence := .notYet,
    note := "Says nothing about quantum measurement." },
  { id := "Q7", evidence := .ruledOut,
    note := "Energy varies continuously." },
  { id := "Q8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q9", evidence := .ruledOut,
    note := "Position and momentum can both be exact." },
  { id := "Q10", evidence := .ruledOut,
    note := "Every quantity has a value fixed in advance, so the sum stays within 4." },
  { id := "Q11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q12", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T4", evidence := .established,
    note := "Motion is deterministic and can be run backwards exactly.",
    origin := "Newton, Principia (1687); Goldstein, Classical Mechanics (1980)" },
  { id := "T5", evidence := .notYet,
    note := "Says nothing about heat. Classical statistical mechanics built on it gives 3R = 24.94 J/(mol·K), four times too much." },
  { id := "C1", evidence := .proved, proofs := [``NewtonPieces.c1],
    note := "Energy is conserved for conservative forces (stated later, from Newton's laws). Proved for two bodies on a line pushed apart by a constant force: the evolution is a real flow, kinetic plus potential energy stays the same, and the first body's kinetic energy changes." },
  { id := "C2", evidence := .proved, proofs := [``NewtonPieces.c2],
    note := "From the third law. Proved for two bodies on a line pushed apart by a constant force, equal and opposite on the two: the total momentum stays the same while each body's changes." },
  { id := "C3", evidence := .established,
    note := "From central forces.",
    origin := "Newton, Principia (1687); Goldstein, Classical Mechanics (1980)" },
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
  { id := "K7", evidence := .notYet,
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
    note := "Says nothing about this." },
  { id := "N6", evidence := .notYet,
    note := "Says nothing about this." }
] }

end Theories
