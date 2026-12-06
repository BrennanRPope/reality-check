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
Only a target proved in Lean counts as met. The pieces below meet C1 and C2 (Dec 5, 2026), and C3, T4, G1 and
G2 (Dec 6, 2026): two bodies pushed apart by a central force, and the law of universal gravitation with one mass
for weight and inertia. The rest stay ruled out, partly derived or not yet.

Domains: gravity, and spacetime and motion. That is what the Principia claims: how bodies move and how they
attract. It says nothing about light as a wave, atoms, particles, heat or the universe as a whole, so those
targets are shown as outside its domain and count neither for nor against it. Its wrong answers inside its own
domains (light bending, Mercury, clocks, the top speed) still count as ruled out.
-/

namespace Theories

open RealityCheck

/-! ## Newton's own pieces

**Motion (C1 to C3, T4).** Two bodies of mass 2 pushed apart by a constant force of 4 along the line joining
them, equal and opposite (Newton's third law, in its strong form: the force acts along the line of centres). They
share their sideways position and sideways velocity, so the line joining them always points along x and the force
stays along it: the first body speeds up at 2 along x, the second at −2, and both drift sideways at a steady
velocity. The pair has potential energy 4·(x₂ − x₁). Positions are in the state, so the evolution is a real flow:
evolving for t and then s is evolving for s + t, for every t, so running it for −1 undoes running it for 1.
Everything is a polynomial in the time, so the rationals are enough. Each body's angular momentum about the origin
is r × p, and it changes as the force acts, while the total does not: the force is central.

**Gravity (G1, G2).** The pull between masses m₁ and m₂ a distance r apart is G·m₁m₂/r², and a body's acceleration
is the pull on it divided by its mass (the second law), with one mass serving as both the weight and the inertia
(Newton's postulate, which he tested with pendulums of gold, silver, lead, glass, sand, salt, wood, water and
wheat). Time is absolute, so every clock runs at rate 1; gravity acts at once, so it has no waves.

Handed over here, not in a shared kit. -/

namespace NewtonPieces

/-- The state: the two positions and velocities along x, and the shared sideways position (y, z) and sideways
velocity (vy, vz). -/
structure Sys where
  x1 : Rat
  x2 : Rat
  v1 : Rat
  v2 : Rat
  y : Rat
  z : Rat
  vy : Rat
  vz : Rat

/-- Newton's second law, solved: constant accelerations 2 and −2 along x, none sideways. -/
def evolve (t : Rat) (s : Sys) : Sys :=
  ⟨s.x1 + s.v1 * t + t * t, s.x2 + s.v2 * t - t * t, s.v1 + 2 * t, s.v2 - 2 * t,
   s.y + s.vy * t, s.z + s.vz * t, s.vy, s.vz⟩

/-- Body i's position and velocity, as 3-vectors. -/
def pos (i : Fin 2) (s : Sys) : Fin 3 → Rat := fun j =>
  if j = 0 then (if i = 0 then s.x1 else s.x2) else if j = 1 then s.y else s.z
def vel (i : Fin 2) (s : Sys) : Fin 3 → Rat := fun j =>
  if j = 0 then (if i = 0 then s.v1 else s.v2) else if j = 1 then s.vy else s.vz

/-- The cross product. -/
def cross (a b : Fin 3 → Rat) : Fin 3 → Rat := fun j =>
  if j = 0 then a 1 * b 2 - a 2 * b 1 else if j = 1 then a 2 * b 0 - a 0 * b 2 else a 0 * b 1 - a 1 * b 0

/-- The first part is the first body (its kinetic energy ½·2·v², momentum 2v and angular momentum r × 2v about the
origin); the second part is the second body together with the pair's potential energy. -/
def energyOf (i : Fin 2) (s : Sys) : Rat :=
  if i = 0 then s.v1 * s.v1 + s.vy * s.vy + s.vz * s.vz
  else s.v2 * s.v2 + s.vy * s.vy + s.vz * s.vz + 4 * (s.x2 - s.x1)
def momentumOf (i : Fin 2) (s : Sys) (j : Fin 3) : Rat := 2 * vel i s j
def angMomOf (i : Fin 2) (s : Sys) (j : Fin 3) : Rat := 2 * cross (pos i s) (vel i s) j

def kit : Conserved ratScalars where
  Sys := Sys
  evolve := evolve
  energyOf := energyOf
  momentumOf := momentumOf
  angMomOf := angMomOf

/-! ### Gravity -/

/-- Newton's constant, 6.67430 × 10⁻¹¹ m³/(kg·s²) (CODATA 2018); the model works in SI units. -/
def G : Rat := 667430 / 10000000000000000

/-- A test body: what it is made of, and its mass (weight and inertia alike). -/
structure Body where
  makeup : String
  m : Rat
  pos : 0 < m

/-- A start: the attracting mass and the distance to it. -/
structure Start where
  M : Rat
  r : Rat

/-- The law of universal gravitation. -/
def pull (m₁ m₂ r : Rat) : Rat := G * m₁ * m₂ / (r * r)

/-- The second law: acceleration is the pull on the body divided by its mass. -/
def accel (b : Body) (s : Start) : Rat := pull s.M b.m s.r / b.m

def grav : Gravity ratScalars where
  Body := Body
  Start := Start
  accel := accel
  pull := pull
  Place := Rat
  potential := fun h => h
  clockRate := fun _ => (1 : Rat)
  waveSpeed := (0 : Rat)
  Mode := Empty
  madd := fun a _ => a
  msmul := fun _ a => a
  turnMode := fun _ _ a => a

/-- Only the evolution step is handed over for time and information (T4): one unit of time of the motion above.
No coarse cells are given, so T2 is not claimed, and Newton gives no heat for erasing a bit. -/
def thermo : Thermo ratScalars where
  Micro := Sys
  step := evolve 1
  micros := []
  cell := fun _ => 0
  startCell := 0
  eraseHeat := fun _ => (0 : Rat)

def model : Model := { conserved := some kit, grav := some grav, thermo := some thermo }

/-! ### The proofs -/

/-- Both bodies at rest at the origin: no energy, no momentum. -/
def rest : Sys := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The first moving at 1 along x and the second at rest, both a unit off the x-axis. -/
def sample : Sys := ⟨0, 0, 1, 0, 1, 0, 0, 0⟩

theorem energy_eq (s : Sys) : kit.energy s =
    (s.v1 * s.v1 + s.vy * s.vy + s.vz * s.vz + (s.v2 * s.v2 + s.vy * s.vy + s.vz * s.vz + 4 * (s.x2 - s.x1)) : Rat) :=
  rfl
theorem energy0 (s : Sys) : kit.energyOf 0 s = (s.v1 * s.v1 + s.vy * s.vy + s.vz * s.vz : Rat) := rfl

theorem momentum_eq (s : Sys) (j : Fin 3) : kit.momentum s j = (2 * vel 0 s j + 2 * vel 1 s j : Rat) := rfl
theorem angMom_eq (s : Sys) (j : Fin 3) :
    kit.angMom s j = (2 * cross (pos 0 s) (vel 0 s) j + 2 * cross (pos 1 s) (vel 1 s) j : Rat) := rfl

theorem fin3 (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  rcases j with ⟨_ | _ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact absurd h (by omega)

theorem evolve_zero (s : Sys) : evolve 0 s = s := by
  cases s; simp only [evolve]; congr 1 <;> grind

/-- The evolution is a flow, for every pair of times. -/
theorem evolve_add (a b : Rat) (s : Sys) : evolve (a + b) s = evolve a (evolve b s) := by
  cases s; simp only [evolve]; congr 1 <;> grind

theorem flow : kit.flow := ⟨evolve_zero, fun a b s _ _ => evolve_add a b s⟩

theorem keeps_energy (t : Rat) (s : Sys) : kit.energy (evolve t s) = kit.energy s := by
  rw [energy_eq, energy_eq]; simp only [evolve]; grind

theorem keeps_momentum (t : Rat) (s : Sys) (j : Fin 3) : kit.momentum (evolve t s) j = kit.momentum s j := by
  rw [momentum_eq, momentum_eq]
  rcases fin3 j with rfl | rfl | rfl <;> simp [vel, evolve] <;> grind

/-- The total angular momentum stays: the force on each body is along the line joining them. -/
theorem keeps_angMom (t : Rat) (s : Sys) (j : Fin 3) : kit.angMom (evolve t s) j = kit.angMom s j := by
  rw [angMom_eq, angMom_eq]
  rcases fin3 j with rfl | rfl | rfl <;> simp [cross, pos, vel, evolve] <;> grind

theorem trades_energy : kit.energyOf 0 (evolve 1 sample) ≠ kit.energyOf 0 sample := by
  rw [energy0, energy0]; simp only [evolve, sample]; grind

theorem trades_momentum : kit.momentumOf 0 (evolve 1 sample) 0 ≠ kit.momentumOf 0 sample 0 := by
  show 2 * vel 0 (evolve 1 sample) 0 ≠ 2 * vel 0 sample 0
  simp [vel, evolve, sample]; grind

/-- The first body's angular momentum about the z-axis is −2·y·v₁, and its speed along x changes. -/
theorem trades_angMom : kit.angMomOf 0 (evolve 1 sample) 2 ≠ kit.angMomOf 0 sample 2 := by
  show 2 * cross (pos 0 (evolve 1 sample)) (vel 0 (evolve 1 sample)) 2 ≠ 2 * cross (pos 0 sample) (vel 0 sample) 2
  simp [cross, pos, vel, evolve, sample]; grind

/-- The moving pair carries energy; the pair at rest carries none. -/
theorem differs_energy : kit.energy sample ≠ kit.energy rest := by
  rw [energy_eq, energy_eq]; simp only [sample, rest]; grind

theorem differs_momentum : kit.momentum sample 0 ≠ kit.momentum rest 0 := by
  rw [momentum_eq, momentum_eq]; simp [vel, sample, rest]; grind

theorem differs_angMom : kit.angMom sample 2 ≠ kit.angMom rest 2 := by
  rw [angMom_eq, angMom_eq]; simp [cross, pos, vel, sample, rest]; grind

/-- C1: the evolution is a flow; the total energy (kinetic plus potential) stays, it differs between states,
and the first body's kinetic energy changes as the force acts. -/
theorem c1 : Statement .C1 model :=
  ⟨flow, fun t s => keeps_energy t s, ⟨sample, rest, differs_energy⟩, ⟨(1:Rat), sample, trades_energy⟩⟩

/-- C2: the evolution is a flow; the total momentum stays (the two forces are equal and opposite), it differs
between states, and the first body's momentum changes. -/
theorem c2 : Statement .C2 model :=
  ⟨flow, fun t s j => keeps_momentum t s j, ⟨sample, rest, 0, differs_momentum⟩, ⟨(1:Rat), sample, 0, trades_momentum⟩⟩

/-- C3: the evolution is a flow; the total angular momentum about the origin stays (the forces are equal, opposite
and along the line joining the bodies), it differs between states, and the first body's changes. -/
theorem c3 : Statement .C3 model :=
  ⟨flow, fun t s j => keeps_angMom t s j, ⟨sample, rest, 2, differs_angMom⟩, ⟨(1:Rat), sample, 2, trades_angMom⟩⟩

/-- T4: one unit of time of the motion is undone exactly by running it for −1 (the flow holds for every time),
and the step moves the sample. -/
theorem t4 : Statement .T4 model := by
  show Goals.T4 thermo
  refine ⟨⟨sample, ?_⟩, evolve (-1), fun (x : Sys) => ⟨?_, ?_⟩⟩
  · intro e
    have := congrArg Sys.v1 e
    simp [thermo, evolve, sample] at this
    grind
  · show evolve (-1) (evolve 1 x) = x
    rw [← evolve_add, show (-1 : Rat) + 1 = 0 by grind, evolve_zero]
  · show evolve 1 (evolve (-1) x) = x
    rw [← evolve_add, show (1 : Rat) + -1 = 0 by grind, evolve_zero]

theorem G_pos : (0 : Rat) < G := by decide +kernel

theorem sq_nn' (r : Rat) : 0 ≤ r * r := by
  rcases Rat.le_total (a := 0) (b := r) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -r by grind) (show 0 ≤ -r by grind); grind

/-- The mass cancels: every body's acceleration is G·M/r², whatever it is made of. -/
theorem accel_eq (b : Body) (s : Start) : accel b s = G * s.M / (s.r * s.r) := by
  have hm : b.m ≠ 0 := by have := b.pos; grind
  unfold accel pull
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  have : b.m * b.m⁻¹ = 1 := Rat.mul_inv_cancel _ hm
  grind

def gold : Body := ⟨"gold", 1, by decide⟩
def wood : Body := ⟨"wood", 2, by decide⟩

/-- G1: bodies of different makeup exist, a body a unit from a unit mass falls, and from any start any two bodies'
accelerations are exactly equal, so inside the measured window. -/
theorem g1 : Statement .G1 model := by
  show Goals.G1 grav
  refine ⟨⟨gold, wood, ?_⟩, ⟨gold, ⟨1, 1⟩, ?_⟩, fun (b₁ b₂ : Body) (s : Start) => ?_⟩
  · intro e; have := congrArg Body.makeup e; simp [gold, wood] at this
  · show accel gold ⟨1, 1⟩ ≠ 0
    rw [accel_eq]; have := G_pos; grind
  · show (accel b₁ s - accel b₂ s) * (accel b₁ s - accel b₂ s) * ratOfInt (10^30) ≤ 49 * (accel b₁ s * accel b₁ s)
    rw [accel_eq, accel_eq]
    have := sq_nn' (G * s.M / (s.r * s.r))
    grind

/-- G2: on distances from 1 m to 10¹⁵ m and masses between r² and 1000·r² (any accelerations of a factor 1000),
the pull times r² is exactly G·m₁m₂, so inside the window. -/
theorem g2 : Statement .G2 model := by
  show Goals.G2 grav
  refine ⟨G, 1, 1000, 1, ratOfInt (10^15), G_pos, by grind, by grind, by grind, ratLe _ _ (by decide +kernel),
    fun (m₁ m₂ r : Rat) hr _ h1 _ h2 _ => ?_⟩
  have hr1 : (1 : Rat) ≤ r := hr
  have h1' : 1 * r * r ≤ m₁ := h1
  have h2' : 1 * r * r ≤ m₂ := h2
  have hr0 : r ≠ 0 := fun e => absurd (e ▸ hr1) (by decide)
  have hrr : r * r ≠ 0 := fun h => by rcases Rat.mul_eq_zero.mp h with h | h <;> exact hr0 h
  show Near (sc := ratScalars) (pull m₁ m₂ r * (r * r) : Rat) (G * m₁ * m₂ : Rat) (G * m₁ * m₂ / 100 : Rat)
  have e : pull m₁ m₂ r * (r * r) = G * m₁ * m₂ := Rat.div_mul_cancel hrr
  rw [e]
  have hp : (0:Rat) < 1 * r * r := Rat.mul_pos (Rat.mul_pos (by decide) (by grind)) (by grind)
  have hm1 : 0 < m₁ := by grind
  have hm2 : 0 < m₂ := by grind
  have : 0 ≤ G * m₁ * m₂ / 100 := by
    have := Rat.mul_pos (Rat.mul_pos G_pos hm1) hm2
    have : (0:Rat) ≤ G * m₁ * m₂ * (1/100) := Rat.le_of_lt (Rat.mul_pos this (by decide +kernel))
    rw [Rat.div_def]; grind
  exact ⟨show G * m₁ * m₂ - G * m₁ * m₂ ≤ G * m₁ * m₂ / 100 by grind,
    show G * m₁ * m₂ - G * m₁ * m₂ ≤ G * m₁ * m₂ / 100 by grind⟩

end NewtonPieces

def newton : Theory := {
  name := "Newton's mechanics and gravity (1687)",
  domains := [.gravity, .motion],
  about := "Newton's three laws of motion and universal gravitation, in absolute space and time, as in the Principia (1687). It gets falling, orbits and the conservation laws right, and predicts something else for light bending, Mercury, clocks, top speed and anything quantum. Sources: Newton, Principia (1687); Soldner (1801) on light bending; Le Verrier (1859) on Mercury; Will, Living Reviews in Relativity (2014).",
  model := NewtonPieces.model,
  met := [⟨.C1, NewtonPieces.c1⟩, ⟨.C2, NewtonPieces.c2⟩, ⟨.C3, NewtonPieces.c3⟩, ⟨.G1, NewtonPieces.g1⟩,
    ⟨.G2, NewtonPieces.g2⟩, ⟨.T4, NewtonPieces.t4⟩],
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
  { id := "G1", evidence := .proved, proofs := [``NewtonPieces.g1, ``NewtonPieces.accel_eq],
    note := "A body's acceleration is the pull G·M·m/r² on it divided by its mass (the second law), and one mass serves as both weight and inertia, so the mass cancels and every body falls at G·M/r² whatever it is made of; proved in Lean, exactly. That one mass does both jobs is Newton's postulate, which he tested with pendulums of nine materials (Principia, Book III, Prop. 6); the theory does not explain it.",
    origin := "Newton, Principia (1687), Book III, Prop. 6" },
  { id := "G2", evidence := .proved, proofs := [``NewtonPieces.g2],
    note := "The law of universal gravitation, G·m₁m₂/r² with G = 6.67430 × 10⁻¹¹ m³/(kg·s²) in SI units: the pull times r² is exactly G·m₁m₂ at every distance, so it holds over the band the goal asks (1 m to 10¹⁵ m here). The inverse square is Newton's law itself, not derived from anything deeper; Newton got it from Kepler's third law and the Moon's fall.",
    origin := "Newton, Principia (1687), Book III; CODATA 2018 for G" },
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
  { id := "T4", evidence := .proved, proofs := [``NewtonPieces.t4, ``NewtonPieces.evolve_add],
    note := "Motion under Newton's laws is a flow for every time, forward or back, so a step of one unit of time is undone exactly by a step of −1, and the step moves a body. Proved for the same two bodies as C1 to C3.",
    origin := "Newton, Principia (1687); Goldstein, Classical Mechanics (1980)" },
  { id := "T5", evidence := .notYet,
    note := "Says nothing about heat. Classical statistical mechanics built on it gives 3R = 24.94 J/(mol·K), four times too much." },
  { id := "C1", evidence := .proved, proofs := [``NewtonPieces.c1],
    note := "Energy is conserved for conservative forces (stated later, from Newton's laws). Proved for two bodies pushed apart by a constant force along the line joining them, drifting sideways together: the evolution is a real flow, kinetic plus potential energy stays the same, and the first body's kinetic energy changes." },
  { id := "C2", evidence := .proved, proofs := [``NewtonPieces.c2],
    note := "From the third law. Proved for the same two bodies, with the force equal and opposite on the two: the total momentum stays the same in all three directions while each body's changes." },
  { id := "C3", evidence := .proved, proofs := [``NewtonPieces.c3, ``NewtonPieces.keeps_angMom],
    note := "From central forces: the third law in its strong form (equal, opposite and along the line joining the bodies). Proved for the same two bodies, a unit off the axis: each body's angular momentum r × p about the origin changes as the force acts, the total does not. The bodies are kept on one line along x (they share their sideways motion), so the force's direction never turns; a general orbit, such as Kepler's, needs functions the rationals lack.",
    origin := "Newton, Principia (1687), Book I, Prop. 1; Euler (1775) for the general law; Goldstein, Classical Mechanics (1980)" },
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
