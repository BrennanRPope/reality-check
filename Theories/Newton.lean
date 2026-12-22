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
G2 (Dec 6, 2026): two bodies that collide through a short-range central push, and the law of universal gravitation with one mass
for weight and inertia. The rest stay ruled out, partly derived or not yet.

Domains: gravity, and spacetime and motion. That is what the Principia claims: how bodies move and how they
attract. It says nothing about light as a wave, atoms, particles, heat or the universe as a whole, so those
targets are shown as outside its domain and count neither for nor against it. Its wrong answers inside its own
domains (light bending, Mercury, clocks, the top speed) still count as ruled out.
-/

namespace Theories

open RealityCheck RealityCheck.Constructive

/-! ## Newton's own pieces

**Motion (C1 to C3, T4).** Two bodies of mass 2 come together along x, push each other apart with a force of 4
while they are closer than 1, and fly apart (tightened Dec 6, 2026, Brennan: "Tighten them"). The push is equal and
opposite and acts along the line joining them (Newton's third law, in its strong form). They share their sideways
position and velocity, so the collision is head on. Before and after the push each body moves in a straight line,
as it would alone (the first law); during it the separation follows a parabola (the second law). The potential
energy 4·(1 − separation) is worked out from the force, and kinetic plus potential energy is the same in every
phase. Everything is a polynomial in the time, so the rationals are enough. The evolution is a real flow, so
running it for −1 undoes running it for 1, collision and all.

**Gravity (G1, G2).** The pull between masses m₁ and m₂ a distance r apart is G·m₁m₂/r², and a body's acceleration
is the pull on it divided by its mass (the second law), with one mass serving as both the weight and the inertia
(Newton's postulate, which he tested with pendulums of gold, silver, lead, glass, sand, salt, wood, water and
wheat). Time is absolute, so every clock runs at rate 1; gravity acts at once, so it has no waves.

Handed over here, not in a shared kit. -/

namespace NewtonPieces

/-- The state: two bodies of mass 2 on a line, given by how they come in, and the time now. The centre of mass moves
at V (and sits at 0 at time 0); the second body's velocity less the first's is w < 0 (they approach), and their
separation reaches 1, where the push starts, at time T. Both drift sideways together from (y, z) at time 0 with
velocity (vy, vz). w² < 8 keeps them from reaching each other: the push stops them first. -/
structure Sys where
  V : Fraction
  w : Fraction
  T : Fraction
  y : Fraction
  z : Fraction
  vy : Fraction
  vz : Fraction
  τ : Fraction
  approach : w < 0

/-- The time since the push could start. -/
def Sys.s (x : Sys) : Fraction := x.τ - x.T

/-- The push acts now: the separation is under 1. -/
def Sys.pushing (x : Sys) : Prop := 0 < x.s ∧ x.s < -x.w / 2

instance (x : Sys) : Decidable x.pushing := inferInstanceAs (Decidable (_ ∧ _))

/-- The separation and its rate of change, by Newton's second law with a push of 4 on each body while they are
closer than 1 (so the separation's acceleration is 4): free before, a parabola during, free after with the rate
reversed. -/
def Sys.sep (x : Sys) : Fraction :=
  if x.s ≤ 0 then 1 + x.w * x.s
  else if x.s < -x.w / 2 then 1 + x.w * x.s + 2 * x.s * x.s
  else 1 - x.w * (x.s + x.w / 2)
def Sys.rate (x : Sys) : Fraction :=
  if x.s ≤ 0 then x.w
  else if x.s < -x.w / 2 then x.w + 4 * x.s
  else -x.w

def evolve (t : Fraction) (x : Sys) : Sys := { x with τ := x.τ + t }

/-- One body on its own: where it is and how fast it moves, in three directions. -/
structure Part where
  x : Fraction
  y : Fraction
  z : Fraction
  vx : Fraction
  vy : Fraction
  vz : Fraction

-- Compared number by number, so that `decide` works whatever pairs the fractions are written as.
instance : DecidableEq Part := fun p q =>
  if h : p.x = q.x ∧ p.y = q.y ∧ p.z = q.z ∧ p.vx = q.vx ∧ p.vy = q.vy ∧ p.vz = q.vz then
    isTrue (by cases p; cases q; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; congr)
  else isFalse fun e => h (by subst e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Body 0 sits half the separation behind the centre of mass, body 1 half ahead. -/
def part (i : Fin 2) (x : Sys) : Part :=
  let sg : Fraction := if i = 0 then -1 else 1
  ⟨x.V * x.τ + sg * x.sep / 2, x.y + x.vy * x.τ, x.z + x.vz * x.τ, x.V + sg * x.rate / 2, x.vy, x.vz⟩

/-- A body alone moves in a straight line at its own velocity (the first law). -/
def alone (t : Fraction) (p : Part) : Part := ⟨p.x + p.vx * t, p.y + p.vy * t, p.z + p.vz * t, p.vx, p.vy, p.vz⟩

/-- The cross product. -/
def cross (a b : Fin 3 → Fraction) : Fin 3 → Fraction := fun j =>
  if j = 0 then a 1 * b 2 - a 2 * b 1 else if j = 1 then a 2 * b 0 - a 0 * b 2 else a 0 * b 1 - a 1 * b 0

def Part.pos (p : Part) : Fin 3 → Fraction := fun j => if j = 0 then p.x else if j = 1 then p.y else p.z
def Part.vel (p : Part) : Fin 3 → Fraction := fun j => if j = 0 then p.vx else if j = 1 then p.vy else p.vz

/-- What a body of mass 2 carries: kinetic energy ½·2·v², momentum 2v and angular momentum r × 2v about the
origin. While the push acts the pair holds potential energy 4·(1 − separation). -/
def Part.energy (p : Part) : Fraction := p.vx * p.vx + p.vy * p.vy + p.vz * p.vz
def Part.mom (p : Part) (j : Fin 3) : Fraction := 2 * p.vel j
def Part.angMom (p : Part) (j : Fin 3) : Fraction := 2 * cross p.pos p.vel j
def Sys.held (x : Sys) : Fraction := if x.pushing then 4 * (1 - x.sep) else 0

def kit : Conserved fractionScalars where
  Sys := Sys
  evolve := evolve
  Part := Part
  part := part
  alone := alone
  energyOf := Part.energy
  momentumOf := Part.mom
  angMomOf := Part.angMom
  between := Sys.held

/-! ### Gravity -/

/-- Newton's constant, 6.67430 × 10⁻¹¹ m³/(kg·s²) (CODATA 2018); the model works in SI units. -/
def G : Fraction := 667430 / 10000000000000000

/-- A test body: what it is made of, and its mass (weight and inertia alike). -/
structure Body where
  makeup : String
  m : Fraction
  pos : 0 < m

/-- A start: the attracting mass and the distance to it. -/
structure Start where
  M : Fraction
  r : Fraction

/-- The law of universal gravitation. -/
def pull (m₁ m₂ r : Fraction) : Fraction := G * m₁ * m₂ / (r * r)

/-- The second law: acceleration is the pull on the body divided by its mass. -/
def accel (b : Body) (s : Start) : Fraction := pull s.M b.m s.r / b.m

def grav : Gravity fractionScalars where
  Body := Body
  Start := Start
  accel := accel
  pull := fun m₁ m₂ r _ => pull m₁ m₂ r
  Place := Fraction
  potential := fun h => h
  clockRate := fun _ => (1 : Fraction)
  waveSpeed := (0 : Fraction)
  Mode := Empty
  madd := fun a _ => a
  msmul := fun _ a => a
  turnMode := fun _ _ a => a

/-- Two pairs coming in at the same speed, one reaching the push at time 1/2 and one at time 5. -/
def early : Sys := ⟨1, -1, 1 / 2, 1, 0, 0, 0, 0, by decide⟩
def late : Sys := ⟨1, -1, 5, 1, 0, 0, 0, 0, by decide⟩

/-- Time and information (T4): one unit of time of the motion above. The coarse cell is whether the pair has
reached the push yet, and the start is two pairs that haven't: after a unit of time one has and one hasn't. Newton
gives no heat for erasing a bit. -/
def thermo : Thermo fractionScalars where
  Micro := Sys
  step := evolve 1
  micros := [early, late]
  cell := fun x => if x.T < x.τ then 1 else 0
  startCell := 0
  eraseHeat := fun _ => (0 : Fraction)

def model : Model := { conserved := some kit, grav := some grav, thermo := some thermo }

/-! ### The proofs -/

theorem evolve_zero (x : Sys) : evolve 0 x = x := by
  cases x; simp only [evolve, Sys.mk.injEq]; constructive_arith

theorem evolve_add (a b : Fraction) (x : Sys) : evolve (a + b) x = evolve a (evolve b x) := by
  cases x; simp only [evolve, Sys.mk.injEq]; constructive_arith

theorem flow : kit.flow := ⟨evolve_zero, fun a b x _ _ => evolve_add a b x⟩

theorem alone_zero (p : Part) : alone 0 p = p := by
  cases p; simp only [alone, Part.mk.injEq]; constructive_arith

theorem alone_add (a b : Fraction) (p : Part) : alone (a + b) p = alone a (alone b p) := by
  cases p; simp only [alone, Part.mk.injEq]; constructive_arith

/-- The sideways drift, the incoming motion and the push all stay as they were; only the time moves on. -/
theorem evolve_V (t : Fraction) (x : Sys) : (evolve t x).V = x.V := rfl
theorem evolve_w (t : Fraction) (x : Sys) : (evolve t x).w = x.w := rfl

/-- The separation's kinetic part plus the push's potential energy is what it was coming in: (rate²)/2 + push = w²/2. -/
theorem rel_energy (x : Sys) : x.rate * x.rate / 2 + (if x.pushing then 4 * (1 - x.sep) else 0) = x.w * x.w / 2 := by
  unfold Sys.rate Sys.sep Sys.pushing
  by_cases h1 : x.s ≤ 0
  · have hn : ¬ (0 < x.s ∧ x.s < -x.w / 2) := fun h => absurd h.1 (by constructive_arith)
    simp only [h1, ite_true, hn, ite_false]; rw [OrderedFieldFacts.div_def]; constructive_arith
  · by_cases h2 : x.s < -x.w / 2
    · have hp : 0 < x.s ∧ x.s < -x.w / 2 := ⟨by constructive_arith, h2⟩
      simp only [h1, h2, ite_false, ite_true, hp, and_self]; constructive_arith
    · simp only [h1, h2, ite_false, and_false]; constructive_arith

theorem energy_eq (x : Sys) : (part 0 x).energy + (part 1 x).energy + x.held
    = 2 * (x.V * x.V) + x.w * x.w / 2 + 2 * (x.vy * x.vy + x.vz * x.vz) := by
  have h := rel_energy x
  show (x.V + -1 * x.rate / 2) * (x.V + -1 * x.rate / 2) + x.vy * x.vy + x.vz * x.vz
      + ((x.V + 1 * x.rate / 2) * (x.V + 1 * x.rate / 2) + x.vy * x.vy + x.vz * x.vz)
      + (if x.pushing then 4 * (1 - x.sep) else 0) = _
  generalize (if x.pushing then 4 * (1 - x.sep) else 0) = P at h ⊢
  generalize x.rate = u at h ⊢
  rw [OrderedFieldFacts.div_def] at h ⊢; rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_arith

theorem fin3 (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  match j with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

/-- The total momentum and angular momentum don't depend on the separation: the two bodies sit symmetrically about
the centre of mass and move symmetrically about its velocity. -/
theorem momentum_eq (x : Sys) (j : Fin 3) : (part 0 x).mom j + (part 1 x).mom j =
    (if j = 0 then 4 * x.V else if j = 1 then 4 * x.vy else 4 * x.vz) := by
  unfold Part.mom part Part.vel
  rcases fin3 j with h | h | h <;> subst h <;> simp <;> constructive_arith

theorem angMom_eq (x : Sys) (j : Fin 3) : (part 0 x).angMom j + (part 1 x).angMom j =
    (if j = 0 then 4 * (x.y * x.vz - x.z * x.vy) else if j = 1 then 4 * (x.z * x.V) else -(4 * (x.y * x.V))) := by
  unfold Part.angMom part Part.vel Part.pos cross
  generalize x.sep = r; generalize x.rate = u
  rcases fin3 j with h | h | h <;> subst h <;> simp <;> constructive_arith

theorem alone_angMom (t : Fraction) (p : Part) (j : Fin 3) : (alone t p).angMom j = p.angMom j := by
  unfold Part.angMom alone Part.vel Part.pos cross
  rcases fin3 j with h | h | h <;> subst h <;> simp <;> constructive_arith

/-- A pair coming in: the centre of mass moving at 1, the first body at 3/2 and the second at 1/2, a unit off the
axis, reaching the push at time 1/2. And one that doesn't move at all, for a different total. -/
def rest : Sys := ⟨0, -1, 1 / 2, 1, 0, 0, 0, 0, by decide⟩

/-- Before they reach the push, each body moves as if alone, and the first one moves. -/
theorem apart : ∀ i, part i (evolve (1 / 4) early) = alone (1 / 4) (part i early) := by decide +kernel
theorem first_moves : alone (1 / 4) (part 0 early) ≠ part 0 early := by decide +kernel

theorem parts : kit.parts :=
  ⟨⟨alone_zero, fun a b p _ _ => alone_add a b p⟩, 1 / 4, early, show (0 : Fraction) ≤ 1 / 4 by decide +kernel,
    apart, first_moves⟩

/-- C1: the motion is a flow; a body alone keeps its kinetic energy; the total (kinetic plus the push's potential
energy) stays; it differs between states; and the first body comes in with 9/4 and leaves with 1/4, with no push
acting before or after. -/
theorem c1 : Statement .C1 model := by
  left
  refine (Agreement.C1_iff (α := Fraction) kit).mpr ⟨flow, parts, fun _ _ => rfl, fun (t : Fraction) (x : Sys) => ?_, ⟨early, rest, ?_⟩, ⟨2, early, ?_, ?_, ?_⟩⟩
  · show (part 0 (evolve t x)).energy + (part 1 (evolve t x)).energy + (evolve t x).held
      = (part 0 x).energy + (part 1 x).energy + x.held
    rw [energy_eq, energy_eq]; rfl
  · show (part 0 early).energy + (part 1 early).energy + early.held
      ≠ (part 0 rest).energy + (part 1 rest).energy + rest.held
    rw [energy_eq, energy_eq]; decide +kernel
  · show early.held = 0; decide +kernel
  · show (evolve 2 early).held = 0; decide +kernel
  · show (part 0 (evolve 2 early)).energy ≠ (part 0 early).energy; decide +kernel

/-- C2: the third law: the push is equal and opposite, so the total momentum stays while the first body's changes. -/
theorem c2 : Statement .C2 model := by
  left
  refine (Agreement.C2_iff (α := Fraction) kit).mpr ⟨flow, parts, fun _ _ _ => rfl, fun (t : Fraction) (x : Sys) (j : Fin 3) => ?_, ⟨early, rest, 0, ?_⟩,
    ⟨2, early, 0, ?_⟩⟩
  · show (part 0 (evolve t x)).mom j + (part 1 (evolve t x)).mom j = (part 0 x).mom j + (part 1 x).mom j
    rw [momentum_eq, momentum_eq]; rfl
  · show (part 0 early).mom 0 + (part 1 early).mom 0 ≠ (part 0 rest).mom 0 + (part 1 rest).mom 0
    rw [momentum_eq, momentum_eq]; decide +kernel
  · show (part 0 (evolve 2 early)).mom 0 ≠ (part 0 early).mom 0; decide +kernel

/-- C3: the push acts along the line joining the bodies (the third law in its strong form), so the total angular
momentum about the origin stays while the first body's changes. -/
theorem c3 : Statement .C3 model := by
  left
  refine (Agreement.C3_iff (α := Fraction) kit).mpr ⟨flow, parts, fun (t : Fraction) p j => alone_angMom t p j, fun (t : Fraction) (x : Sys) (j : Fin 3) => ?_,
    ⟨early, rest, 2, ?_⟩, ⟨2, early, 2, ?_⟩⟩
  · show (part 0 (evolve t x)).angMom j + (part 1 (evolve t x)).angMom j
      = (part 0 x).angMom j + (part 1 x).angMom j
    rw [angMom_eq, angMom_eq]; rfl
  · show (part 0 early).angMom 2 + (part 1 early).angMom 2 ≠ (part 0 rest).angMom 2 + (part 1 rest).angMom 2
    rw [angMom_eq, angMom_eq]; decide +kernel
  · show (part 0 (evolve 2 early)).angMom 2 ≠ (part 0 early).angMom 2; decide +kernel

/-- T4: two pairs that haven't reached the push end a unit of time later in different cells, and running the motion
for −1 undoes a unit of it, push included. -/
theorem t4 : Statement .T4 model := by
  show Goals.T4 thermo
  refine ⟨by decide +kernel, ⟨1, by decide +kernel⟩, evolve (-1), fun (x : Sys) => ⟨?_, ?_⟩⟩
  · show evolve (-1) (evolve 1 x) = x
    rw [← evolve_add, show (-1 : Fraction) + 1 = 0 by constructive_arith, evolve_zero]
  · show evolve 1 (evolve (-1) x) = x
    rw [← evolve_add, show (1 : Fraction) + -1 = 0 by constructive_arith, evolve_zero]

theorem G_pos : (0 : Fraction) < G := by decide +kernel

theorem OrderedFieldFacts.mul_self_nonneg (r : Fraction) : 0 ≤ r * r := by
  rcases OrderedFieldFacts.le_total (a := 0) (b := r) with h | h
  · exact OrderedFieldFacts.mul_nonneg h h
  · have := OrderedFieldFacts.mul_nonneg (show 0 ≤ -r by constructive_arith) (show 0 ≤ -r by constructive_arith); constructive_arith

/-- The mass cancels: every body's acceleration is G·M/r², whatever it is made of. -/
theorem accel_eq (b : Body) (s : Start) : accel b s = G * s.M / (s.r * s.r) := by
  have hm : b.m ≠ 0 := by have := b.pos; constructive_arith
  unfold accel pull
  rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]
  have : b.m * b.m⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ hm
  constructive_arith

def gold : Body := ⟨"gold", 1, by decide⟩
def wood : Body := ⟨"wood", 2, by decide⟩

/-- G1: bodies of different makeup exist, a body a unit from a unit mass falls, and from any start any two bodies'
accelerations are exactly equal, so inside the measured window. -/
theorem g1 : Statement .G1 model := by
  refine (Agreement.G1_iff (α := Fraction) grav).mpr ⟨⟨gold, wood, ?_⟩, ⟨gold, ⟨1, 1⟩, ?_⟩, fun (b₁ b₂ : Body) (s : Start) => ?_⟩
  · intro e; have := congrArg Body.makeup e; exact absurd this (by decide)
  · show accel gold ⟨1, 1⟩ ≠ 0
    rw [accel_eq]; have := G_pos; constructive_arith
  · show (accel b₁ s - accel b₂ s) * (accel b₁ s - accel b₂ s) * fracOfInt (10^30) ≤ 49 * (accel b₁ s * accel b₁ s)
    rw [accel_eq, accel_eq]
    have := OrderedFieldFacts.mul_self_nonneg (G * s.M / (s.r * s.r))
    constructive_arith

/-- G2: on distances from 1 m to 10¹⁵ m and masses between r² and 1000·r² (any accelerations of a factor 1000),
the pull times r² is exactly G·m₁m₂, so inside the window. -/
theorem g2 : Statement .G2 model := by
  refine (Agreement.G2_iff (α := Fraction) grav).mpr ⟨G, 1, 1000, 1, fracOfInt (10^15), G_pos, by constructive_arith, by constructive_arith, by constructive_arith, fracLe _ _ (by decide +kernel),
    fun (m₁ m₂ r : Fraction) _ hr _ h1 _ h2 _ => ?_⟩
  have hr1 : (1 : Fraction) ≤ r := hr
  have h1' : 1 * r * r ≤ m₁ := h1
  have h2' : 1 * r * r ≤ m₂ := h2
  have hr0 : r ≠ 0 := fun e => absurd (e ▸ hr1) (by decide)
  have hrr : r * r ≠ 0 := fun h => by rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h with h | h <;> exact hr0 h
  show Near (sc := fractionScalars) (pull m₁ m₂ r * (r * r) : Fraction) (G * m₁ * m₂ : Fraction) (G * m₁ * m₂ / 100 : Fraction)
  have e : pull m₁ m₂ r * (r * r) = G * m₁ * m₂ := OrderedFieldFacts.div_mul_cancel hrr
  rw [e]
  have hp : (0:Fraction) < 1 * r * r := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos (by decide) (by constructive_arith)) (by constructive_arith)
  have hm1 : 0 < m₁ := by constructive_arith
  have hm2 : 0 < m₂ := by constructive_arith
  have : 0 ≤ G * m₁ * m₂ / 100 := by
    have := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos G_pos hm1) hm2
    have : (0:Fraction) ≤ G * m₁ * m₂ * (1/100) := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos this (by decide +kernel))
    rw [OrderedFieldFacts.div_def]; constructive_arith
  exact ⟨show G * m₁ * m₂ - G * m₁ * m₂ ≤ G * m₁ * m₂ / 100 by constructive_arith,
    show G * m₁ * m₂ - G * m₁ * m₂ ≤ G * m₁ * m₂ / 100 by constructive_arith⟩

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
    built := "every body's acceleration is the pull G·M·m/r² over its mass, from Newton's second law and his law of gravitation, the theory's starting postulates; the mass cancels in Lean",
    note := "A body's acceleration is the pull G·M·m/r² on it divided by its mass (the second law), and one mass serves as both weight and inertia, so the mass cancels and every body falls at G·M/r² whatever it is made of; proved in Lean, exactly. That one mass does both jobs is Newton's postulate, which he tested with pendulums of nine materials (Principia, Book III, Prop. 6); the theory does not explain it.",
    origin := "Newton, Principia (1687), Book III, Prop. 6" },
  { id := "G2", evidence := .proved, proofs := [``NewtonPieces.g2],
    built := "the pull is Newton's law of gravitation, one of the theory's starting postulates, used as stated; nothing deeper builds the inverse square",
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
    note := "Motion under Newton's laws runs backward as well as forward: an echo. Two pairs of bodies that haven't met yet are a unit of time later in different cells (one pair has met and one hasn't), and running the motion for −1 undoes the unit exactly, collision and all. Proved for the same two bodies as C1 to C3.",
    origin := "Newton, Principia (1687); Loschmidt (1876) for the reversal argument; Goldstein, Classical Mechanics (1980)" },
  { id := "T5", evidence := .notYet,
    note := "Says nothing about heat. Classical statistical mechanics built on it gives 3R = 24.94 J/(mol·K), four times too much." },
  { id := "C1", evidence := .proved, proofs := [``NewtonPieces.c1, ``NewtonPieces.rel_energy],
    note := "Energy is conserved for conservative forces, stated after Newton from his laws. Proved for two bodies of mass 2 that come together, push each other apart with a force of 4 while they are closer than 1, and fly apart: a body alone keeps its kinetic energy, the total (kinetic plus the push's potential energy) stays the same, and the first body comes in with 9/4 and leaves with 1/4, with no push acting before or after. The potential energy is worked out from the force, not put in by hand." },
  { id := "C2", evidence := .proved, proofs := [``NewtonPieces.c2, ``NewtonPieces.momentum_eq],
    note := "From the third law. Proved for the same two bodies: the push is equal and opposite, so the total momentum stays the same in all three directions while the first body's changes in the collision." },
  { id := "C3", evidence := .proved, proofs := [``NewtonPieces.c3, ``NewtonPieces.angMom_eq],
    note := "From central forces: the third law in its strong form (equal, opposite and along the line joining the bodies). Proved for the same two bodies, a unit off the axis: the first body's angular momentum about the origin changes in the collision and the total does not. The bodies collide head on (they share their sideways motion), so the push's direction never turns; a general orbit, such as Kepler's, needs functions the rationals lack.",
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
