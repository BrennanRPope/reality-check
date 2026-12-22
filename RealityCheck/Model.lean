import RealityCheck.Fraction
import RealityCheck.Numbers

/-!
# Reality Check: what a theory hands over

A target can only be proved about something. So a theory hands over its **pieces**: its numbers, its rule for
adding speeds, its particle kinds, its states and probabilities, its entropy, its expansion, and so on. Each
target's goal (in `RealityCheck/Goals.lean`) is a Lean statement about these pieces, and a theory meets a target by
proving that statement for its own pieces.

The pieces come in kits. A theory fills in only the kits it has; a kit it leaves out is `none`, and every goal that
needs it is `False`, so it can't be met by accident. Kits hold data only, never claims: every claim lives in a goal.

All the goals are about **one** model per theory, so a piece several goals read has to pass all of them. That ties
the goals together less than it sounds: many pieces are read by one goal only, and a toy piece can pass that goal.
Those goals are marked weak (`Target.weak`), and a proof of one counts only when the answer says where its pieces
are built (`Answer.built`; review of Dec 8, 2026).

What Lean can't check: that the pieces a theory hands over really are its own (its real velocity rule, its real
particle list). Readers judge that from the theory's definitions, as with any formal statement of a physical theory.

Core Lean only. Core Lean has no real numbers, so a theory picks its own number system (`Scalars`), which only has to
meet `ConstructiveOrderedField` (`RealityCheck/Numbers.lean`): the fractions (`fractionScalars`, the default, proved
without choice), the constructive reals (`constructiveRealScalars`, `RealityCheck/ConstructiveReal.lean`, without choice
too), core Lean's `Rat` (`ratScalars`, whose own proofs use choice), or Mathlib's reals from the calculus layer
(`RealityCheckCalculus.Reals`). A model on Mathlib's reals goes through the run as `Model.runPart` says.

**A piece that takes a number and grows without limit somewhere says where it applies.** A force at distance r, the
photons in a mode, the state a measurement leaves: each divides by something that can be zero, so it is handed over
together with the proof that it isn't (`0 < r`, `Apart (prob o r s) 0`). On the fractions a theory can simply leave the
proof unused. On constructive reals nothing else is possible, since no rule can say of every number whether it is zero.
-/

namespace RealityCheck

/-- The theory's numbers: a constructive ordered field (`ConstructiveOrderedField`), which every ordered field with a
decided order is. The fractions (`fractionScalars`) are the default. -/
structure Scalars where
  S : Type
  [ring : Lean.Grind.CommRing S]
  [le : LE S]
  [lt : LT S]
  [order : ConstructiveOrderedField S]

attribute [instance] Scalars.ring Scalars.le Scalars.lt Scalars.order

/-- An ordered field with a decided order, as a theory's numbers. -/
abbrev fieldScalars (α : Type) [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
    [DecidableLE α] : Scalars := { S := α }

/-- The fractions, the default number system: built without choice (`RealityCheck/Fraction.lean`). -/
abbrev fractionScalars : Scalars := { S := Fraction }

/-- Core Lean's rationals. They are the same numbers, but core Lean's own proofs about them use choice, so a proof on
them can be met and is never choice-free. -/
abbrev ratScalars : Scalars := { S := Rat }

section Helpers
variable {sc : Scalars}

/-- A whole number as one of the theory's numbers. -/
def ofInt (n : Int) : sc.S := @Int.cast sc.S Lean.Grind.Ring.intCast n

/-- `x` is within `tol` of `y`. -/
def Near (x y tol : sc.S) : Prop := x - y ≤ tol ∧ y - x ≤ tol

/-- `x` is within an `n`-th of `tol` of `y`, said without dividing: `n` times the difference is at most `tol`. -/
def NearPart (n : Int) (x y tol : sc.S) : Prop := ofInt n * (x - y) ≤ tol ∧ ofInt n * (y - x) ≤ tol

open Constructive ConstructiveOrderedField in
/-- A number is within any tolerance that isn't negative of itself: how an exact answer meets a measured window. -/
theorem Near.of_eq {x y tol : sc.S} (e : x = y) (h : 0 ≤ tol) : Near x y tol := by
  subst e
  have z : x - x = 0 := by constructive_ring
  exact ⟨by rw [z]; exact h, by rw [z]; exact h⟩

open Constructive ConstructiveOrderedField in
theorem NearPart.of_eq {n : Int} {x y tol : sc.S} (e : x = y) (h : 0 ≤ tol) : NearPart n x y tol := by
  subst e
  have z : (ofInt n : sc.S) * (x - x) = 0 := by constructive_ring
  exact ⟨by rw [z]; exact h, by rw [z]; exact h⟩

end Helpers

/-- The constants the goals refer to, in the theory's own units: the speed of light, Planck's reduced constant,
Boltzmann's constant, and the length of a year in the theory's unit of time (M1's lifetime bound is in years). -/
structure Constants (sc : Scalars) where
  c : sc.S
  hbar : sc.S
  kB : sc.S
  year : sc.S

/-- Motion, the speed limit and spacetime (L1 to L5). Speeds and distances are handed over **squared**: in three
space directions a speed is a square root, and the default numbers are the rationals. -/
structure Kinematics (sc : Scalars) where
  /-- Velocities, how two compose (the velocity of a body seen from a frame moving with the first), and the
  square of a velocity's speed. -/
  Vel : Type
  add : Vel → Vel → Vel
  speedSq : Vel → sc.S
  /-- Displacements between events, with vector operations, the time part and the squared space part in a
  chosen frame, and the spacetime interval. -/
  Disp : Type
  dadd : Disp → Disp → Disp
  smul : sc.S → Disp → Disp
  time : Disp → sc.S
  distSq : Disp → sc.S
  interval : Disp → sc.S
  /-- An event can influence another this displacement away. -/
  influences : Disp → Prop
  /-- How a velocity's boost acts on displacements. -/
  boost : Vel → Disp → Disp
  /-- The rate of a clock moving with this velocity, against a resting one. -/
  clockRate : Vel → sc.S
  /-- The theory's histories, the displacements a history is made of, which histories its rules allow, and how
  a boost acts on a history. -/
  History : Type
  steps : History → List Disp
  allowed : History → Prop
  boostHistory : Vel → History → History

/-- Gravity (G1, G2, G5, G6). Bodies are small, uncharged and not spinning. -/
structure Gravity (sc : Scalars) where
  /-- Test bodies (of different makeups), starting conditions, and a body's acceleration from a start. -/
  Body : Type
  Start : Type
  accel : Body → Start → sc.S
  /-- The attraction between masses `m₁`, `m₂` a distance `r > 0` apart. -/
  pull : (m₁ m₂ r : sc.S) → 0 < r → sc.S
  /-- Places, their gravitational potential, and the rate of a clock resting there (against one far away). -/
  Place : Type
  potential : Place → sc.S
  clockRate : Place → sc.S
  /-- Gravitational waves: their speed; the wave's shapes (modes) for one direction of travel, which add and scale;
  and how a turn about the direction of travel, given by its cosine and sine, acts on a mode. -/
  waveSpeed : sc.S
  Mode : Type
  madd : Mode → Mode → Mode
  msmul : sc.S → Mode → Mode
  turnMode : sc.S → sc.S → Mode → Mode

/-- Particles, forces and quantum behaviour (M1 to M10, F1 to F5, Q1 to Q7, Q9, Q10, C4), sharing one set of states.
A **kind** is a whole particle (both handednesses together); `prob` is a rate, defined on unnormalized states
too; only ideal, discrete measurements are handed over; the full turn is declared, not built from a family of
rotations. -/
structure Quanta (sc : Scalars) where
  /-- Amplitudes: a commutative ring with a squared size and a unit `i`. -/
  Amp : Type
  [ampRing : Lean.Grind.CommRing Amp]
  normSq : Amp → sc.S
  i : Amp
  /-- One-particle states, with their vector operations and inner product. -/
  State : Type
  szero : State
  sadd : State → State → State
  ssmul : Amp → State → State
  inner : State → State → Amp
  /-- Measurements: outcomes, the rate of each, and the state an outcome leaves when it can occur. -/
  Obs : Type
  Outcome : Type
  prob : Obs → Outcome → State → sc.S
  after : (o : Obs) → (r : Outcome) → (s : State) → Apart (prob o r s) 0 → State
  /-- Position and momentum, each acting on states (in a wave model, multiplying by `x` and `−iħ d/dx`). The
  spreads Q9 asks about are worked out from these and `inner`, so a theory can't hand over spreads chosen to fit.
  Left out, both are the identity, which fails Q9's commutation rule. -/
  xOp : State → State := fun s => s
  pOp : State → State := fun s => s
  /-- A full turn (rotation by 360°) acting on states. -/
  fullTurn : State → State
  /-- Two-particle states: the product of two, the zero state, swapping, and observables on pairs. -/
  Pair : Type
  pzero : Pair
  both : State → State → Pair
  swap : Pair → Pair
  PairObs : Type
  expect : PairObs → Pair → sc.S
  /-- Particle kinds: each state's kind and rest mass; each kind's mass, charge, baryon number, twice its spin,
  antiparticle, whether it is made of other kinds, and so on. -/
  Kind : Type
  kindOf : State → Kind
  restMass : State → sc.S
  mass : Kind → sc.S
  charge : Kind → sc.S
  baryon : Kind → Int
  spin2 : Kind → Nat
  anti : Kind → Kind
  photon : Kind
  free : Kind → Prop
  composite : Kind → Prop
  colourless : Kind → Prop
  quark : Kind → Prop
  carrier : Kind → Prop
  /-- Each kind's allowed decays (lists of products), its chance to survive a time, and which groups of
  particles can turn into which. -/
  decays : Kind → List (List Kind)
  survival : Kind → sc.S → sc.S
  becomes : List Kind → List Kind → Prop
  /-- Forces: the electric force between charges `q₁`, `q₂` a distance `r > 0` apart; the magnetic force per length
  between currents `i₁`, `i₂` a distance `r > 0` apart; light waves and their speed; how strongly the charged weak
  force acts on each kind's left-handed and right-handed part, and its overall strength; the strong coupling at
  an energy above zero; and each kind's coupling to the mass-giving field. -/
  coulomb : (q₁ q₂ r : sc.S) → 0 < r → sc.S
  ampere : (i₁ i₂ r : sc.S) → 0 < r → sc.S
  Wave : Type
  waveSpeed : Wave → sc.S
  weakL : Kind → sc.S
  weakR : Kind → sc.S
  weakStrength : sc.S
  strongCoupling : (μ : sc.S) → 0 < μ → sc.S
  yukawa : Kind → sc.S
  /-- Hydrogen: its bound levels in order from the ground state, and which energies are bound levels. -/
  hydrogenLevel : Nat → sc.S
  boundEnergy : sc.S → Prop
  /-- A Bell test: Alice's and Bob's settings, and for each pair of settings the chance of each pair of results
  (`true` is +1). Correlations and each side's own odds are computed from this one table in the goals. -/
  SetA : Type
  SetB : Type
  joint : SetA → SetB → Bool → Bool → sc.S
  /-- A contextuality test on a 3 × 3 square of yes-or-no measurements (Peres and Mermin's square), where the
  three in any row or any column can be measured together. `square true j` is row `j` and `square false k` is
  column `k`: the chance of each triple of results (`true` is +1), in the order of the row or column. The
  measurement in row `j` and column `k` is the `k`-th of row `j` and the `j`-th of column `k`. Left out, the
  table is all zeros, which is not a table of chances, so Q10 is false. -/
  square : Bool → Fin 3 → Bool → Bool → Bool → sc.S := fun _ _ _ _ _ => 0

attribute [instance] Quanta.ampRing

/-- Mass against energy (L7): the theory's processes in which a system at rest gives off energy and stays at
rest (a nucleus giving off gamma rays, say), with the system's mass before and after and the energy given off.
(Declared functions: a theory can write the relation in. What limits that is `c`, shared with every other goal.) -/
structure Emission (sc : Scalars) where
  Process : Type
  massBefore : Process → sc.S
  massAfter : Process → sc.S
  energyOut : Process → sc.S

/-- Time, heat and information (T2 to T4). -/
structure Thermo (sc : Scalars) where
  /-- A closed system's states and one step of its evolution. (A theory that also fills `Quanta` should use the
  same states and the same evolution here.) -/
  Micro : Type
  step : Micro → Micro
  /-- A finite list of the states, the coarse cell each sits in (what a coarse observer can tell apart), and the
  cell the system starts in. Coarse entropy is computed from these in the goals; it is not handed over. -/
  micros : List Micro
  cell : Micro → Nat
  startCell : Nat
  /-- The least heat released in erasing one bit at temperature `T`. (A declared function: a theory can write
  ln 2 in.) -/
  eraseHeat : sc.S → sc.S

/-- What is conserved (C1 to C3): a closed system made of two parts (two bodies, say, or a body and a field), its
evolution over a time, and what each part carries. The parts are things, not places: each part has its own state,
what it carries is one function of that state (the same function for both parts), and each part has its own motion
when it is alone. Energy may also be held between the parts while they act on each other (`between`, zero when they
are apart). Charge is on the particle kinds (C4).

Tightened Dec 6, 2026 (Brennan: "Tighten them"). Before, the two parts could be two regions of space, and one free
body crossing from one to the other met C1 to C3 with nothing acting on anything. -/
structure Conserved (sc : Scalars) where
  Sys : Type
  evolve : sc.S → Sys → Sys
  /-- A part's own state, the state of each of the two parts, and a part's motion when it is alone. -/
  Part : Type
  part : Fin 2 → Sys → Part
  alone : sc.S → Part → Part
  /-- What a part carries. -/
  energyOf : Part → sc.S
  momentumOf : Part → Fin 3 → sc.S
  angMomOf : Part → Fin 3 → sc.S
  /-- Energy held between the parts while they act on each other. -/
  between : Sys → sc.S := fun _ => 0

namespace Conserved
variable {sc : Scalars} (k : Conserved sc)
/-- The totals: what the two parts carry, and for energy what is held between them. -/
def energy (x : k.Sys) : sc.S := k.energyOf (k.part 0 x) + k.energyOf (k.part 1 x) + k.between x
def momentum (x : k.Sys) (i : Fin 3) : sc.S := k.momentumOf (k.part 0 x) i + k.momentumOf (k.part 1 x) i
def angMom (x : k.Sys) (i : Fin 3) : sc.S := k.angMomOf (k.part 0 x) i + k.angMomOf (k.part 1 x) i
end Conserved

/-- The universe as a whole (K1, K2, K3, K5, K6). -/
structure Cosmos (sc : Scalars) where
  /-- The scale factor over time, and now. -/
  scale : sc.S → sc.S
  now : sc.S
  /-- Recession speed of a galaxy at a distance, today. -/
  recession : sc.S → sc.S
  /-- How much slower an event that happened at time `t`, when the scale factor was above zero, is seen to run today. -/
  stretch : (t : sc.S) → 0 < scale t → sc.S
  /-- Heat radiation: photons per mode at a temperature and a frequency, both above zero; and the afterglow's temperature in
  each direction with the motion of the Sun taken out. -/
  occupancyT : (T ν : sc.S) → 0 < T → 0 < ν → sc.S
  Dir : Type
  afterglowTemp : Dir → sc.S
  /-- A small early ripple's density contrast over time, and the span when matter dominates. -/
  contrast : sc.S → sc.S
  matterStart : sc.S
  matterEnd : sc.S
  /-- How far the angles of a triangle of side `L` (drawn today) miss 180°, in radians. -/
  angleExcess : sc.S → sc.S

/-- Everything a theory hands over. Leave out what it doesn't have. -/
structure Model where
  sc : Scalars := fractionScalars
  consts : Option (Constants sc) := none
  kin : Option (Kinematics sc) := none
  grav : Option (Gravity sc) := none
  quanta : Option (Quanta sc) := none
  thermo : Option (Thermo sc) := none
  conserved : Option (Conserved sc) := none
  /-- More closed systems, for a theory whose one model can't show every conservation target (quantum spins carry
  no momentum, say). Each C target is met if any one of the theory's conservation models meets it. Added Dec 7,
  2026 (Brennan: "I'd like to do both"). -/
  moreConserved : List (Conserved sc) := []
  cosmos : Option (Cosmos sc) := none
  emission : Option (Emission sc) := none
  /-- The theory's predicted whole numbers, by key (the target id, or `"M11.proton"` and the like), in the unit
  the target names. -/
  predict : String → Option Int := fun _ => none

instance : Inhabited Model := ⟨{}⟩

/-- What the run computes with: a model's predicted whole numbers. Lean runs only code it can compile, and a model
built on Mathlib's real numbers can't be compiled (the reals' arithmetic isn't computable), though every proof
about it is checked as usual. Such a sheet writes this part out as a model of its own and marks its real model
`@[implemented_by]` it, with a proof by `rfl` that the two are the same here, so the run shows the same predicted
numbers and never needs the rest (see `Theories/LambdaCDM.lean`; CI checks that every such mark has that proof).
Nothing is scored from this part: the goals are proved about the real model. -/
def Model.runPart (m : Model) : Model := { predict := m.predict }

end RealityCheck
