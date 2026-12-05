/-!
# Reality Check: what a theory hands over

A target can only be proved about something. So a theory hands over its **pieces**: its numbers, its rule for
adding speeds, its particle kinds, its states and probabilities, its entropy, its expansion, and so on. Each
target's goal (in `RealityCheck/Goals.lean`) is a Lean statement about these pieces, and a theory meets a target by
proving that statement for its own pieces.

The pieces come in kits. A theory fills in only the kits it has; a kit it leaves out is `none`, and every goal that
needs it is `False`, so it can't be met by accident. Kits hold data only, never claims: every claim lives in a goal.

All the goals are about **one** model per theory. That is the main safeguard: a theory can always invent a toy
piece that passes one goal, but the same pieces have to pass every other goal it claims.

What Lean can't check: that the pieces a theory hands over really are its own (its real velocity rule, its real
particle list). Readers judge that from the theory's definitions, as with any formal statement of a physical theory.

Core Lean only. Core Lean has no real numbers, so a theory picks its own number system (`Scalars`): any ordered
field, such as `Rat` or the theory's own reals.
-/

namespace RealityCheck

/-- The theory's numbers: an ordered field. `Rat` is the default. -/
structure Scalars where
  S : Type
  [field : Lean.Grind.Field S]
  [le : LE S]
  [lt : LT S]
  [linear : Std.IsLinearOrder S]
  [lawfulLt : Std.LawfulOrderLT S]
  [ordered : Lean.Grind.OrderedRing S]

attribute [instance] Scalars.field Scalars.le Scalars.lt Scalars.linear Scalars.lawfulLt Scalars.ordered

/-- The rationals, the default number system. -/
def ratScalars : Scalars := { S := Rat }

section Helpers
variable {sc : Scalars}

/-- A whole number as one of the theory's numbers. -/
def ofInt (n : Int) : sc.S := @Int.cast sc.S Lean.Grind.Ring.intCast n

/-- `x` is within `tol` of `y`. -/
def Near (x y tol : sc.S) : Prop := x - y ≤ tol ∧ y - x ≤ tol

end Helpers

/-- The constants the goals refer to, in the theory's own units: the speed of light, Planck's reduced constant and
Boltzmann's constant. -/
structure Constants (sc : Scalars) where
  c : sc.S
  hbar : sc.S
  kB : sc.S

/-- Motion, the speed limit and spacetime (L1 to L6). -/
structure Kinematics (sc : Scalars) where
  /-- Velocities, how two compose (the velocity of a body seen from a frame moving with the first), and speed. -/
  Vel : Type
  add : Vel → Vel → Vel
  speed : Vel → sc.S
  /-- Displacements between events, with vector operations, the time and space parts in a chosen frame, and the
  spacetime interval. -/
  Disp : Type
  dadd : Disp → Disp → Disp
  smul : sc.S → Disp → Disp
  time : Disp → sc.S
  dist : Disp → sc.S
  interval : Disp → sc.S
  /-- An event can influence another this displacement away. -/
  influences : Disp → Prop
  /-- How a velocity's boost acts on displacements. -/
  boost : Vel → Disp → Disp
  /-- The rate of a clock moving with this velocity, against a resting one. -/
  clockRate : Vel → sc.S
  /-- The theory's histories, which ones its laws allow, and how a boost acts on a history. -/
  History : Type
  allowed : History → Prop
  boostHistory : Vel → History → History

/-- Gravity (G1, G2, G5 to G7). -/
structure Gravity (sc : Scalars) where
  /-- Test bodies (of different makeups), starting conditions, paths, and the path a body falls along. -/
  Body : Type
  Start : Type
  Path : Type
  fall : Body → Start → Path
  /-- The attraction between masses `m₁`, `m₂` a distance `r` apart. -/
  pull : sc.S → sc.S → sc.S → sc.S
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
  /-- Solutions, which have a horizon, the horizon's area, and which pairs merge into which. -/
  Solution : Type
  horizon : Solution → Prop
  area : Solution → sc.S
  merges : Solution → Solution → Solution → Prop

/-- Particles, forces and quantum behaviour (M1 to M10, F1 to F5, Q1 to Q7, Q9), sharing one set of states. -/
structure Quanta (sc : Scalars) where
  /-- Amplitudes: a commutative ring with the theory's numbers inside (`real`), a squared size and a unit `i`. -/
  Amp : Type
  [ampRing : Lean.Grind.CommRing Amp]
  real : sc.S → Amp
  normSq : Amp → sc.S
  i : Amp
  /-- One-particle states, with their vector operations and inner product. -/
  State : Type
  szero : State
  sadd : State → State → State
  ssmul : Amp → State → State
  inner : State → State → Amp
  /-- Measurements: outcomes, the probability of each, the state each outcome leaves, and its eigenstate. -/
  Obs : Type
  Outcome : Type
  prob : Obs → Outcome → State → sc.S
  after : Obs → Outcome → State → State
  eigen : Obs → Outcome → State
  /-- Operators, with position and momentum, and the spreads of position and momentum in a state. -/
  Op : Type
  omul : Op → Op → Op
  osub : Op → Op → Op
  ofAmp : Amp → Op
  position : Op
  momentum : Op
  spreadX : State → sc.S
  spreadP : State → sc.S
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
  antiparticle, and so on. -/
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
  colourless : Kind → Prop
  quark : Kind → Prop
  carrier : Kind → Prop
  leftHanded : Kind → Prop
  rightHanded : Kind → Prop
  /-- Each kind's allowed decays (lists of products), its chance to survive a time, and which groups of
  particles can turn into which. -/
  decays : Kind → List (List Kind)
  survival : Kind → sc.S → sc.S
  becomes : List Kind → List Kind → Prop
  /-- Forces: the electric force between charges `q₁`, `q₂` a distance `r` apart, light waves and their speed,
  each kind's weak charge, the strong coupling at an energy, the energy to pull a quark pair a distance apart, and
  each kind's coupling to the mass-giving field. -/
  coulomb : sc.S → sc.S → sc.S → sc.S
  Wave : Type
  waveSpeed : Wave → sc.S
  weakCharge : Kind → sc.S
  strongCoupling : sc.S → sc.S
  separationEnergy : sc.S → sc.S
  yukawa : Kind → sc.S
  /-- Hydrogen: its bound levels in order from the ground state, and which energies are bound levels. -/
  hydrogenLevel : Nat → sc.S
  boundEnergy : sc.S → Prop
  /-- A Bell test: Alice's and Bob's settings, the correlation for each pair, and Alice's chance of +1. -/
  SetA : Type
  SetB : Type
  corr : SetA → SetB → sc.S
  aliceProb : SetA → SetB → sc.S

attribute [instance] Quanta.ampRing

/-- Time, heat and information (T1 to T4). -/
structure Thermo (sc : Scalars) where
  /-- Histories, which start from the theory's starting condition, entropy at each step, and records: at step
  `t` the history holds a record of what happened at step `s`. -/
  Hist : Type
  fromStart : Hist → Prop
  entropy : Hist → Nat → sc.S
  record : Hist → Nat → Nat → Prop
  /-- The least heat released in erasing one bit at temperature `T`. -/
  eraseHeat : sc.S → sc.S
  /-- A closed system's states and one step of its evolution. -/
  Micro : Type
  step : Micro → Micro

/-- What is conserved (C1 to C4): a closed system's states, its evolution over a time, and its energy, momentum,
angular momentum and charge, each as the sum of what two parts of the system carry (say two bodies, or two regions),
so that a goal can ask for the amount to pass between the parts while the total stays. -/
structure Conserved (sc : Scalars) where
  Sys : Type
  evolve : sc.S → Sys → Sys
  /-- What each of the two parts carries. -/
  energyOf : Fin 2 → Sys → sc.S
  momentumOf : Fin 2 → Sys → Fin 3 → sc.S
  angMomOf : Fin 2 → Sys → Fin 3 → sc.S
  chargeOf : Fin 2 → Sys → sc.S

namespace Conserved
variable {sc : Scalars} (k : Conserved sc)
/-- The totals: what the two parts carry together. -/
def energy (x : k.Sys) : sc.S := k.energyOf 0 x + k.energyOf 1 x
def momentum (x : k.Sys) (i : Fin 3) : sc.S := k.momentumOf 0 x i + k.momentumOf 1 x i
def angMom (x : k.Sys) (i : Fin 3) : sc.S := k.angMomOf 0 x i + k.angMomOf 1 x i
def charge (x : k.Sys) : sc.S := k.chargeOf 0 x + k.chargeOf 1 x
end Conserved

/-- The universe as a whole (K1, K2, K3, K5). -/
structure Cosmos (sc : Scalars) where
  /-- The scale factor over time, and now. -/
  scale : sc.S → sc.S
  now : sc.S
  /-- Recession speed of a galaxy at a distance, today. -/
  recession : sc.S → sc.S
  /-- The afterglow: photons per mode at a frequency (in its rest frame), and its temperature in each direction
  with the motion of the Sun taken out. -/
  occupancy : sc.S → sc.S
  Dir : Type
  afterglowTemp : Dir → sc.S
  /-- A small early ripple's density contrast over time, and the span when matter dominates. -/
  contrast : sc.S → sc.S
  matterStart : sc.S
  matterEnd : sc.S

/-- Everything a theory hands over. Leave out what it doesn't have. -/
structure Model where
  sc : Scalars := ratScalars
  consts : Option (Constants sc) := none
  kin : Option (Kinematics sc) := none
  grav : Option (Gravity sc) := none
  quanta : Option (Quanta sc) := none
  thermo : Option (Thermo sc) := none
  conserved : Option (Conserved sc) := none
  cosmos : Option (Cosmos sc) := none
  /-- The theory's predicted whole numbers, by key (the target id, or `"M11.proton"` and the like), in the unit
  the target names. -/
  predict : String → Option Int := fun _ => none

instance : Inhabited Model := ⟨{}⟩

end RealityCheck
