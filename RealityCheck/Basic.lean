/-!
# Reality Check: the pieces

A **target** is one thing we know about reality, stated about observations, not about any theory.
A **theory** plugs in by giving an **answer** for each target: how far it gets, with the Lean theorems
behind it and, for a number, the value it predicts. A target is **met** only when the answer is
`proved`, names at least one Lean theorem, and any predicted number lands inside the measured range.

Core Lean only, so any theory can build this with lake or with plain `lean`.
-/

namespace RealityCheck

/-- The areas of what we know about reality. -/
inductive Area where
  | matter
  | forces
  | gravity
  | light
  | quantum
  | time
  | conservation
  | cosmos
  | numbers
  deriving BEq, Repr, Inhabited

def Area.title : Area → String
  | .matter => "Matter and particles"
  | .forces => "Forces"
  | .gravity => "Gravity"
  | .light => "Light, the speed limit and moving frames"
  | .quantum => "Quantum behaviour"
  | .time => "Time, heat and information"
  | .conservation => "What is conserved"
  | .cosmos => "The universe as a whole"
  | .numbers => "The numbers nature picked"

def Area.all : List Area :=
  [.matter, .forces, .gravity, .light, .quantum, .time, .conservation, .cosmos, .numbers]

/-- A predicted number `x` lands in the measured range `[lo, hi]`. -/
abbrev Within (lo hi x : Int) : Prop := lo ≤ x ∧ x ≤ hi

/-- How a target is stated. -/
inductive Goal where
  /-- In words only: not yet a Lean proposition. -/
  | words
  /-- The theory must predict a whole number of `unit` inside `[lo, hi]` (the `Within` proposition). -/
  | interval (unit : String) (lo hi : Int)
  deriving Repr, Inhabited

/-- One thing we know about reality. `via` says how the measured value was obtained, so a theory can
tell a raw observation from a number already fitted through another theory. -/
structure Target where
  id : String
  area : Area
  observed : String
  measured : String
  via : String
  goal : Goal := .words
  deriving Repr, Inhabited

/-- Shorthand for writing the target list one line per target. -/
def t (id : String) (area : Area) (observed measured via : String) (goal : Goal := .words) : Target :=
  { id := id, area := area, observed := observed, measured := measured, via := via, goal := goal }

/-- How far a theory gets on one target, in its own judgement. Only `proved` can meet a target. -/
inductive Evidence where
  /-- Derived from the theory's own starting points and proved in Lean. -/
  | proved
  /-- Derived, but checked by a script or computation, not yet in Lean. -/
  | checked
  /-- Part of it is shown; the rest is open. -/
  | partly
  /-- It comes out only with a piece taken from another theory. -/
  | borrowed
  /-- It comes out only after a parameter or form was chosen to match. -/
  | forcedFit
  /-- Nothing yet. -/
  | notYet
  /-- The theory, as it stands, predicts something else. -/
  | ruledOut
  deriving BEq, Repr, Inhabited

def Evidence.all : List Evidence :=
  [.proved, .checked, .partly, .borrowed, .forcedFit, .notYet, .ruledOut]

def Evidence.label : Evidence → String
  | .proved => "proved in Lean"
  | .checked => "checked, not in Lean"
  | .partly => "partly shown"
  | .borrowed => "borrowed"
  | .forcedFit => "forced fit"
  | .notYet => "not yet"
  | .ruledOut => "ruled out as it stands"

/-- A theory's answer for one target. Theorem names are written with double backticks
(``Foo.bar``), so the file stops compiling if a named theorem doesn't exist. -/
structure Answer where
  id : String
  evidence : Evidence
  value : Option Int := none
  proofs : List Lean.Name := []
  note : String := ""
  deriving Inhabited

/-- A theory plugged into the check. -/
structure Theory where
  name : String
  answers : List Answer
  /-- A paragraph shown at the top of the theory's score page: what it is and its sources. -/
  about : String := ""
  deriving Inhabited

end RealityCheck
