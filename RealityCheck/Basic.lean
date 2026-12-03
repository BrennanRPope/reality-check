import RealityCheck.Goals

/-!
# Reality Check: the pieces

A **target** is one thing we know about reality, stated about observations, not about any theory, together with
a Lean goal a theory can prove (`RealityCheck/Goals.lean`): a statement about the pieces the theory hands over
(`RealityCheck/Model.lean`), or a number it must predict inside the measured range.
A **theory** plugs in by giving an **answer** for each target (how far it gets, in its own judgement) and, for the
targets it meets, a **proof** of that target's goal for its own model. A target is **met** only when the answer is
`proved` and the theory's `met` list holds a proof of exactly that target's goal; Lean checks the proof's type when
the answer sheet compiles, so a theorem about anything else can't count.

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
  /-- What a theory must prove to meet it, in words. The Lean statement is `Statement` in Goals.lean. -/
  test : String
  goal : Goal := .words
  deriving Repr, Inhabited

/-- Shorthand for writing the target list one target per entry. -/
def t (id : String) (area : Area) (observed measured via test : String) (goal : Goal := .words) : Target :=
  { id := id, area := area, observed := observed, measured := measured, via := via, test := test, goal := goal }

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

/-- A theory's answer for one target. `proofs` cites the theory's own theorems behind the answer, written with
double backticks (``Foo.bar``) so the file stops compiling if one doesn't exist; they are for readers and don't
count towards meeting a target (the typed proof in `Theory.met` does). `value` is a number shown on the score
page; the number that counts is the model's `predict`. -/
structure Answer where
  id : String
  evidence : Evidence
  value : Option Int := none
  proofs : List Lean.Name := []
  note : String := ""
  deriving Inhabited

/-- A theory plugged into the check: its answers, the pieces it hands over, and a typed proof for each target it
meets, written `⟨.L1, my_theorem⟩` where `my_theorem : Statement .L1 model`. -/
structure Theory where
  name : String
  answers : List Answer
  /-- A paragraph shown at the top of the theory's score page: what it is and its sources. -/
  about : String := ""
  model : Model := {}
  met : List (Meets model) := []
  deriving Inhabited

end RealityCheck
