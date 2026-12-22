import RealityCheck.Goals
import RealityCheck.Derive
import RealityCheck.Agreement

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

/-- The domains of physics a target belongs to and a theory claims to cover (docs/DOMAINS.md has the rule for
choosing them). An area (above) only says where a target is listed; a domain decides which theories are graded
on it. A target can sit in more than one domain. -/
inductive Domain where
  | gravity
  | light
  | quantum
  | particles
  | thermal
  | cosmology
  | motion
  deriving BEq, Repr, Inhabited

def Domain.title : Domain → String
  | .gravity => "Gravity"
  | .light => "Light and electromagnetism"
  | .quantum => "Quantum and atomic"
  | .particles => "Particles and nuclei"
  | .thermal => "Heat and information"
  | .cosmology => "Cosmology"
  | .motion => "Spacetime and motion"

def Domain.all : List Domain :=
  [.gravity, .light, .quantum, .particles, .thermal, .cosmology, .motion]

/-- A predicted number `x` lands in the measured range `[lo, hi]`. -/
abbrev Within (lo hi x : Int) : Prop := lo ≤ x ∧ x ≤ hi

/-- How a target is stated. -/
inductive Goal where
  /-- In words only: not yet a Lean proposition. -/
  | words
  /-- The theory must predict a whole number of `unit` inside `[lo, hi]` (the `Within` proposition). -/
  | interval (unit : String) (lo hi : Int)
  deriving Repr, Inhabited

/-- A goal with a predicted number in it. Lean can check that a number lies in its range, but not that the theory
derived it: any theory can write the number into `predict`. So these targets cap at Adapted unless the number is
derived from declared inputs (`derivedProblem` in Run.lean). -/
def Goal.isNumber : Goal → Bool
  | .interval .. => true
  | .words => false

/-- The form of a target's goal: a statement about the theory's pieces (S), a windowed statement (W: the
theory's own function, at the experiment's setting, inside the measured window), or a derived number (D: a
formula in declared inputs inside the measured window). -/
inductive Form where
  | S | W | D
  deriving BEq, Repr, Inhabited

def Form.label : Form → String
  | .S => "statement"
  | .W => "windowed statement"
  | .D => "derived number"

/-- One thing we know about reality. `via` says how the measured value was obtained, so a theory can
tell a raw observation from a number already fitted through another theory. -/
structure Target where
  id : String
  area : Area
  /-- The domains this target belongs to (at least one; `Targets.lean` proves it). A theory is graded on a
  target only when it declares one of them. -/
  domains : List Domain := []
  observed : String
  measured : String
  via : String
  /-- What a theory must prove to meet it, in words. The Lean statement is `Statement` in Goals.lean. -/
  test : String
  goal : Goal := .words
  /-- The quantities that are this target's own measurement (keys as in `Input.quantity`). A number derived for
  this target may not use an input with one of these keys, or with the target's id as its key. -/
  own : List String := []
  /-- Empty for a live target. For a retired one: why it was retired and, for a merge, which id absorbed it. A
  retired target keeps its id, is listed in TARGETS.md, and no longer counts toward the total. -/
  retired : String := ""
  /-- The form of the goal. -/
  form : Form := .S
  /-- Whether a window or tolerance in the goal is provisional (its source is not yet re-opened), and why. -/
  provisional : String := ""
  /-- Non-empty for a **weak** target: its goal can be passed by writing the observed answer into a piece that only
  this goal reads, so a proof of it shows the model holds the answer, not that the theory produces it (review of
  Dec 8, 2026). Says how. A met answer to a weak target counts as Derived only when the answer says where its
  pieces are built (`Answer.built`); otherwise it shows as partly derived, "met, pieces written in". Every
  derived-number target is treated the same way, since its formula is typed in. -/
  weak : String := ""
  deriving Repr, Inhabited

/-- Whether the measured value was inferred through another theory's model (`via` starts "inferred"). Only such
a target can be answered "does not apply (refit)". -/
def Target.inferred (tg : Target) : Bool := tg.via.startsWith "inferred"


/-- Shorthand for writing the target list one target per entry. -/
def t (id : String) (area : Area) (domains : List Domain) (form : Form) (observed measured via test : String)
    (goal : Goal := .words) (own : List String := []) (provisional : String := "") (weak : String := "") : Target :=
  { id := id, area := area, domains := domains, observed := observed, measured := measured, via := via,
    test := test, goal := goal, own := own, form := form, provisional := provisional, weak := weak }

/-- Whether a proof of the target's goal can be had by writing the answer in: a weak target, or a derived number
(whose formula is typed in). On these a met answer needs `Answer.built` to count. -/
def Target.writable (tg : Target) : Bool := !tg.weak.isEmpty || tg.goal.isNumber

/-- One requirement of the **overlap tier**: a consistency requirement for where domains meet and data is scarce
or absent. It is not a measurement, it is not one of the experimental targets, and it never counts toward the
experimental score. Only a theory that claims to unify everything is asked for it. -/
structure Overlap where
  id : String
  /-- The domains that meet here. -/
  meets : List Domain
  title : String
  /-- The requirement, in words. -/
  requirement : String
  /-- What it is grounded in, said plainly: which theoretical results, and what has and has not been observed. -/
  grounded : String
  sources : String
  deriving Repr, Inhabited

/-- Shorthand for writing the overlap tier one requirement per entry. -/
def o (id : String) (meets : List Domain) (title requirement grounded sources : String) : Overlap :=
  { id := id, meets := meets, title := title, requirement := requirement, grounded := grounded, sources := sources }

/-- Mark a target retired, with the reason (and the id that absorbed it, for a merge). -/
def Target.retire (tg : Target) (why : String) : Target := { tg with retired := why }

/-- How far a theory gets on one target, in its own judgement. Only `proved` can meet a target. Each kind of
evidence also has a coloured **fit** label (`Fit`, below) that says how much of the answer is the theory's own. -/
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
  /-- An idea from another theory, reworked into this theory's own terms, but not yet derived from its starting
  points. -/
  | adapted
  /-- Leaned on without proof here: another theory's result, data already processed through another theory, or
  the theory's own unproved guess. Credit where it came from with `origin`. (`.borrowed` is the older word, and
  counts the same.) -/
  | unproven
  /-- True of the theory but not yet in Lean: the theory is known to give this, derived in the published
  literature, and `origin` must say where. It is the label that separates "not formalized yet" from "the theory
  gets it wrong" (`ruledOut`). Without an `origin` it is shown as partly derived. -/
  | established
  /-- A measured constant the theory takes as given and does not claim to predict (the fine-structure constant in
  the Standard Model, say). Not a failure and not a prediction; how many of these a theory needs is its own
  honest measure. -/
  | input
  /-- The theory has no such quantity: the target's number was inferred through another theory's model. The
  answer's note must name the raw data the theory would refit, and may give its own number for it. Allowed only
  on targets whose `via` starts "inferred"; elsewhere it is shown as Not yet. -/
  | notApplicable
  deriving BEq, Repr, Inhabited

def Evidence.all : List Evidence :=
  [.proved, .established, .checked, .partly, .input, .adapted, .forcedFit, .unproven, .borrowed, .notApplicable,
   .notYet, .ruledOut]

def Evidence.label : Evidence → String
  | .proved => "proved in Lean"
  | .checked => "checked, not in Lean"
  | .partly => "partly shown"
  | .borrowed => "borrowed from another theory"
  | .forcedFit => "forced fit"
  | .notYet => "not yet"
  | .ruledOut => "ruled out as it stands"
  | .adapted => "adapted"
  | .unproven => "unproven"
  | .established => "in the literature, not yet in Lean"
  | .input => "a measured input"
  | .notApplicable => "does not apply (the number is inferred through another theory)"

/-- The coloured label each answer gets on the score page: how much of it is the theory's own, from unproven to
derived. Only `derived` counts towards the score, and an answer is shown as derived only when the target is met
(proved, with a typed proof of its goal); a `proved` answer without that proof is shown as partly derived. On a goal
that can be met by writing the answer in (`Target.writable`), the proof counts only when the answer also says where
its pieces are built (`Answer.built`); otherwise it is "met in Lean, pieces written in", shown as partly derived
(adapted on a number goal). -/
inductive Fit where
  /-- Fully proved in Lean from the theory's own starting points: the target is met. The only one that counts. -/
  | derived
  /-- True of the theory, not yet in Lean: derived in the published literature (the answer says where), but the
  proof isn't formalized here. Doesn't count, and is not a failure of the theory. -/
  | notInLean
  /-- Some steps are the theory's own (proved in Lean, or derived but only checked by a script); the rest is open. -/
  | partlyDerived
  /-- A measured constant the theory takes as given, not claimed as a prediction. -/
  | input
  /-- Made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match. Not derived. -/
  | adapted
  /-- Leaned on without proof here: another theory's result, data processed through another theory, or an unproved
  guess. The credit note (`origin`) says where it came from. -/
  | unproven
  /-- The theory has no such quantity, because the target's number is inferred through another theory's model. -/
  | doesNotApply
  /-- Nothing yet. -/
  | notYet
  /-- The theory, as it stands, predicts something else. -/
  | ruledOut
  deriving BEq, Repr, Inhabited

def Fit.all : List Fit := [.derived, .notInLean, .partlyDerived, .input, .adapted, .unproven, .doesNotApply, .ruledOut, .notYet]

def Fit.label : Fit → String
  | .derived => "Derived"
  | .notInLean => "Not yet in Lean"
  | .input => "Input"
  | .partlyDerived => "Partly derived"
  | .adapted => "Adapted"
  | .unproven => "Unproven"
  | .doesNotApply => "Does not apply (refit)"
  | .notYet => "Not yet"
  | .ruledOut => "Ruled out"

def Fit.means : Fit → String
  | .derived => "fully proved in Lean from the theory's own starting points (on a goal that can be met by writing the answer in, only when the answer says where its pieces are built); the only label that counts"
  | .notInLean => "true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here"
  | .input => "a measured constant the theory takes as given, not claimed as a prediction"
  | .partlyDerived => "some steps are the theory's own (in Lean, or checked by a script); the rest is open. Includes a goal met in Lean with its pieces written in"
  | .adapted => "made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match"
  | .unproven => "leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess"
  | .doesNotApply => "the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit"
  | .notYet => "nothing yet"
  | .ruledOut => "the theory gets it wrong: it predicts something outside what was measured"

/-- The fit label of each kind of evidence (before checking that a `proved` answer really meets its target). -/
def Evidence.fit : Evidence → Fit
  | .proved => .derived
  | .established => .notInLean
  | .input => .input
  | .checked => .partlyDerived
  | .partly => .partlyDerived
  | .adapted => .adapted
  | .forcedFit => .adapted
  | .borrowed => .unproven
  | .unproven => .unproven
  | .notApplicable => .doesNotApply
  | .notYet => .notYet
  | .ruledOut => .ruledOut

/-- A theory's answer for one target. `proofs` cites the theory's own theorems behind the answer, written with
double backticks (``Foo.bar``) so the file stops compiling if one doesn't exist; they are for readers and don't
count towards meeting a target (the typed proof in `Theory.met` does). `value` is a number shown on the score
page; the number that counts is the model's `predict`. `origin` credits where the idea came from, shown as
"Originally from …" on the score page. -/
structure Answer where
  id : String
  evidence : Evidence
  value : Option Int := none
  proofs : List Lean.Name := []
  note : String := ""
  /-- Credit, like a citation: where the idea behind this answer first came from (`"Einstein, 1915"`). An idea from
  elsewhere can still be `proved` (Derived) once it is proved in Lean from this theory's own starting points; it
  stays `unproven` while it is put in by hand or rests on outside results. -/
  origin : String := ""
  /-- Where the pieces this answer's proof reads are built from the theory's own starting points: the starting
  points, and the Lean definitions or theorems that build the pieces from them (`"the levels are the energies of
  Bohr's orbits, solved in RealityCheck.Hydrogen.bohr_energy"`). Needed for Derived on a weak target and on a
  derived-number target (`Target.writable`); without it a met answer there shows as partly derived, "met, pieces
  written in". Lean can't check this sentence: it is shown on the score page for readers to judge, like `origin`. -/
  built : String := ""
  deriving Inhabited

/-- What a theory lets its proofs lean on. The audit always turns down `sorry`, `native_decide` and axioms of the
sheet's own. The axiom of choice (Lean's `Classical.choice`, and with it excluded middle) says that something exists
without saying what it is; a proof without it can be run to produce what it promises. -/
inductive Logic where
  /-- Lean's three standard axioms, choice among them. Every target met without choice is still marked. -/
  | classical
  /-- No choice anywhere: the audit fails the sheet if any of its declarations reaches it. -/
  | constructive
  deriving BEq, Repr, Inhabited

/-- A theory plugged into the check: its answers, the pieces it hands over, and a typed proof for each target it
meets, written `⟨.L1, my_theorem⟩` where `my_theorem : Statement .L1 model`. For a number goal it also declares
its `inputs` (the measured constants it takes as given) and gives the number as a `Derived` formula in them
(`RealityCheck/Derive.lean`). -/
structure Theory where
  name : String
  answers : List Answer
  /-- A paragraph shown at the top of the theory's score page: what it is and its sources. -/
  about : String := ""
  model : Model := {}
  met : List (Meets model) := []
  /-- The measured constants the theory takes as given, stated up front with where each was measured. -/
  inputs : List Input := []
  /-- Numbers derived from the inputs, each with a Lean proof that it lands in the measured range. -/
  derived : List (Derived model.sc inputs) := []
  /-- The domains the theory claims to cover. It is graded on the targets in these domains; the rest are shown
  as "outside its domain" and count neither for nor against it. A theory that declares none is graded on the
  whole list, so an empty declaration can't shrink the test. -/
  domains : List Domain := []
  /-- The theory claims to unify everything: it is graded on every domain, whatever `domains` says, and it is
  asked for the overlap tier too. -/
  unifies : Bool := false
  /-- Answers to the overlap tier's requirements (`RealityCheck/Overlap.lean`), by id. Shown apart from the
  experimental score, never counted in it. -/
  overlap : List Answer := []
  /-- The bar the theory holds itself to: `.constructive` makes the audit fail the sheet on any use of choice. -/
  logic : Logic := .classical
  /-- For a theory whose model needs numbers only choice gives it (Mathlib's reals, say): the same pieces before they
  are carried there, on numbers that need no choice. It never adds to what is met. -/
  exactModel : Model := {}
  /-- Proofs of met targets' goals for `exactModel`. A target met by the model, with a proof here that uses no choice,
  is counted as choice-free. -/
  exactMet : List (Meets exactModel) := []
  /-- The derived numbers again, on the exact model's numbers. -/
  exactDerived : List (Derived exactModel.sc inputs) := []
  deriving Inhabited

/-- The domains a theory is graded on: every domain if it claims to unify or declares none, else its own. -/
def Theory.scope (th : Theory) : List Domain :=
  if th.unifies || th.domains.isEmpty then Domain.all else Domain.all.filter (fun d => th.domains.contains d)

/-- Whether a target is in a theory's scope: it shares a domain with it. -/
def Theory.covers (th : Theory) (tg : Target) : Bool := tg.domains.any (fun d => th.scope.contains d)

end RealityCheck
