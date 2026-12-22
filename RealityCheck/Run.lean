import RealityCheck.Basic
import RealityCheck.Targets
import RealityCheck.Overlap
import RealityCheck.ChoiceFree

/-!
# Reality Check: the run

`run th` prints every target with the theory's answer, then exits with 0 only if every target is met.
A target is met when the answer is `proved` and the theory's `met` list holds a proof of that target's goal for the
theory's model (Lean has already checked the proof's type). A target whose goal is a predicted number is met only when the
number is also derived in Lean from the theory's declared inputs (`RealityCheck/Derive.lean`) and none of those
inputs is the target's own measurement; a number written into `predict` shows as adapted. Until every target is met
the run fails, on purpose.

Some goals can be proved by writing the answer into a piece (`Target.writable`: a weak target, or a derived number,
whose formula is typed in). Since the review of Dec 8, 2026, a proof of one of those counts as Derived only when
the answer also says where its pieces are built from the theory's own starting points (`Answer.built`); without
that it shows as "met in Lean, pieces written in", labelled partly derived (adapted for a number), and doesn't
count. Lean can't check the `built` sentence, so the score page prints it for readers to judge.

A theory is graded on the targets in the domains it declares (`Theory.scope`): its headline is met out of that
count, and the targets outside are shown as "outside its domain", counted neither for nor against it. The
whole-list figure is always printed beside it. Each figure of targets met comes with a second one, how many of them
are met without the axiom of choice (`RealityCheck/ChoiceFree.lean`), and each met target says which it is. A theory that declares no domain, or that claims to unify, is
graded on every target. The overlap tier (`RealityCheck/Overlap.lean`) is shown apart and never counted.

If the environment variable `REALITY_CHECK_JSON` names a file, the run also writes every target, answer and
verdict there as JSON, which `scripts/report.py` turns into a score page, a picture and a badge.
-/

namespace RealityCheck

/-- What a number says against its range, for the score page (empty when there is nothing to say). -/
def numberText (g : Goal) (v : Option Int) : String :=
  match g, v with
  | .interval u lo hi, some x =>
    if decide (Within lo hi x) then s!"predicts {x} {u}, inside [{lo}, {hi}]"
    else s!"predicts {x} {u}, outside [{lo}, {hi}]"
  | _, _ => ""

/-- The number a theory shows for a target: its model's prediction, else the answer's `value`. -/
def shownValue (th : Theory) (tg : Target) (a? : Option Answer) : Option Int :=
  match th.model.predict tg.id with
  | some x => some x
  | none => a?.bind (·.value)

/-- The theory's `met` list holds a typed proof of this target's goal. -/
def hasProof (th : Theory) (tg : Target) : Bool := th.met.any (fun p => p.id.name == tg.id)

/-- The key a number target needs a derived number for: its id. -/
def numberKeys (tg : Target) : List String := [tg.id]

/-- The declared inputs a derived number uses that are the target's own measurement. -/
def ownInputs (th : Theory) (tg : Target) (d : Derived th.model.sc th.inputs) : List Input :=
  th.inputs.filter (fun i => d.formula.inputs.contains i.name && (tg.own.contains i.quantity || i.quantity == tg.id))

/-- Why a number target's derived number doesn't count, or `""` when it does. It counts when, for each number the
target asks for, the theory gives a `Derived` formula (which carries a Lean proof that its value at the declared
inputs is in the measured range), the formula uses at least one declared input, and none of the inputs it uses is
the target's own measurement. -/
def derivedProblem (th : Theory) (tg : Target) : String :=
  let problems := (numberKeys tg).filterMap (fun key =>
    match th.derived.find? (fun d => d.key == key) with
    | none => some s!"no number derived from declared inputs for {key}"
    | some d =>
      if d.formula.inputs.isEmpty then
        some s!"the formula for {key} uses no declared input, so the number is written in"
      else match d.formula.inputs.find? (fun n => !th.inputs.any (fun i => i.name == n)) with
        | some n => some s!"the formula for {key} uses {n}, which is not a declared input"
        | none =>
          match ownInputs th tg d with
          | [] => none
          | own => some (s!"the formula for {key} uses the target's own measurement (" ++
              ", ".intercalate (own.map (fun i => i.name ++ ": " ++ i.quantity)) ++ ")"))
  "; ".intercalate problems

/-- The coloured fit label an answer is shown with: `derived` only when the target is met, so the derived count is
always the score. A proved answer that doesn't count shows as partly derived, or as adapted on a number goal (its
number isn't derived from declared inputs, or its formula is written in with no `built`); "does not apply" on a
target that was measured raw shows as not yet. -/
def fitOf (met : Bool) (a : Answer) (capped : Bool := false) (inferred : Bool := true) : Fit :=
  if a.evidence == Evidence.proved && capped && !met then .adapted
  else if a.evidence == Evidence.proved && !met then .partlyDerived
  else if a.evidence == Evidence.established && a.origin.isEmpty then .partlyDerived
  else if a.evidence == Evidence.notApplicable && !inferred then .notYet
  else a.evidence.fit

/-- A proof of this goal can be had by writing the answer in (`Target.writable`) and the answer doesn't say where
its pieces are built: the goal is met in Lean, but it shows as partly derived (adapted on a number goal) and doesn't
count. -/
def writtenIn (tg : Target) (a : Answer) : Bool := tg.writable && a.built.isEmpty

/-- Why a writable target's proof alone isn't Derived. -/
def writtenWhy (tg : Target) : String :=
  if tg.weak.isEmpty then "a derived number's formula is typed in, and Lean checks the arithmetic, not where the formula came from."
  else tg.weak

/-- Whether a theory meets one target, and a line saying where it stands. -/
def verdict (th : Theory) (tg : Target) (a? : Option Answer) : Bool × String :=
  match a? with
  | none => (false, if hasProof th tg then "a proof of the goal is given, but no answer" else "no answer")
  | some a =>
    let proved := a.evidence == Evidence.proved
    let pf := hasProof th tg
    let problem := if tg.goal.isNumber then derivedProblem th tg else ""
    let capped := tg.goal.isNumber && !problem.isEmpty
    let names := if a.proofs.isEmpty then "" else
      " [" ++ ", ".intercalate (a.proofs.map (fun n => n.toString)) ++ "]"
    let flag :=
      if proved && capped then "a number goal counts only when the number is derived in Lean from declared inputs, so it caps at adapted: " ++ problem
      else if proved && !pf then "marked proved, but no proof of the goal is given"
      else if pf && !proved then "a proof of the goal is given, but the answer isn't marked proved"
      else if a.evidence == Evidence.notApplicable && !tg.inferred then
        "\"does not apply\" is only for a number inferred through another theory; this target was measured raw"
      else if a.evidence == Evidence.established && a.origin.isEmpty then
        "marked true of the theory, but no source is given"
      else ""
    let how := if tg.goal.isNumber && problem.isEmpty then
        "derived from declared inputs: " ++ "; ".intercalate ((numberKeys tg).filterMap (fun key =>
          (th.derived.find? (fun d => d.key == key)).map (fun d => d.formula.text)))
      else ""
    let credit := if a.origin.isEmpty then "" else "originally from " ++ a.origin
    let goalMet := proved && pf && !capped
    let written := goalMet && writtenIn tg a
    let met := goalMet && !written
    let flag := if written then
        "met in Lean, pieces written in: " ++ writtenWhy tg ++ " It counts as Derived only when the answer says where its pieces are built from the theory's own starting points"
      else flag
    let built := if met && tg.writable then "pieces built: " ++ a.built else ""
    let parts := [(fitOf met a tg.goal.isNumber tg.inferred).label ++ " (" ++ a.evidence.label ++ ")" ++ names, flag, how, built, numberText tg.goal (shownValue th tg a?), a.note, credit].filter
      (fun s => !s.isEmpty)
    (met, "; ".intercalate parts)

/-- The target's goal is proved for the model, with the number derived from declared inputs where there is one,
whether or not that counts: true for a met target and for one "met, pieces written in". -/
def goalMet (th : Theory) (tg : Target) (a : Answer) : Bool :=
  a.evidence == Evidence.proved && hasProof th tg && !(tg.goal.isNumber && !(derivedProblem th tg).isEmpty)

/-! ## The JSON report (read by scripts/report.py) -/

def Evidence.key : Evidence → String
  | .proved => "proved"
  | .checked => "checked"
  | .partly => "partly"
  | .borrowed => "borrowed"
  | .forcedFit => "forcedFit"
  | .notYet => "notYet"
  | .ruledOut => "ruledOut"
  | .adapted => "adapted"
  | .unproven => "unproven"
  | .established => "established"
  | .input => "input"
  | .notApplicable => "notApplicable"

def Fit.key : Fit → String
  | .derived => "derived"
  | .notInLean => "notInLean"
  | .input => "input"
  | .partlyDerived => "partlyDerived"
  | .adapted => "adapted"
  | .unproven => "unproven"
  | .doesNotApply => "doesNotApply"
  | .notYet => "notYet"
  | .ruledOut => "ruledOut"

def Form.key : Form → String
  | .S => "S"
  | .W => "W"
  | .D => "D"

def Domain.key : Domain → String
  | .gravity => "gravity"
  | .light => "light"
  | .quantum => "quantum"
  | .particles => "particles"
  | .thermal => "thermal"
  | .cosmology => "cosmology"
  | .motion => "motion"

def Area.key : Area → String
  | .matter => "matter"
  | .forces => "forces"
  | .gravity => "gravity"
  | .light => "light"
  | .quantum => "quantum"
  | .time => "time"
  | .conservation => "conservation"
  | .cosmos => "cosmos"
  | .numbers => "numbers"

def hex4 (n : Nat) : String :=
  let h := Nat.toDigits 16 n
  "".pushn '0' (4 - h.length) ++ String.ofList h

def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else if c.toNat < 32 then acc ++ "\\u" ++ hex4 c.toNat
    else acc.push c) ""

def jstr (s : String) : String := "\"" ++ jsonEscape s ++ "\""

def jlist (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def jobj (kv : List (String × String)) : String :=
  "{" ++ ", ".intercalate (kv.map (fun p => jstr p.1 ++ ": " ++ p.2)) ++ "}"

def goalJson : Goal → String
  | .words => jobj [("kind", jstr "words")]
  | .interval u lo hi => jobj [("kind", jstr "interval"), ("unit", jstr u), ("lo", toString lo), ("hi", toString hi)]

def answerJson (v? : Option Int) : Option Answer → String
  | none => "null"
  | some a =>
    let v := match v? with
      | none => "null"
      | some x => toString x
    jobj [("evidence", jstr a.evidence.key), ("value", v),
          ("proofs", jlist (a.proofs.map (fun n => jstr n.toString))), ("note", jstr a.note),
          ("origin", jstr a.origin), ("built", jstr a.built)]

def targetJson (th : Theory) (cf : ChoiceFree th) (tg : Target) : String :=
  let a? := th.answers.find? (fun a => a.id == tg.id)
  let r := verdict th tg a?
  jobj [("id", jstr tg.id), ("area", jstr tg.area.key), ("observed", jstr tg.observed),
        ("measured", jstr tg.measured), ("via", jstr tg.via), ("test", jstr tg.test), ("goal", goalJson tg.goal),
        ("met", if r.1 then "true" else "false"), ("verdict", jstr r.2),
        ("choiceFree", if !cf.known then "null" else if r.1 && cf.covers tg then "true" else "false"),
        ("goalMet", match a? with | some a => if goalMet th tg a then "true" else "false" | none => "false"),
        ("piecesWrittenIn", match a? with
          | some a => if goalMet th tg a && writtenIn tg a then "true" else "false" | none => "false"),
        ("weak", jstr tg.weak), ("writable", if tg.writable then "true" else "false"),
        ("fit", match a? with | none => "null" | some a => jstr (fitOf r.1 a tg.goal.isNumber tg.inferred).key),
        ("form", jstr tg.form.key), ("provisional", jstr tg.provisional),
        ("domains", jlist (tg.domains.map (fun d => jstr d.key))),
        ("inDomain", if th.covers tg then "true" else "false"),
        ("own", jlist (tg.own.map jstr)),
        ("derivation", jlist ((numberKeys tg).filterMap (fun key =>
          (th.derived.find? (fun d => d.key == key)).map (fun d =>
            jobj [("key", jstr key), ("formula", jstr d.formula.text), ("note", jstr d.note),
                  ("inputs", jlist (d.formula.inputs.eraseDups.map jstr))])))),
        ("answer", answerJson (shownValue th tg a?) a?)]

/-- The targets a theory is graded on: the ones that count and share a domain with its scope. -/
def scopeTargets (th : Theory) : List Target := liveTargets.filter (fun tg => th.covers tg)

/-- The four figures over a list of targets: targets met; true of the theory but not yet in Lean; inputs needed
(the declared inputs, plus targets answered "a measured input"); and targets the theory gets wrong. Only the
first is the score. -/
def headlineOver (th : Theory) (ts : List Target) : Nat × Nat × Nat × Nat :=
  let fits := ts.filterMap (fun tg => (th.answers.find? (fun a => a.id == tg.id)).map (fun a =>
    fitOf (verdict th tg (some a)).1 a tg.goal.isNumber tg.inferred))
  let n := fun (f : Fit) => (fits.filter (· == f)).length
  (n .derived, n .notInLean, th.inputs.length + n .input, n .ruledOut)

/-- The headline: the four figures over the targets in the theory's own domains. -/
def headline (th : Theory) : Nat × Nat × Nat × Nat := headlineOver th (scopeTargets th)

/-- The same four figures over the whole list, whatever the theory declares. -/
def headlineWhole (th : Theory) : Nat × Nat × Nat × Nat := headlineOver th liveTargets

/-- How many of these targets are met without choice. -/
def choiceFreeOver (th : Theory) (cf : ChoiceFree th) (ts : List Target) : Nat :=
  (ts.filter (fun tg => cf.covers tg && (verdict th tg (th.answers.find? (fun a => a.id == tg.id))).1)).length

/-- The second figure in words, said right after how many targets are met. -/
def choiceFreeText (th : Theory) (cf : ChoiceFree th) (ts : List Target) : String :=
  if cf.known then s!", of which {choiceFreeOver th cf ts} choice-free" else ""

/-- The theory's domains in words: "gravity; spacetime and motion". -/
def scopeText (th : Theory) : String :=
  if th.unifies then s!"every domain ({Domain.all.length} of {Domain.all.length}; it claims to unify)"
  else if th.domains.isEmpty then s!"every domain ({Domain.all.length} of {Domain.all.length}; it declares none, so it is graded on the whole list)"
  else "; ".intercalate (th.scope.map (fun d => d.title)) ++ s!" ({th.scope.length} of {Domain.all.length} domains)"

def headlineText (th : Theory) (cf : ChoiceFree th) : String :=
  let h := headline th
  let wh := if th.scope.length == Domain.all.length then "across every domain" else "in its own domains"
  s!"Met {h.1} of {(scopeTargets th).length} {wh}{choiceFreeText th cf (scopeTargets th)} · true but not yet in Lean {h.2.1} · inputs needed {h.2.2.1} · ruled out {h.2.2.2}"

def wholeText (th : Theory) (cf : ChoiceFree th) : String :=
  let h := headlineWhole th
  s!"Whole list: met {h.1} of {liveTargets.length}{choiceFreeText th cf liveTargets} · true but not yet in Lean {h.2.1} · inputs needed {h.2.2.1} · ruled out {h.2.2.2}"

/-- The label an overlap answer is shown with. No overlap requirement has a Lean goal yet, so none is met and
`proved` shows as partly derived; "does not apply" is for inferred numbers only, so here it shows as not yet. -/
def overlapFit (a : Answer) : Fit := fitOf false a false false

def overlapJson (th : Theory) (r : Overlap) : String :=
  let a? := th.overlap.find? (fun a => a.id == r.id)
  jobj [("id", jstr r.id), ("title", jstr r.title), ("requirement", jstr r.requirement),
        ("grounded", jstr r.grounded), ("sources", jstr r.sources),
        ("meets", jlist (r.meets.map (fun d => jstr d.key))),
        ("fit", match a? with | none => "null" | some a => jstr (overlapFit a).key),
        ("answer", answerJson (a?.bind (·.value)) a?)]

def figuresJson (h : Nat × Nat × Nat × Nat) (choiceFree n : Nat) : String :=
  jobj [("met", toString h.1), ("choiceFree", toString choiceFree), ("notInLean", toString h.2.1), ("inputs", toString h.2.2.1),
        ("ruledOut", toString h.2.2.2), ("of", toString n)]

def toJson (th : Theory) (cf : ChoiceFree th) : String :=
  jobj [("theory", jstr th.name),
        ("about", jstr th.about),
        ("areas", jlist (Area.all.map (fun a => jobj [("key", jstr a.key), ("title", jstr a.title)]))),
        ("evidence", jlist (Evidence.all.map (fun e => jobj [("key", jstr e.key), ("label", jstr e.label),
          ("fit", jstr e.fit.key)]))),
        ("fits", jlist (Fit.all.map (fun f => jobj [("key", jstr f.key), ("label", jstr f.label),
          ("means", jstr f.means)]))),
        ("inputs", jlist (th.inputs.map (fun i => jobj [("name", jstr i.name), ("quantity", jstr i.quantity),
          ("num", toString i.num), ("den", toString i.den), ("sigma", toString i.sigmaNum), ("unit", jstr i.unit),
          ("source", jstr i.source),
          ("usedBy", jlist ((th.derived.filter (fun d => d.formula.inputs.contains i.name)).map (fun d => jstr d.key)))]))),
        ("headline", figuresJson (headline th) (choiceFreeOver th cf (scopeTargets th)) (scopeTargets th).length),
        ("wholeList", figuresJson (headlineWhole th) (choiceFreeOver th cf liveTargets) liveTargets.length),
        ("choiceFreeKnown", if cf.known then "true" else "false"),
        ("logic", jstr (match th.logic with | .classical => "classical" | .constructive => "constructive")),
        ("domains", jlist (Domain.all.map (fun d => jobj [("key", jstr d.key), ("title", jstr d.title),
          ("count", toString d.count)]))),
        ("declared", jlist (th.domains.map (fun d => jstr d.key))),
        ("scope", jlist (th.scope.map (fun d => jstr d.key))),
        ("unifies", if th.unifies then "true" else "false"),
        ("overlap", jlist (overlapTier.map (overlapJson th))),
        ("targets", jlist (liveTargets.map (targetJson th cf))),
        ("retired", jlist (retiredTargets.map (fun tg => jobj [("id", jstr tg.id), ("observed", jstr tg.observed),
          ("why", jstr tg.retired)])))] ++ "\n"

/-- Score a theory: print every target with its answer, write the JSON report if asked, and return 0 only when every
target is met. Call it on the theory itself, `def main := run theory`: Lean then works out `choiceFree` while the
sheet compiles. -/
def run (th : Theory) (choiceFree : ChoiceFree th := by find_choice_free) : IO UInt32 := do
  if let some path := (← IO.getEnv "REALITY_CHECK_JSON") then
    if !path.isEmpty then IO.FS.writeFile path (toJson th choiceFree)
  IO.println s!"Reality Check: {th.name}, against {liveTargets.length} targets"
  IO.println s!"Domains: {scopeText th}; {(scopeTargets th).length} of the {liveTargets.length} targets are in them"
  let mut met := 0
  for ar in Area.all do
    IO.println ""
    IO.println s!"== {ar.title}"
    for tg in liveTargets.filter (fun x => x.area == ar) do
      let r := verdict th tg (th.answers.find? (fun a => a.id == tg.id))
      if r.1 then met := met + 1
      let mark := if r.1 then "MET " else "OPEN"
      IO.println s!"  {mark} {tg.id}: {tg.observed}"
      if r.1 && choiceFree.known then
        IO.println (if choiceFree.covers tg then "         proved without the axiom of choice"
          else "         its proof uses the axiom of choice")
      if th.covers tg then IO.println s!"         {r.2}"
      else IO.println s!"         outside its domain (not counted for or against); the sheet's own answer: {r.2}"
  for a in th.answers do
    if !(targets.any (fun x => x.id == a.id)) then
      IO.println s!"  note: an answer names {a.id}, which is not a target"
    else if retiredTargets.any (fun x => x.id == a.id) then
      IO.println s!"  note: an answer names {a.id}, which is retired and no longer counts"
  IO.println ""
  IO.println "Answers by fit, in its own domains (only Derived counts):"
  for f in Fit.all do
    let here := (scopeTargets th).filterMap (fun tg => (th.answers.find? (fun a => a.id == tg.id)).bind (fun a =>
      if fitOf (verdict th tg (some a)).1 a tg.goal.isNumber tg.inferred == f then some a else none))
    let detail := Evidence.all.filterMap (fun e =>
      let n := (here.filter (fun a => a.evidence == e)).length
      if n == 0 then none else some s!"{n} {e.label}")
    let extra := if detail.isEmpty then "" else " (" ++ ", ".intercalate detail ++ ")"
    IO.println s!"  {f.label}: {here.length}{extra}"
  let answered := (scopeTargets th).filter (fun tg => th.answers.any (fun a => a.id == tg.id))
  IO.println s!"  no answer: {(scopeTargets th).length - answered.length}"
  IO.println s!"  outside its domain: {liveTargets.length - (scopeTargets th).length}"
  IO.println ""
  IO.println "Overlap tier (consistency requirements, not measurements; never counted in the score):"
  if th.unifies then
    for r in overlapTier do
      let w := match th.overlap.find? (fun a => a.id == r.id) with
        | none => "no answer"
        | some a => (overlapFit a).label ++ " (" ++ a.evidence.label ++ ")" ++ (if a.note.isEmpty then "" else "; " ++ a.note)
      IO.println s!"  {r.id} {r.title}: {w}"
  else
    IO.println "  not asked: the theory does not claim to unify everything"
  for a in th.overlap do
    if !(overlapTier.any (fun r => r.id == a.id)) then
      IO.println s!"  note: an overlap answer names {a.id}, which is not an overlap requirement"
  IO.println ""
  IO.println (headlineText th choiceFree)
  IO.println (wholeText th choiceFree)
  if !choiceFree.known then
    IO.println "Whether the proofs use the axiom of choice wasn't worked out: call `run` on the theory itself."
  IO.println s!"{met} of {liveTargets.length} targets met (derived)."
  if met == liveTargets.length then
    IO.println "Every target is met."
    return 0
  else
    IO.println s!"{liveTargets.length - met} still open, so the check fails, as it should until a theory meets them all."
    return 1

end RealityCheck
