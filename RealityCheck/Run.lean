import RealityCheck.Basic
import RealityCheck.Targets

/-!
# Reality Check: the run

`run th` prints every target with the theory's answer, then exits with 0 only if every target is met.
A target is met when the answer is `proved` and the theory's `met` list holds a proof of that target's goal for the
theory's model (Lean has already checked the proof's type). A target whose goal is a predicted number can't be met
yet: Lean checks the range, not that the number was derived, so a proved answer there shows as adapted. Until then the run fails, on purpose.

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
  | none =>
    -- M11's ranged number is the proton's radius, predicted under "M11.proton".
    match th.model.predict (tg.id ++ ".proton") with
    | some x => some x
    | none => a?.bind (·.value)

/-- The theory's `met` list holds a typed proof of this target's goal. -/
def hasProof (th : Theory) (tg : Target) : Bool := th.met.any (fun p => p.id.name == tg.id)

/-- A goal with a predicted number in it. Lean can check that a number lies in its range, but not that the theory
derived it: any theory can write the number into `predict`. So these targets cap at Adapted and can't be met until
the check can see the number come out of the theory's own pieces. -/
def Goal.isNumber : Goal → Bool
  | .interval .. => true
  | .words => false

/-- The coloured fit label an answer is shown with: `derived` only when the target is met, so the derived count is
always the score. A proved answer to a number goal shows as adapted. -/
def fitOf (met : Bool) (a : Answer) (capped : Bool := false) : Fit :=
  if a.evidence == Evidence.proved && capped then .adapted
  else if a.evidence == Evidence.proved && !met then .partlyDerived else a.evidence.fit

/-- Whether a theory meets one target, and a line saying where it stands. -/
def verdict (th : Theory) (tg : Target) (a? : Option Answer) : Bool × String :=
  match a? with
  | none => (false, if hasProof th tg then "a proof of the goal is given, but no answer" else "no answer")
  | some a =>
    let proved := a.evidence == Evidence.proved
    let pf := hasProof th tg
    let capped := tg.goal.isNumber
    let names := if a.proofs.isEmpty then "" else
      " [" ++ ", ".intercalate (a.proofs.map (fun n => n.toString)) ++ "]"
    let flag :=
      if proved && capped then "a number goal: Lean checks the range but not that the number was derived, so it caps at adapted"
      else if proved && !pf then "marked proved, but no proof of the goal is given"
      else if pf && !proved then "a proof of the goal is given, but the answer isn't marked proved"
      else ""
    let credit := if a.origin.isEmpty then "" else "originally from " ++ a.origin
    let parts := [(fitOf (proved && pf && !capped) a (proved && capped)).label ++ " (" ++ a.evidence.label ++ ")" ++ names, flag, numberText tg.goal (shownValue th tg a?), a.note, credit].filter
      (fun s => !s.isEmpty)
    (proved && pf && !capped, "; ".intercalate parts)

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

def Fit.key : Fit → String
  | .derived => "derived"
  | .partlyDerived => "partlyDerived"
  | .adapted => "adapted"
  | .unproven => "unproven"
  | .notYet => "notYet"
  | .ruledOut => "ruledOut"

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
  "".pushn '0' (4 - h.length) ++ String.mk h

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
          ("origin", jstr a.origin)]

def targetJson (th : Theory) (tg : Target) : String :=
  let a? := th.answers.find? (fun a => a.id == tg.id)
  let r := verdict th tg a?
  jobj [("id", jstr tg.id), ("area", jstr tg.area.key), ("observed", jstr tg.observed),
        ("measured", jstr tg.measured), ("via", jstr tg.via), ("test", jstr tg.test), ("goal", goalJson tg.goal),
        ("met", if r.1 then "true" else "false"), ("verdict", jstr r.2),
        ("fit", match a? with | none => "null" | some a => jstr (fitOf r.1 a tg.goal.isNumber).key),
        ("answer", answerJson (shownValue th tg a?) a?)]

def toJson (th : Theory) : String :=
  jobj [("theory", jstr th.name),
        ("about", jstr th.about),
        ("areas", jlist (Area.all.map (fun a => jobj [("key", jstr a.key), ("title", jstr a.title)]))),
        ("evidence", jlist (Evidence.all.map (fun e => jobj [("key", jstr e.key), ("label", jstr e.label),
          ("fit", jstr e.fit.key)]))),
        ("fits", jlist (Fit.all.map (fun f => jobj [("key", jstr f.key), ("label", jstr f.label),
          ("means", jstr f.means)]))),
        ("targets", jlist (targets.map (targetJson th)))] ++ "\n"

def run (th : Theory) : IO UInt32 := do
  if let some path := (← IO.getEnv "REALITY_CHECK_JSON") then
    if !path.isEmpty then IO.FS.writeFile path (toJson th)
  IO.println s!"Reality Check: {th.name}, against {targets.length} targets"
  let mut met := 0
  for ar in Area.all do
    IO.println ""
    IO.println s!"== {ar.title}"
    for tg in targets.filter (fun x => x.area == ar) do
      let r := verdict th tg (th.answers.find? (fun a => a.id == tg.id))
      if r.1 then met := met + 1
      let mark := if r.1 then "MET " else "OPEN"
      IO.println s!"  {mark} {tg.id}: {tg.observed}"
      IO.println s!"         {r.2}"
  for a in th.answers do
    if !(targets.any (fun x => x.id == a.id)) then
      IO.println s!"  note: an answer names {a.id}, which is not a target"
  IO.println ""
  IO.println "Answers by fit (only Derived counts):"
  for f in Fit.all do
    let here := targets.filterMap (fun tg => (th.answers.find? (fun a => a.id == tg.id)).bind (fun a =>
      if fitOf (verdict th tg (some a)).1 a tg.goal.isNumber == f then some a else none))
    let detail := Evidence.all.filterMap (fun e =>
      let n := (here.filter (fun a => a.evidence == e)).length
      if n == 0 then none else some s!"{n} {e.label}")
    let extra := if detail.isEmpty then "" else " (" ++ ", ".intercalate detail ++ ")"
    IO.println s!"  {f.label}: {here.length}{extra}"
  let answered := targets.filter (fun tg => th.answers.any (fun a => a.id == tg.id))
  IO.println s!"  no answer: {targets.length - answered.length}"
  IO.println ""
  IO.println s!"{met} of {targets.length} targets met (derived)."
  if met == targets.length then
    IO.println "Every target is met."
    return 0
  else
    IO.println s!"{targets.length - met} still open, so the check fails, as it should until a theory meets them all."
    return 1

end RealityCheck
