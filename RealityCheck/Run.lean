import RealityCheck.Basic
import RealityCheck.Targets

/-!
# Reality Check: the run

`run th` prints every target with the theory's answer, then exits with 0 only if every target is met.
A target is met when the answer is `proved`, names at least one Lean theorem, and any number it
predicts lands inside the measured range. Until then the run fails, on purpose.

If the environment variable `REALITY_CHECK_JSON` names a file, the run also writes every target, answer and
verdict there as JSON, which `scripts/report.py` turns into a score page, a picture and a badge.
-/

namespace RealityCheck

/-- The check on a number: empty text when the goal has no number. -/
def numberCheck (g : Goal) (v : Option Int) : Bool × String :=
  match g, v with
  | .words, _ => (true, "")
  | .interval u _ _, none => (false, s!"no number given ({u})")
  | .interval u lo hi, some x =>
    if decide (Within lo hi x) then (true, s!"predicts {x} {u}, inside [{lo}, {hi}]")
    else (false, s!"predicts {x} {u}, outside [{lo}, {hi}]")

/-- Whether a theory meets one target, and a line saying where it stands. -/
def verdict (tg : Target) (a? : Option Answer) : Bool × String :=
  match a? with
  | none => (false, "no answer")
  | some a =>
    let num := numberCheck tg.goal a.value
    let proofOk := a.evidence == Evidence.proved && !a.proofs.isEmpty
    let names := if a.proofs.isEmpty then "" else
      " [" ++ ", ".intercalate (a.proofs.map (fun n => n.toString)) ++ "]"
    let parts := [a.evidence.label ++ names, num.2, a.note].filter (fun s => !s.isEmpty)
    (proofOk && num.1, "; ".intercalate parts)

/-! ## The JSON report (read by scripts/report.py) -/

def Evidence.key : Evidence → String
  | .proved => "proved"
  | .checked => "checked"
  | .partly => "partly"
  | .borrowed => "borrowed"
  | .forcedFit => "forcedFit"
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

def answerJson : Option Answer → String
  | none => "null"
  | some a =>
    let v := match a.value with
      | none => "null"
      | some x => toString x
    jobj [("evidence", jstr a.evidence.key), ("value", v),
          ("proofs", jlist (a.proofs.map (fun n => jstr n.toString))), ("note", jstr a.note)]

def targetJson (th : Theory) (tg : Target) : String :=
  let a? := th.answers.find? (fun a => a.id == tg.id)
  let r := verdict tg a?
  jobj [("id", jstr tg.id), ("area", jstr tg.area.key), ("observed", jstr tg.observed),
        ("measured", jstr tg.measured), ("via", jstr tg.via), ("goal", goalJson tg.goal),
        ("met", if r.1 then "true" else "false"), ("verdict", jstr r.2), ("answer", answerJson a?)]

def toJson (th : Theory) : String :=
  jobj [("theory", jstr th.name),
        ("about", jstr th.about),
        ("areas", jlist (Area.all.map (fun a => jobj [("key", jstr a.key), ("title", jstr a.title)]))),
        ("evidence", jlist (Evidence.all.map (fun e => jobj [("key", jstr e.key), ("label", jstr e.label)]))),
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
      let r := verdict tg (th.answers.find? (fun a => a.id == tg.id))
      if r.1 then met := met + 1
      let mark := if r.1 then "MET " else "OPEN"
      IO.println s!"  {mark} {tg.id}: {tg.observed}"
      IO.println s!"         {r.2}"
  for a in th.answers do
    if !(targets.any (fun x => x.id == a.id)) then
      IO.println s!"  note: an answer names {a.id}, which is not a target"
  IO.println ""
  IO.println "Answers by evidence:"
  for e in Evidence.all do
    let n := (th.answers.filter (fun a => a.evidence == e)).length
    IO.println s!"  {e.label}: {n}"
  IO.println s!"  no answer: {targets.length - th.answers.length}"
  IO.println ""
  IO.println s!"{met} of {targets.length} targets met."
  if met == targets.length then
    IO.println "Every target is met."
    return 0
  else
    IO.println s!"{targets.length - met} still open, so the check fails, as it should until a theory meets them all."
    return 1

end RealityCheck
