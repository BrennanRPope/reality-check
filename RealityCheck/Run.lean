import RealityCheck.Basic
import RealityCheck.Targets

/-!
# Reality Check: the run

`run th` prints every target with the theory's answer, then exits with 0 only if every target is met.
A target is met when the answer is `proved`, names at least one Lean theorem, and any number it
predicts lands inside the measured range. Until then the run fails, on purpose.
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

def run (th : Theory) : IO UInt32 := do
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
