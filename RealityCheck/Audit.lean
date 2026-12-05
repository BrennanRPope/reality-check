import Lean

/-!
# Reality Check: the axiom audit

`#reality_check_audit`, written at the end of an answer sheet, checks every declaration the sheet makes, and
everything those declarations use, back through the theory's own library. It fails the sheet unless all of it rests
only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). So a met proof can't lean on
`sorry` (`sorryAx`), on `native_decide` (`Lean.ofReduceBool`), or on an `axiom` the theory wrote for itself. The
reusable run appends this line to a copy of every sheet before it scores it, so a sheet that leaves it out is
audited all the same.
-/

namespace RealityCheck

open Lean Elab Command

/-- The axioms a proof may rest on: Lean's three standard ones. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Check every declaration made in this file against the standard axioms. -/
syntax (name := auditCmd) "#reality_check_audit" : command

@[command_elab auditCmd] def elabAudit : CommandElab := fun _ => do
  let env ← getEnv
  let mut bad : Array MessageData := #[]
  let mut n : Nat := 0
  for (c, _) in env.constants.map₂.toList do
    if c.isInternal then continue
    n := n + 1
    let axs ← liftCoreM (collectAxioms c)
    let extra := axs.toList.filter (fun a => !standardAxioms.contains a)
    if !extra.isEmpty then bad := bad.push m!"{c} uses {extra}"
  if bad.isEmpty then
    logInfo m!"Reality Check audit: {n} declarations, all resting only on the standard axioms."
  else
    throwError m!"Reality Check audit failed: a sheet may rest only on propext, Classical.choice and Quot.sound \
      (no sorry, no native_decide, no axiom of its own).\n{MessageData.joinSep bad.toList "\n"}"

end RealityCheck
