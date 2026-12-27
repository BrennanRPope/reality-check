import RealityCheck.Basic

/-!
# Reality Check: the axiom audit

`#reality_check_audit`, written at the end of an answer sheet, checks every declaration the sheet makes, and
everything those declarations use, back through the theory's own library. It fails the sheet unless all of it rests
only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). So a met proof can't lean on
`sorry` (`sorryAx`), on `native_decide` (`Lean.ofReduceBool`), or on an `axiom` the theory wrote for itself. The
reusable run appends this line to a copy of every sheet before it scores it, so a sheet that leaves it out is
audited all the same.

It also checks stand-ins. Lean can't run a model on real numbers, so such a model is marked `@[implemented_by]` one the
run can compute with (`Model.runPart`). The audit fails unless the two agree by definition on everything the run reads,
for every model the sheet makes or imports; a theory itself may have no stand-in. It reads what is declared as
a `Model` or a `Theory`, so a stand-in on a helper those call isn't seen. This catches honest slips; it isn't a guard
against someone set on getting round it.

A theory that sets `logic := .constructive` is held to a stricter bar: the audit then fails its sheet if any
declaration reaches `Classical.choice`. Programs that print (`main`) and functions that make text are left out of
that check, because core Lean's own text functions use choice and nothing about physics rests on them.

The library holds itself to the same bar. `#reality_check_audit_kits` checks that no goal, default number or shared
kit in the core layer reaches choice, apart from what is said about core Lean's `Rat`, whose arithmetic core Lean
proves with choice. The calculus layer stands on Mathlib, which uses choice, and is outside that check.
-/

namespace RealityCheck

open Lean Elab Command

/-- The axioms a proof may rest on: Lean's three standard ones. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

namespace Audit

/-- What a declaration of this type hands back, once its inputs are given. -/
partial def result : Expr → Expr
  | .forallE _ _ b _ => result b
  | .mdata _ e => result e
  | e => e.getAppFn

/-- Whether a declaration is a program or makes text: it runs in `IO`, works on Lean itself (its expressions and
monads, but not `Lean.Grind`'s algebra), or hands back a `String` or a `Format`. -/
def isProgramOrText (type : Expr) : Bool :=
  match result type with
  | .const n _ => [``String, ``Std.Format, ``Repr, ``ToString, ``IO, ``EIO, ``BaseIO].contains n || isMeta type
  | _ => isMeta type
where
  isMeta (type : Expr) : Bool :=
    type.getUsedConstants.any fun c => (`Lean).isPrefixOf c && !(`Lean.Grind).isPrefixOf c && !(``Name).isPrefixOf c

/-- Whether a declaration is left out of the check on choice: a program, a function that makes text, or the case split
Lean compiles for one of those (`program.match_1`, whose own type doesn't say what it serves). -/
def leftOut (env : Environment) (c : Name) : Bool :=
  let program (c : Name) := (env.find? c).any (isProgramOrText ·.type)
  program c || (Meta.isMatcherCore env c && program c.getPrefix)

/-- Whether a declaration speaks of core Lean's `Rat`. -/
def aboutRat (info : ConstantInfo) : Bool :=
  let cs := info.type.getUsedConstants ++ (info.value?.map (·.getUsedConstants)).getD #[]
  cs.any fun c => c == ``Rat || c == ``ratScalars

/-- The declarations among these that reach the axiom of choice. -/
def reachChoice (names : Array Name) : CoreM (Array Name) :=
  names.filterM fun c => return (← collectAxioms c).contains ``Classical.choice

/-- The theories declared in this file that ask for the strict bar. -/
def strictTheories (names : Array Name) : TermElabM (Array Name) := do
  let env ← getEnv
  names.filterM fun c => do
    let some info := env.find? c | return false
    unless info.type.isConstOf ``Theory do return false
    return (← Meta.whnf (mkApp (mkConst ``Theory.logic) (mkConst c))).isConstOf ``Logic.constructive

/-- The models and theories, made here or imported, that the run swaps for a stand-in it can't trust: a model whose
stand-in isn't its own `runPart`, or a whole theory. -/
def wrongStandIns : MetaM (Array MessageData) := do
  let env ← getEnv
  let readByRun := env.constants.fold (init := #[]) fun found c info =>
    if info.type.isConstOf ``Model || info.type.isConstOf ``Theory then found.push (c, info.type) else found
  let mut wrong := #[]
  for (c, type) in readByRun do
    let some standIn := Compiler.getImplementedBy? env c | continue
    let agree ← if type.isConstOf ``Model then
      Meta.isDefEq (mkApp (mkConst ``Model.runPart) (mkConst c)) (mkConst standIn) else pure false
    unless agree do wrong := wrong.push m!"{c} runs as {standIn}"
  return wrong

end Audit

/-- Check every declaration made in this file against the standard axioms. -/
syntax (name := auditCmd) "#reality_check_audit" : command

@[command_elab auditCmd] def elabAudit : CommandElab := fun _ => do
  let env ← getEnv
  let names := (env.constants.map₂.toList.map (·.1)).toArray.filter (!·.isInternal)
  let mut bad : Array MessageData := #[]
  for c in names do
    let axs ← liftCoreM (collectAxioms c)
    let extra := axs.toList.filter (fun a => !standardAxioms.contains a)
    if !extra.isEmpty then bad := bad.push m!"{c} uses {extra}"
  let mut problems : Array MessageData := #[]
  if !bad.isEmpty then
    problems := problems.push m!"a sheet may rest only on propext, Classical.choice and Quot.sound \
      (no sorry, no native_decide, no axiom of its own).\n{MessageData.joinSep bad.toList "\n"}"
  let strict ← liftTermElabM (Audit.strictTheories names)
  if !strict.isEmpty then
    let checked := names.filter (!Audit.leftOut env ·)
    let choice ← liftCoreM (Audit.reachChoice checked)
    if !choice.isEmpty then
      problems := problems.push m!"{strict.toList} set `logic := .constructive`, so nothing in the sheet may use the \
        axiom of choice (Classical.choice), and these do:\n{MessageData.joinSep (choice.toList.map toMessageData) "\n"}"
  let wrong ← liftTermElabM Audit.wrongStandIns
  if !wrong.isEmpty then
    problems := problems.push m!"the run may compute only with a model's own predicted numbers (`Model.runPart`), \
      and these run as something else:\n{MessageData.joinSep wrong.toList "\n"}"
  if !problems.isEmpty then
    throwError m!"Reality Check audit failed: {MessageData.joinSep problems.toList "\nAnd: "}"
  else if strict.isEmpty then
    logInfo m!"Reality Check audit: {names.size} declarations, all resting only on the standard axioms."
  else
    logInfo m!"Reality Check audit: {names.size} declarations, all resting only on propext and Quot.sound, \
      without the axiom of choice (programs and text aside)."

/-- Check Reality Check's own declarations (the goals, the runner and every shared kit) against the standard
axioms, and the core layer's against the axiom of choice too. CI runs it, so a kit a theory cites can't itself lean
on `sorry`, `native_decide` or an added axiom, and can't take a proof's choice-free mark away. -/
syntax (name := auditKitsCmd) "#reality_check_audit_kits" : command

@[command_elab auditKitsCmd] def elabAuditKits : CommandElab := fun _ => do
  let env ← getEnv
  let mut bad : Array MessageData := #[]
  let names : Array Name := env.constants.fold (init := #[]) fun acc c _ =>
    if c.isInternal || !(`RealityCheck).isPrefixOf c then acc else acc.push c
  for c in names do
    let axs ← liftCoreM (collectAxioms c)
    let extra := axs.toList.filter (fun a => !standardAxioms.contains a)
    if !extra.isEmpty then bad := bad.push m!"{c} uses {extra}"
  -- `Target.inferred` reads the first word of a text; it is about how a page is written, not about any goal
  let core := names.filter fun c => (env.getModuleIdxFor? c).any (fun i =>
      (`RealityCheck).isPrefixOf (env.header.moduleNames[i.toNat]!) && env.header.moduleNames[i.toNat]! != `RealityCheck.Run)
    && !Audit.leftOut env c && !(env.find? c).any Audit.aboutRat && c != ``Target.inferred
  let choice ← liftCoreM (Audit.reachChoice core)
  bad := bad ++ choice.map fun c => m!"{c} uses the axiom of choice, which the core layer does without"
  if bad.isEmpty then
    logInfo m!"Reality Check kit audit: {names.size} declarations, all resting only on the standard axioms; \
      {core.size} in the core layer, none using the axiom of choice."
  else
    throwError m!"Reality Check kit audit failed:\n{MessageData.joinSep bad.toList "\n"}"

end RealityCheck
