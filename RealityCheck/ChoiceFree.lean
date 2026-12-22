import RealityCheck.Basic

/-!
# Reality Check: which met targets need no choice

Every score has two figures: how many targets are met, and how many of those are met without the axiom of choice.
The second is worked out by Lean, never declared by the sheet. `run theory` asks for a `ChoiceFree theory`, and the
tactic `find_choice_free` builds it while the sheet compiles: it opens the theory's list of proofs and looks up the
axioms each one rests on, the same list `#print axioms` prints. A proof counts as choice-free when `Classical.choice`
is not on that list, for the proof and for the goal it proves (so for the theory's pieces too). A derived number also
needs its `Derived` entry to be free of choice.

A theory that sets `logic := .constructive` asks for the strict bar: here, a met proof that uses choice stops the
sheet from compiling, and the audit (`RealityCheck/Audit.lean`) checks everything else the sheet declares.
-/

namespace RealityCheck

/-- The targets of a theory whose proofs reach no choice. Only `find_choice_free` makes one. -/
structure ChoiceFree (th : Theory) where
  private mk ::
  /-- Whether Lean could open the theory's lists of proofs (it can whenever `run` is called on a theory itself). -/
  known : Bool
  /-- The ids proved without choice, for the theory's model or its exact one. -/
  proofs : List String
  /-- The keys of the derived numbers whose entries use no choice. -/
  numbers : List String

namespace ChoiceFree
open Lean Meta Elab Tactic

/-- Whether any constant in the expressions rests on the axiom of choice. -/
def usesChoice (es : Array Expr) : MetaM Bool := do
  for e in es do
    for c in e.getUsedConstants do
      if (← collectAxioms c).contains ``Classical.choice then return true
  return false

/-- Open a list given by a closed expression into its entries, each opened to its constructor. -/
partial def entries (l : Expr) (found : Array Expr := #[]) : MetaM (Array Expr) := do
  match (← whnf l).getAppFnArgs with
  | (``List.nil, _) => return found
  | (``List.cons, #[_, x, rest]) => entries rest (found.push (← whnf x))
  | _ => throwError "not a list Lean can open"

/-- The ids in a list of `Meets` entries: those proved without choice, and the others. -/
def sortProofs (l : Expr) : MetaM (Array Expr × Array Expr) := do
  let mut clean := #[]
  let mut other := #[]
  for x in ← entries l do
    let (``Meets.mk, #[_, i, p]) := x.getAppFnArgs | throwError "not a proof Lean can open"
    let i ← whnf i
    if ← usesChoice #[p, ← instantiateMVars (← inferType p)] then other := other.push i else clean := clean.push i
  return (clean, other)

/-- The keys in a list of `Derived` entries: those that use no choice, and the others. -/
def sortNumbers (l : Expr) : MetaM (Array Expr × Array Expr) := do
  let mut clean := #[]
  let mut other := #[]
  for d in ← entries l do
    let (``Derived.mk, #[_, inputs, key, formula, _, p]) := d.getAppFnArgs | throwError "not a number Lean can open"
    if ← usesChoice #[inputs, formula, p] then other := other.push key else clean := clean.push key
  return (clean, other)

/-- Builds the `ChoiceFree` record of a theory: see the top of this file. -/
syntax (name := findChoiceFree) "find_choice_free" : tactic

@[tactic findChoiceFree] def elabFindChoiceFree : Tactic := fun _ => do
  let g ← getMainGoal
  g.withContext do
    let (``ChoiceFree, #[th]) := (← whnfR (← instantiateMVars (← g.getType))).getAppFnArgs
      | throwError "find_choice_free: the goal is not `ChoiceFree theory`"
    let str := mkConst ``String
    let make (known : Expr) (proofs numbers : List Expr) : MetaM Unit := do
      g.assign (mkAppN (mkConst ``ChoiceFree.mk) #[th, known, ← mkListLit str proofs, ← mkListLit str numbers])
    if th.hasFVar then make (mkConst ``Bool.false) [] [] else
    try
      let (clean, other) ← sortProofs (mkApp (mkConst ``Theory.met) th)
      let (exact, _) ← sortProofs (mkApp (mkConst ``Theory.exactMet) th)
      let (numbers, otherNumbers) ← sortNumbers (mkApp (mkConst ``Theory.derived) th)
      let (exactNumbers, _) ← sortNumbers (mkApp (mkConst ``Theory.exactDerived) th)
      if (← whnf (mkApp (mkConst ``Theory.logic) th)).isConstOf ``Logic.constructive then
        unless other.isEmpty && otherNumbers.isEmpty do
          throwError "{th} sets `logic := .constructive`, and these entries use the axiom of choice:{indentD
            (MessageData.joinSep ((other ++ otherNumbers).toList.map fun e => m!"{e.constName?.map (·.getString!) |>.getD (toString e)}") ", ")}"
      make (mkConst ``Bool.true) ((clean ++ exact).toList.map (mkApp (mkConst ``TId.name))) (numbers ++ exactNumbers).toList
    catch e =>
      if (← whnf (mkApp (mkConst ``Theory.logic) th)).isConstOf ``Logic.constructive then throw e
      make (mkConst ``Bool.false) [] []

end ChoiceFree

/-- Whether a met target is met without choice: a proof of its goal, and its derived number if it has one. -/
def ChoiceFree.covers {th : Theory} (cf : ChoiceFree th) (tg : Target) : Bool :=
  cf.proofs.contains tg.id && (!tg.goal.isNumber || cf.numbers.contains tg.id)

end RealityCheck
