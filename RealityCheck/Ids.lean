import RealityCheck.Derive
import RealityCheck.Targets

/-!
# Reality Check: the target ids agree everywhere they are written

A target's id is written in four places: the `TId` type and `TId.name` (Goals.lean), the list `TId.all` the runner
looks ids up in (Derive.lean), the target list (Targets.lean), and, for a derived number, the window `range` the
goal checks against (Goals.lean), which repeats the window Targets.lean shows. These checks make the build fail
when one of them is left behind, so a new target can't be added in one place and forgotten in another.
-/

namespace RealityCheck

/-- Every target id is in `TId.all`, so the runner can find each one by name. -/
theorem TId.mem_all (i : TId) : i ∈ TId.all := by
  cases i <;> decide

/-- The runner's ids are the target list's ids, in the same order. -/
theorem TId.all_names_are_the_targets : TId.all.map TId.name = targets.map Target.id := by
  decide

/-- The window a derived-number target's goal checks, `range`, is the window the target list shows; a target that
isn't a derived number has no window. -/
def rangeAgrees (i : TId) : Bool :=
  match targets.find? (fun tg => tg.id == i.name) with
  | some tg => match tg.goal with
    | .interval _ lo hi => decide (range i = (lo, hi))
    | .words => decide (range i = (0, 0))
  | none => false

set_option maxRecDepth 16384 in
theorem range_agrees_with_targets : TId.all.all rangeAgrees = true := by
  decide

end RealityCheck
