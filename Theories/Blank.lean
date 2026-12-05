import RealityCheck.Basic

/-!
# The blank theory: a template

It answers nothing, so every target is open. Copy this file to plug in a theory: give one `Answer` per
target id you can speak to. For example:

    { id := "L1", evidence := .proved, proofs := [``MyTheory.top_speed],
      note := "velocity addition caps at c" }
    { id := "G4", evidence := .checked, value := some 4298, note := "script in my repo" }

Theorem names go in double backticks, so the file stops compiling if one doesn't exist. To meet a target, also
hand over your pieces in `model` and put a proof of the target's goal in `met` (see examples/ToyTheory.lean).

Declare the domains your theory claims to cover with `domains := [.gravity, .motion]` (the list is in
docs/DOMAINS.md): the theory is then graded on the targets in those domains, and the rest are shown as outside
its domain. A sheet that declares none, like this one, is graded on the whole list. A theory that claims to unify
everything sets `unifies := true`: it is graded on every domain and asked for the overlap tier, answered in
`overlap := [{ id := "O1", evidence := .notYet }, ...]`.
-/

namespace Theories

open RealityCheck

def blank : Theory := { name := "Blank template (answers nothing)", answers := [] }

end Theories
