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
-/

namespace Theories

open RealityCheck

def blank : Theory := { name := "Blank template (answers nothing)", answers := [] }

end Theories
