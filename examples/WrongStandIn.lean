import RealityCheck

/-!
# A stand-in that shows other numbers

A model may be marked `@[implemented_by]` a stand-in the run computes with, as models on real numbers must be. Here
the stand-in predicts a number the model doesn't. The audit turns the sheet down.
-/

namespace RealityCheckWrongStandIn

open RealityCheck

def standIn : Model := { predict := fun k => if k = "G3" then some 1751000 else none }

@[implemented_by standIn]
def model : Model := {}

def theory : Theory := { name := "Wrong stand-in", model := model, answers := [] }

end RealityCheckWrongStandIn

#reality_check_audit
