import RealityCheck

/-!
# A proof offered for the wrong target: must not compile

CI compiles this file and expects it to fail. The proof shows T4's goal (the toy's step can be undone) but is
offered for L1. Lean rejects it, because `Meets` asks for a proof of exactly the named target's statement.
-/

namespace RealityCheckWrongProof

open RealityCheck

def bit : Thermo fractionScalars :=
  { Micro := Bool, step := not, micros := [true, false], cell := fun _ => 0, startCell := 0,
    eraseHeat := fun _ => 0 }

def model : Model := { thermo := some bit }

theorem t4 : Statement .T4 model := ⟨⟨true, by show (!true) ≠ true; decide⟩, not, fun x => by cases x <;> exact ⟨rfl, rfl⟩⟩

def theory : Theory := { name := "Wrong proof", model := model, met := [⟨.L1, t4⟩], answers := [] }

end RealityCheckWrongProof
