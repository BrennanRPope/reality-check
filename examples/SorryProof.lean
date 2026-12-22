import RealityCheck

/-!
# A proof that cheats: the audit must reject it

Lean accepts a proof finished with `sorry` (with a warning) and one finished with `native_decide` (which trusts the
compiler), so both would type-check as met proofs. The axiom audit, `#reality_check_audit`, catches them: `sorry`
leaves `sorryAx` behind and `native_decide` leaves `Lean.ofReduceBool`. CI expects this file to fail with
"Reality Check audit failed".
-/

namespace RealityCheckCheat

open RealityCheck RealityCheck.Constructive

def bit : Thermo fractionScalars :=
  { Micro := Bool, step := not, micros := [true, false], cell := fun _ => 0, startCell := 0,
    eraseHeat := fun _ => 0 }

def model : Model := { thermo := some bit }

/-- Left unfinished: `sorry`. -/
theorem t4_cheat : Statement .T4 model := by
  sorry

/-- Finished by trusting the compiler. -/
theorem compiled : (2 : Nat) ^ 10 = 1024 := by native_decide

def theory : Theory := {
  name := "A cheating sheet", model := model, met := [⟨.T4, t4_cheat⟩],
  answers := [{ id := "T4", evidence := .proved, proofs := [``t4_cheat, ``compiled] }] }

end RealityCheckCheat

def main : IO UInt32 := RealityCheck.run RealityCheckCheat.theory

#reality_check_audit
