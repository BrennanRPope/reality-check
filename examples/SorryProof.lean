import RealityCheck

/-!
# A proof that cheats: the audit must reject it

Lean accepts a proof finished with `sorry` (with a warning) and one finished with `native_decide` (which trusts the
compiler), so both would type-check as met proofs. The axiom audit, `#reality_check_audit`, catches them: `sorry`
leaves `sorryAx` behind and `native_decide` leaves `Lean.ofReduceBool`. CI expects this file to fail with
"Reality Check audit failed".
-/

namespace RealityCheckCheat

open RealityCheck

def bit : Thermo ratScalars :=
  { Hist := Unit, fromStart := fun _ => False, entropy := fun _ _ => 0, record := fun _ _ _ => False,
    eraseHeat := fun _ => 0, Micro := Bool, step := not }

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
