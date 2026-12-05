import RealityCheck

/-!
# A toy theory: the scorer's sanity check

Not a theory of anything. It exists to show that the scorer counts a target as met when, and only when, the rule
says it should. CI runs it on every push and expects exactly
**1 of the targets met**:

- T4, a statement target: the toy's one-bit system flips each step, and `t4_met` proves the step changes a state and can be undone.

Every other answer below is a trap that must stay open:

- G3, a number target: the toy's model predicts 1751000 microarcseconds, and `g3_met` proves that lies in the
  measured range. That used to meet it. But any theory can write a number into `predict`, so number goals now cap
  at adapted (Dec 5, 2026) until the check can see a number come out of the theory's own pieces.
- M11, two numbers (the electron's size bound and the proton's radius): written in and proved in range the same
  way. Until Dec 5, 2026 the target list didn't mark M11 as a number goal, so this would have met it.
- L1: marked proved and names a real theorem, but gives no proof of L1's goal. Naming a theorem used to be enough;
  now only a typed proof of the target's own goal counts.
- G4: marked proved, and the model predicts 4000 (outside the range), so no proof of G4's goal can exist.
- Q5: a theorem named, but checked by a script, not proved.
- M1 borrowed, M2 forced fit, M3 partly, T1 ruled out, each naming a theorem: none counts.

T4 also shows the limit: one toy piece can pass one goal. What stops a toy from passing many is that every goal is
about the same model, and that a model's pieces are there for readers to judge.
`examples/WrongProof.lean` shows the other half: a proof of one target's goal offered for another doesn't compile.
`examples/SorryProof.lean` shows a third: a proof that leans on `sorry` or `native_decide` fails the axiom audit.
-/

namespace RealityCheckToy

open RealityCheck

/-- A one-bit system that flips each step. -/
def bit : Thermo ratScalars :=
  { Hist := Unit, fromStart := fun _ => False, entropy := fun _ _ => 0, record := fun _ _ _ => False,
    eraseHeat := fun _ => 0, Micro := Bool, step := not }

def model : Model :=
  { thermo := some bit,
    predict := fun k => if k = "G3" then some 1751000 else if k = "G4" then some 4000
      else if k = "M11.electron" then some 1 else if k = "M11.proton" then some 8409 else none }

theorem g3_met : Statement .G3 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]

theorem m11_met : Statement .M11 model := by
  simp [Statement, Predicts, model, electronSizeRange, protonRadiusRange, range]

theorem t4_met : Statement .T4 model := by
  simp only [Statement, model, Goals.T4]
  exact ⟨⟨true, by show (!true) ≠ true; decide⟩, not, fun x => by cases x <;> exact ⟨rfl, rfl⟩⟩

/-- A real theorem with nothing to do with any target, used by the traps. -/
theorem unrelated : 1 + 1 = 2 := rfl

def theory : Theory := {
  name := "Toy theory (scorer sanity check)", model := model,
  met := [⟨.G3, g3_met⟩, ⟨.M11, m11_met⟩, ⟨.T4, t4_met⟩],
  answers := [
  { id := "G3", evidence := .proved, proofs := [``g3_met], note := "Should stay open, shown as adapted: a number written into predict isn't derived." },
  { id := "M11", evidence := .proved, proofs := [``m11_met], note := "Should stay open, shown as adapted: two numbers written into predict." },
  { id := "T4", evidence := .proved, proofs := [``t4_met], note := "Should be met: proved, with a typed proof." },
  { id := "L1", evidence := .proved, proofs := [``unrelated], note := "Should stay open: a theorem named, but no proof of L1's goal." },
  { id := "G4", evidence := .proved, proofs := [``unrelated], note := "Should stay open: the number is outside the range." },
  { id := "Q5", evidence := .checked, proofs := [``unrelated], note := "Should stay open: checked, not proved." },
  { id := "M1", evidence := .borrowed, proofs := [``unrelated], note := "Should stay open: borrowed." },
  { id := "M2", evidence := .forcedFit, proofs := [``unrelated], note := "Should stay open: forced fit." },
  { id := "M3", evidence := .partly, proofs := [``unrelated], note := "Should stay open: partly." },
  { id := "T1", evidence := .ruledOut, proofs := [``unrelated], note := "Should stay open: ruled out." }
] }

end RealityCheckToy

def main : IO UInt32 := RealityCheck.run RealityCheckToy.theory

#reality_check_audit
