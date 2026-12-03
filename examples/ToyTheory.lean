import RealityCheck

/-!
# A toy theory: the scorer's sanity check

Not a theory of anything. It exists to show that the scorer counts a target as met when, and only when,
the rule says it should (Brennan, Dec 3, 2026: "Run the sanity check"). CI runs it on every push and expects
exactly **1 of the targets met**: G3, whose answer is proved, names a real Lean theorem, and predicts a number
inside the measured range. Every other answer below is a trap that must stay open:

- G4: proved, with a theorem, but the number is outside the measured range.
- L1: marked proved, but names no theorem.
- Q5: checked by a script, with a theorem named. Only proved counts.
- M1: borrowed, with a theorem. M2: forced fit, with a theorem. M3: partly, with a theorem.
- T1: ruled out, with a theorem.
- K3: proved with a theorem, but no number given for a target that asks for one.

What the scorer cannot check: that a named theorem says what the target says. For a target stated in words,
any real theorem passes the name check, so a "proved" label is the theory's own claim, for readers to judge.
G3 here is an interval target, so its theorem really is the target's proposition.
-/

namespace RealityCheckToy

open RealityCheck

/-- The toy's prediction for G3 (microarcseconds) lies in the measured range: the target's own proposition. -/
theorem g3_within : Within 1750800 1751500 1751000 := ⟨by omega, by omega⟩

/-- A real theorem with nothing to do with any target, used by the traps. -/
theorem unrelated : 1 + 1 = 2 := rfl

def theory : Theory := { name := "Toy theory (scorer sanity check)", answers := [
  { id := "G3", evidence := .proved, value := some 1751000, proofs := [``g3_within],
    note := "Should be met: proved, theorem named, number in range." },
  { id := "G4", evidence := .proved, value := some 4000, proofs := [``unrelated],
    note := "Should stay open: number outside the range." },
  { id := "L1", evidence := .proved, note := "Should stay open: no theorem named." },
  { id := "Q5", evidence := .checked, proofs := [``unrelated], note := "Should stay open: checked, not proved." },
  { id := "M1", evidence := .borrowed, proofs := [``unrelated], note := "Should stay open: borrowed." },
  { id := "M2", evidence := .forcedFit, proofs := [``unrelated], note := "Should stay open: forced fit." },
  { id := "M3", evidence := .partly, proofs := [``unrelated], note := "Should stay open: partly." },
  { id := "T1", evidence := .ruledOut, proofs := [``unrelated], note := "Should stay open: ruled out." },
  { id := "K3", evidence := .proved, proofs := [``unrelated], note := "Should stay open: no number given." }
] }

end RealityCheckToy

def main : IO UInt32 := RealityCheck.run RealityCheckToy.theory
