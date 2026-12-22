import RealityCheck

/-!
# A number derived from declared inputs: the scorer's second sanity check

Not a theory. It tests the one way a number goal can be met (`RealityCheck/Derive.lean`). CI expects **G3's goal
to be met in Lean** and **no target to count**:

- G3, light bending at the Sun's limb. The sheet declares four inputs (the Sun's GM, the speed of light, the Sun's
  radius and π), writes the bending as the formula 4·GM/(c²·R) turned into microarcseconds, and proves in Lean
  that the formula's value at those inputs lies in the measured range. None of the inputs is a measurement of
  light bending, so the goal is met. It still doesn't count: the formula is typed in, and since the review of
  Dec 8, 2026 a derived number counts only when the answer says where the formula is built from the theory's
  own starting points (`Answer.built`). This sheet builds nothing, so G3 shows as adapted, "met in Lean, pieces
  written in". (The formula is general relativity's; [Theories/GeneralRelativity.lean](../Theories/GeneralRelativity.lean)
  is the sheet that has to earn it.)

Three traps must stay open, each shown as adapted:

- G4: a formula with no input in it, only the literal 4298. A number written in.
- G8: the formula uses an input whose quantity is the target's own measurement (declared with quantity `G8`).
- N1: the number is only written into `predict`, with no formula at all.
-/

namespace RealityCheckDerived

open RealityCheck RealityCheck.Constructive

def inputs : List Input := [
  { name := "GM_sun", quantity := "GM_sun", num := 132712440018, den := 1, unit := "10⁹ m³/s²",
    source := "Solar mass parameter from planetary ephemerides (IAU 2015 nominal value)" },
  { name := "c", quantity := "c", num := 299792458, unit := "m/s", source := "Exact by definition of the metre (SI, 1983)" },
  { name := "R_sun", quantity := "R_sun", num := 695700000, unit := "m",
    source := "Solar radius from helioseismology (IAU 2015 nominal value; Haberreiter et al. 2008)" },
  { name := "pi", quantity := "pi", num := 314159265358979, den := 100000000000000, source := "mathematics" },
  { name := "gpb", quantity := "G8", num := 372, unit := "tenths of a milliarcsecond per year",
    source := "Gravity Probe B (Everitt et al. 2011): the target's own measurement, so it can't be used for G8" } ]

def model : Model :=
  { predict := fun k => if k = "G3" then some 1751170 else if k = "G4" then some 4298
      else if k = "G8" then some 372 else if k = "N1" then some 137035999100 else none }

open Formula in
/-- 4·GM/(c²·R) radians, in microarcseconds: times 180·3600·10⁶/π. GM is declared in units of 10⁹ m³/s². -/
def bending : Formula :=
  .div (.mul (.mul (.mul (.nat 4) (.mul (.input "GM_sun") (.nat 1000000000))) (.nat 648000)) (.nat 1000000))
    (.mul (.mul (.pow (.input "c") 2) (.input "R_sun")) (.input "pi"))

theorem g3_number : Statement .G3 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]
theorem g4_number : Statement .G4 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]
theorem g8_number : Statement .G8 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]
theorem n1_number : Statement .N1 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]

theorem g3_value :
    ∃ x : Fraction, Formula.Eval (inputEnv fractionScalars inputs) bending x ∧ InRange (sc := fractionScalars) "G3" x := by
  refine ⟨_, .over (.mul (.mul (.mul .nat (.mul (.input rfl) .nat)) .nat) .nat)
    (.mul (.mul (.pow (.input rfl)) (.input rfl)) (.input rfl)) ?_, ?_⟩
  · exact fracNe _ _ (by decide +kernel)
  · exact InRange.of (1750750, 1751450) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))

theorem g4_value :
    ∃ x : Fraction, Formula.Eval (inputEnv fractionScalars inputs) (.nat 4298) x ∧ InRange (sc := fractionScalars) "G4" x :=
  ⟨_, .nat, InRange.of (4297, 4299) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))⟩

theorem g8_value :
    ∃ x : Fraction, Formula.Eval (inputEnv fractionScalars inputs) (.input "gpb") x ∧ InRange (sc := fractionScalars) "G8" x :=
  ⟨_, .input rfl, InRange.of (228, 516) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))⟩

def theory : Theory := {
  name := "Derived-number check (scorer sanity check)", model := model, inputs := inputs,
  met := [⟨.G3, g3_number⟩, ⟨.G4, g4_number⟩, ⟨.G8, g8_number⟩, ⟨.N1, n1_number⟩],
  derived := [
    { key := "G3", formula := bending, note := "4GM/(c²R), in microarcseconds", proof := Derived.atDeclared g3_value },
    { key := "G4", formula := .nat 4298, note := "a literal", proof := Derived.atDeclared g4_value },
    { key := "G8", formula := .input "gpb", note := "the measurement itself", proof := Derived.atDeclared g8_value } ],
  answers := [
  { id := "G3", evidence := .proved, proofs := [``g3_value], note := "The goal is met: a formula in declared inputs, none of them a light-bending measurement, proved to land in the range. It doesn't count, because nothing here builds the formula." },
  { id := "G4", evidence := .proved, proofs := [``g4_value], note := "Should stay open, shown as adapted: the formula uses no input." },
  { id := "G8", evidence := .proved, proofs := [``g8_value], note := "Should stay open, shown as adapted: the formula uses the target's own measurement." },
  { id := "N1", evidence := .proved, proofs := [``n1_number], note := "Should stay open, shown as adapted: written into predict, no formula." }
] }

end RealityCheckDerived

def main : IO UInt32 := RealityCheck.run RealityCheckDerived.theory

#reality_check_audit
