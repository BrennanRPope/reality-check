import RealityCheck

/-!
# Met with choice, and proved again without it

Not a theory. A theory whose model needs numbers only choice gives it can hand over an exact copy of the model beside it
(`exactModel`), with proofs of the same goals there (`exactMet`) and its derived numbers there (`exactDerived`). A target the model meets
counts as choice-free when the copy's proofs use no choice.

Here the two models are the same one, and only the proofs differ: each proof for the model goes through excluded middle
(`Classical.em`), which rests on choice, and each proof for the copy doesn't. CI expects **T4 and K7 met, and both choice-free**; without
the line `exactDerived` only T4 is, since a number needs both its proof and its formula's; and without the copy neither is.
The pieces are toys: T4's two-bit system is the one in `examples/ToyTheory.lean`, and K7's formula is typed in.
-/

namespace RealityCheckExactCopy

open RealityCheck Constructive

def inputs : List Input := [
  { name := "T0", quantity := "T_CMB_today", num := 272548, den := 100, unit := "mK", source := "COBE FIRAS and others (Fixsen 2009)" },
  { name := "z", quantity := "z_PKS1830_absorber", num := 89, den := 100, source := "Muller et al. (2013)" } ]

/-- Two bits: each step adds the second into the first, and an observer sees the first. -/
def bit : Thermo fractionScalars :=
  { Micro := Bool × Bool, step := fun x => (xor x.1 x.2, x.2), micros := [(false, false), (false, true)],
    cell := fun x => if x.1 then 1 else 0, startCell := 0, eraseHeat := fun _ => 0 }

def model : Model := { thermo := some bit, predict := fun k => if k = "K7" then some 5151 else none }

open Formula in
/-- Today's temperature times 1 + z, in millikelvin. -/
def warmer : Formula := .mul (.input "T0") (.add (.nat 1) (.input "z"))

/-- Any proved statement, proved again the long way round: something holds or it doesn't. This is where choice comes in. -/
theorem long_way_round {p : Prop} (h : p) : p := (Classical.em p).elim id fun _ => h

theorem t4_plain : Statement .T4 model := by
  show Goals.T4 bit
  refine ⟨by decide, ⟨1, by decide⟩, bit.step, fun x => ?_⟩
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

theorem k7_plain : Statement .K7 model := NumGoal.of 5151 rfl (by decide)

theorem value_plain :
    ∃ x : Fraction, Formula.Eval (inputEnv fractionScalars inputs) warmer x ∧ InRange (sc := fractionScalars) "K7" x := by
  refine ⟨_, .mul (.input rfl) (.add .nat (.input rfl)), ?_⟩
  exact InRange.of (4880, 5280) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))

theorem t4_choice : Statement .T4 model := long_way_round t4_plain
theorem k7_choice : Statement .K7 model := long_way_round k7_plain

/-- What the list of derived numbers asks of K7's entry. The two proofs of it are theorems with names of their own, because inside one
definition Lean keeps a single proof of each statement, and the model and its copy say the same one here. -/
def Lands : Prop :=
  ∃ env, InputsWithin fractionScalars inputs env ∧ ∃ x : Fraction, Formula.Eval env warmer x ∧ InRange (sc := fractionScalars) "K7" x
theorem lands_plain : Lands := Derived.atDeclared value_plain
theorem lands_choice : Lands := long_way_round lands_plain

def theory : Theory := {
  name := "Met with choice, and again without", model := model, inputs := inputs,
  met := [⟨.T4, t4_choice⟩, ⟨.K7, k7_choice⟩],
  derived := [{ key := "K7", formula := warmer, note := "T₀·(1 + z), in millikelvin", proof := lands_choice }],
  exactModel := model,
  exactMet := [⟨.T4, t4_plain⟩, ⟨.K7, k7_plain⟩],
  exactDerived := [{ key := "K7", formula := warmer, note := "T₀·(1 + z), in millikelvin", proof := lands_plain }],
  answers := [
  { id := "T4", evidence := .proved, proofs := [``t4_choice, ``t4_plain] },
  { id := "K7", evidence := .proved, value := some 5151, proofs := [``lands_choice, ``lands_plain], built := "a test: the formula is typed in" } ] }

end RealityCheckExactCopy

def main : IO UInt32 := RealityCheck.run RealityCheckExactCopy.theory

#reality_check_audit
