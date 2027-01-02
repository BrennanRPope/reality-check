import RealityCheck

/-!
# A sheet on the strict bar that breaks it

This theory sets `logic := .constructive`, so nothing in its sheet may use the axiom of choice. Its proof of T4 is
right but goes through excluded middle (`Classical.em`), which rests on choice. The sheet is turned down twice: the
audit names the proofs that use choice, and `run` won't score the theory. Leave out `logic := .constructive` and the
same sheet runs, with T4 met and marked as using choice; hand over `t4_plain`, which uses none, as the proof for an exact
copy of the model (`exactModel`, `exactMet`), and T4 counts as choice-free. CI checks all three.
-/

namespace RealityCheckChoice

open RealityCheck

/-- The toy theory's two-bit system: each step adds the second bit into the first, and an observer sees the first. -/
def bit : Thermo fractionScalars :=
  { Micro := Bool × Bool, step := fun x => (xor x.1 x.2, x.2), micros := [(false, false), (false, true)],
    cell := fun x => if x.1 then 1 else 0, startCell := 0, eraseHeat := fun _ => 0 }

def model : Model := { thermo := some bit }

/-- Two steps change nothing, the long way round: the first bit is `true` or it isn't. -/
theorem step_twice (x : Bool × Bool) : bit.step (bit.step x) = x :=
  (Classical.em (x.1 = true)).elim (fun _ => by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl)
    fun _ => by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl

theorem t4_met : Statement .T4 model :=
  ⟨by decide, ⟨1, by decide⟩, bit.step, fun x => ⟨step_twice x, step_twice x⟩⟩

/-- The same goal by the four cases of two bits: no choice. -/
theorem t4_plain : Statement .T4 model := by
  show Goals.T4 bit
  refine ⟨by decide, ⟨1, by decide⟩, bit.step, fun x => ?_⟩
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

def theory : Theory := {
  name := "A proof through excluded middle", model := model,
  logic := .constructive,
  met := [⟨.T4, t4_met⟩],
  answers := [{ id := "T4", evidence := .proved, proofs := [``t4_met] }] }

end RealityCheckChoice

def main : IO UInt32 := RealityCheck.run RealityCheckChoice.theory

#reality_check_audit
