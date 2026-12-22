import RealityCheck.Provers

/-!
# A shared kit: steps that can be undone (for T4)

Plain facts about a step with an undoing, for any type of states, so a theory that has built its own step and its
own undoing can get the rest for free.

- `undo_iter`: undoing n times undoes n steps.
- `no_merge`, `every_state_reached`: such a step never merges two states and reaches every state, so it only
  relabels them.
- `undo_unique`: the undoing is unique.
- `compose`: two undoable steps in a row are undone by their undoings in the other order.
- `involution`: a step that is its own undoing (a flip, a swap, a reflection) is undoable.
- `two_sided`: the pair of facts goal T4 asks for, from an undoing on each side.
- `past_from_present`: two histories that agree now agreed at every earlier step: the present fixes the past.

Known mathematics. The kit hands over no model: goal T4 also asks that some state changes in a step, and for the
theory's own step, which this kit doesn't supply. For a two-step (second-order) update see
`RealityCheck/Reversible.lean`.
-/

namespace RealityCheck.Undo

open Lean.Grind Constructive

set_option linter.unusedSectionVars false

variable {α : Type}

/-- A step taken n times. -/
def iter (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_succ' (f : α → α) (n : Nat) (x : α) : iter f (n + 1) x = iter f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => show f (iter f (n + 1) x) = f (iter f n (f x)); rw [ih]

/-- Undoing n times undoes n steps. -/
theorem undo_iter (step back : α → α) (h : ∀ x, back (step x) = x) (n : Nat) (x : α) :
    iter back n (iter step n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ' back]; show iter back n (back (step (iter step n x))) = x; rw [h, ih]

/-- An undoable step never merges two states. -/
theorem no_merge (step back : α → α) (h : ∀ x, back (step x) = x) (x y : α) (e : step x = step y) : x = y := by
  have := congrArg back e; rw [h, h] at this; exact this

/-- And it reaches every state. -/
theorem every_state_reached (step back : α → α) (h : ∀ x, step (back x) = x) (y : α) : ∃ x, step x = y :=
  ⟨back y, h y⟩

/-- The undoing is unique. -/
theorem undo_unique (step back back' : α → α) (h : ∀ x, back (step x) = x) (h' : ∀ x, step (back' x) = x) :
    back = back' := by
  funext x
  have := h (back' x); rw [h'] at this; exact this

/-- Two undoable steps in a row are undone by their undoings in the other order. -/
theorem compose (f g fb gb : α → α) (hf : ∀ x, fb (f x) = x) (hg : ∀ x, gb (g x) = x) (x : α) :
    fb (gb (g (f x))) = x := by rw [hg, hf]

/-- A step that is its own undoing is undoable on both sides. -/
theorem involution (f : α → α) (h : ∀ x, f (f x) = x) : ∃ back : α → α, ∀ x, back (f x) = x ∧ f (back x) = x :=
  ⟨f, fun x => ⟨h x, h x⟩⟩

/-- The two facts goal T4 asks of an undoing. -/
theorem two_sided (step back : α → α) (h : ∀ x, back (step x) = x) (h' : ∀ x, step (back x) = x) :
    ∃ b : α → α, ∀ x, b (step x) = x ∧ step (b x) = x := ⟨back, fun x => ⟨h x, h' x⟩⟩

/-- The present fixes the past: two histories of an undoable step that agree at step n agree at every step up to
n. -/
theorem past_from_present (step back : α → α) (h : ∀ x, back (step x) = x) (H K : Nat → α)
    (hH : ∀ n, H (n + 1) = step (H n)) (hK : ∀ n, K (n + 1) = step (K n)) (n : Nat) (e : H n = K n) :
    ∀ m, m ≤ n → H m = K m := by
  induction n with
  | zero => intro m hm; have : m = 0 := by constructive_arith
            subst this; exact e
  | succ n ih =>
    intro m hm
    have e' : H n = K n := by
      rw [hH, hK] at e; exact no_merge step back h _ _ e
    by_cases q : m = n + 1
    · subst q; exact e
    · exact ih e' m (by constructive_arith)

end RealityCheck.Undo
