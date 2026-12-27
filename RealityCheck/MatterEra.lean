import RealityCheck.Slope

/-!
# In the matter era a ripple grows in step with the universe

Take an even, flat universe of matter alone (Einstein and de Sitter 1932, the matter era of ΛCDM), with time read as
conformal time η, the distance light has covered. The picture: its size a(η) is a parabola, η², and a small ripple in its
matter is the same parabola drawn smaller, c·η². So one curve carries both, and two facts about it settle everything here:
it is 2η steep (`Slope.hasSlope_square`) and it bends by 2 (`Slope.bends_square`).

- **The size solves Friedmann's equation for matter,** (a′)² = 4a: the steepness squared is (2η)² = 4η² (`friedmann`). The 4
  is a choice of units; the equation has 8πGρa³/3 there, a fixed number for matter.
- **The ripple solves the growth equation,** δ″ + ℋδ′ = (3/2)·ℋ²·δ with ℋ = a′/a (Peebles 1980, §10; Dodelson, Modern
  Cosmology, ch. 7, for ripples well inside the horizon). Here ℋ is 2/η, so twice each side is 4c + 8c and 12c
  (`growing_mode`).

**What is put in by hand:** both equations (general relativity's results for an even universe and for a small ripple in
it), and leaving out radiation and the cosmological constant. **What is worked out:** that the parabola and its smaller
copy solve them. The equation has a second solution, η⁻³, which dies away; that the growing one is what is left is not
shown here.

Known physics and mathematics; it hands over no model and meets no target. Core Lean only, no choice.
-/

namespace RealityCheck.MatterEra

open Lean.Grind Constructive ConstructiveOrderedField Slope

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]

/-- The size of a universe of matter alone at conformal time η, 1 at η = 1. -/
def scale (η : α) : α := η * η

/-- The size a solves Friedmann's equation for matter alone at η. In plain words: the square of how fast the universe
stretches is four times its size. Formally: a has a slope s at η, and s² = 4a(η). -/
def SolvesFriedmann (a : α → α) (η : α) : Prop := ∃ s, HasSlope a η s ∧ s * s = 4 * a η

/-- The ripple δ solves the growth equation at η, in a universe of size a. In plain words: matter's own pull makes the
ripple bend upward, and the stretching holds it back. Formally: δ″ + ℋδ′ = (3/2)·ℋ²·δ at η, said doubled, where ℋ is the
rate of stretching, a·ℋ = a′. -/
def GrowsAt (a δ : α → α) (η : α) : Prop :=
  ∃ a' H δ' δ'', HasSlope a η a' ∧ HasSlope δ η δ' ∧ Bends δ η δ'' ∧ a η * H = a' ∧
    2 * (δ'' + H * δ') = 3 * (H * H) * δ η

/-- **Matter's universe is a parabola.** Its size η² solves Friedmann's equation for matter at every time. -/
theorem friedmann (η : α) : SolvesFriedmann scale η := by
  refine ⟨2 * η, hasSlope_square η, ?_⟩
  show 2 * η * (2 * η) = 4 * (η * η)
  constructive_ring

/-- **A ripple in step with the size grows as the growth equation says.** Any δ that is a fixed number c times the size
solves it at every time apart from 0, when the universe has no size to divide by. -/
theorem growing_mode {δ : α → α} {c η : α} (ripple : ∀ y, δ y = scale y * c) (hη : Apart η 0) : GrowsAt scale δ η := by
  obtain rfl : δ = fun y => y * y * c := funext ripple
  obtain ⟨t, ht⟩ := exists_inverse hη
  refine ⟨2 * η, 2 * t, 2 * η * c, 2 * c, hasSlope_square η, (hasSlope_square η).scaled c, (bends_square η).scaled c,
    ?_, ?_⟩
  · show η * η * (2 * t) = 2 * η
    calc η * η * (2 * t) = 2 * η * (η * t) := by constructive_ring
      _ = 2 * η := by rw [ht]; constructive_ring
  · show 2 * (2 * c + 2 * t * (2 * η * c)) = 3 * (2 * t * (2 * t)) * (η * η * c)
    calc 2 * (2 * c + 2 * t * (2 * η * c)) = 4 * c + 8 * c * (η * t) := by constructive_ring
      _ = 12 * c * (η * t * (η * t)) := by rw [ht]; constructive_ring
      _ = 3 * (2 * t * (2 * t)) * (η * η * c) := by constructive_ring

end RealityCheck.MatterEra
