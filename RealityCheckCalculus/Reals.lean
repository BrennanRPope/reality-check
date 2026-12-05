import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import RealityCheck.Model

/-!
# Calculus layer: the real numbers as a theory's numbers

The core layer lets a theory pick its own number system (`Scalars`): any ordered field. Core Lean has only the
rationals, which have no limits, so nothing that needs a derivative, an integral, a square root or an exponential
could be built there. This file hands over Mathlib's real numbers as a `Scalars`, so a theory can build its pieces
from real functions and prove the same goals about them with Mathlib's calculus.

Nothing here scores anything: it is a number system, not a model.
-/

namespace RealityCheck

/-- The real numbers (Mathlib's `ℝ`) as a theory's numbers. -/
noncomputable abbrev realScalars : Scalars := { S := ℝ }

/-- A whole number as a real is the usual cast. -/
theorem ofInt_real (n : Int) : (ofInt n : realScalars.S) = (n : ℝ) := rfl

/-- `Near` over the reals is a bound on the distance. -/
theorem near_real {x y tol : ℝ} : Near (sc := realScalars) x y tol ↔ |x - y| ≤ tol := by
  unfold Near
  rw [abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩; constructor <;> linarith
  · rintro ⟨h₁, h₂⟩; constructor <;> linarith

end RealityCheck
