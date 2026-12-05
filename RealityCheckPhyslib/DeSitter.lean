import Physlib.Cosmology.FLRW.DeSitter

/-!
# Steady exponential expansion (de Sitter), from PhysLean

**Credit: PhysLean** (HEPLean/PhysLean, the `Physlib` package, release v4.36.0, Apache 2.0),
`Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor` in `Physlib/Cosmology/FLRW/DeSitter.lean`.
This file proves nothing new: it restates that result under a plain name so an answer sheet can cite it, and the
kits audit checks it rests on Lean's three standard axioms only.

A universe whose scale factor is `a₀·exp(σ·√(Λ/3)·c·t)` expands at a steady rate: its Hubble rate is the constant
`σ·√(Λ/3)·c`. This is the late-time behaviour behind K1 (expansion) and K2 (speeding up). It is generic and scores
nothing by itself.
-/

namespace RealityCheck.Physlib

open Cosmology.FLRW.FriedmannEquation

/-- The Hubble rate of the exponentially expanding solution is constant. (PhysLean's
`hubbleConstant_deSitterScaleFactor`.) -/
theorem deSitter_hubble {a₀ σ Λ : ℝ} {c : SpeedOfLight} (ha₀ : a₀ ≠ 0) (t : Time) :
    hubbleConstant (deSitterScaleFactor a₀ σ Λ c) t = σ * √(Λ / 3) * (c : ℝ) :=
  hubbleConstant_deSitterScaleFactor ha₀ t

end RealityCheck.Physlib
