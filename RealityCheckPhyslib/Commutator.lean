import Physlib.QuantumMechanics.Operators.Commutation

/-!
# The canonical commutation relation, from PhysLean

**Credit: PhysLean** (HEPLean/PhysLean, the `Physlib` package, release v4.36.0, Apache 2.0),
`QuantumMechanics.position_commutation_momentum_apply` in `Physlib/QuantumMechanics/Operators/Commutation.lean`.
This file proves nothing new: it restates that result under a plain name so an answer sheet can cite it, and the
kits audit checks it rests on Lean's three standard axioms only.

On smooth, fast-falling wavefunctions in `d` space directions, position times momentum and momentum times
position differ by iℏ: `xᵢ·(pᵢψ)(x) − (pᵢ(xᵢψ))(x) = iℏ·ψ(x)`. This is the fact behind Q1 (order matters) and
Q9 (the uncertainty bound). It is generic, belongs to no one theory, and scores nothing by itself.
-/

namespace RealityCheck.Physlib

open QuantumMechanics SchwartzMap Complex Constants

/-- Position and momentum along one direction don't commute: the difference is iℏ times the wavefunction.
(PhysLean's `position_commutation_momentum_apply`.) -/
theorem position_momentum {d : ℕ} (i : Fin d) (ψ : 𝓢(Space d, ℂ)) (x : Space d) :
    ((x i : ℝ) : ℂ) * momentumCLM i ψ x - momentumCLM i (positionCLM i ψ) x = I * ℏ * ψ x :=
  position_commutation_momentum_apply i ψ x

end RealityCheck.Physlib
