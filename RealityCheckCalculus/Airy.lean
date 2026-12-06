import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
import RealityCheckCalculus.Reals

/-!
# Calculus kit: a neutron above a mirror solves Airy's equation

A particle of mass `m` in the potential m·g·z obeys Schrödinger's equation −(ħ²/2m)·ψ'' + m·g·z·ψ = E·ψ. If `f`
solves Airy's equation f'' = x·f, then ψ(z) = f(z/ℓ − a) solves it, with energy E = m·g·ℓ·a, whenever the
gravitational length ℓ has 2m²gℓ³ = ħ². This file checks the derivatives; the core kit
`RealityCheck/MatterWaves.lean` has the same step as algebra and the turning point a·ℓ that goal G14 asks for.
Which solution of Airy's equation (Ai, the one that dies away upward) and where its first zero lies are not
proved here. Known mathematics and physics (Airy 1838; Landau and Lifshitz, Quantum Mechanics, §24); it hands over
no model and meets no target.
-/

namespace RealityCheck.CalcAiry

/-- The shifted, scaled Airy solution solves Schrödinger's equation in a linear potential. -/
theorem airy_schrodinger {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (x * f x) x) {ħ m g ℓ a : ℝ} (hℓ : 2 * m * m * g * ℓ ^ 3 = ħ ^ 2)
    (ℓ0 : ℓ ≠ 0) (m0 : m ≠ 0) (z : ℝ) :
    HasDerivAt (fun z => f (z / ℓ - a)) (f' (z / ℓ - a) / ℓ) z ∧
    HasDerivAt (fun z => f' (z / ℓ - a) / ℓ) ((z / ℓ - a) * f (z / ℓ - a) / ℓ ^ 2) z ∧
    -(ħ ^ 2 / (2 * m)) * ((z / ℓ - a) * f (z / ℓ - a) / ℓ ^ 2) + m * g * z * f (z / ℓ - a)
      = (m * g * ℓ * a) * f (z / ℓ - a) := by
  have hin : ∀ z : ℝ, HasDerivAt (fun z : ℝ => z / ℓ - a) (1 / ℓ) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℝ => z / ℓ) (1 / ℓ) z := (hasDerivAt_id z).div_const ℓ
    exact h1.sub_const a
  refine ⟨?_, ?_, ?_⟩
  · have := (hf (z / ℓ - a)).comp z (hin z)
    have e : f' (z / ℓ - a) / ℓ = f' (z / ℓ - a) * (1 / ℓ) := by ring
    rw [e]; exact this
  · have := ((hf' (z / ℓ - a)).comp z (hin z)).div_const ℓ
    have e : (z / ℓ - a) * f (z / ℓ - a) / ℓ ^ 2 = (z / ℓ - a) * f (z / ℓ - a) * (1 / ℓ) / ℓ := by ring
    rw [e]; exact this
  · have hħ : ħ ^ 2 = 2 * m * m * g * ℓ ^ 3 := hℓ.symm
    rw [hħ]
    field_simp
    ring

end RealityCheck.CalcAiry
