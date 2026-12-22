import RealityCheck.Lorentz

/-!
# A shared kit: energy and momentum on a line, in special relativity

A body's energy and momentum along a line, written like a displacement in light-cone coordinates (with c = 1):
u = E + p and w = E − p, using `RealityCheck.Lorentz.LC`. So a boost by Doppler factor D acts on them the same way,
(u, w) ↦ (D·u, w/D), and the mass squared, E² − p² = u·w, is the same in every frame.

- A body of mass m moving with Doppler factor D has (u, w) = (m·D, m/D): energy m(D + 1/D)/2, momentum
  m(D − 1/D)/2, velocity p/E = (D² − 1)/(D² + 1). At rest (D = 1) its energy is its mass (E = mc²).
- Light carries energy and momentum alike: a flash of energy ε moving right has (2ε, 0), moving left (0, 2ε).
- `boost_sub`: a boost is linear, so a balance of energy and momentum that holds in one frame holds in every frame.
- `emit`: a body of mass M at rest gives off two equal flashes back to back, of total energy E. What is left is at
  rest (its momentum is zero), and its mass squared is (M − E)²: its mass has fallen by E/c² (`emit_rest`,
  `emit_massSq`). This is Einstein's 1905 thought experiment, "Ist die Trägheit eines Körpers von seinem
  Energieinhalt abhängig?", with the balance taken from conservation of energy and momentum.

No ready-made model: a theory meets a target only by handing over its own pieces. Known mathematics (Einstein 1905;
Minkowski 1908; Bondi 1964).
-/

namespace RealityCheck.FourMomentum

open Lean.Grind Constructive

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE OrderedFieldFacts.decLtOfDecLE

-- Any ordered field whose order can be decided, such as the fractions.
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]

open RealityCheck.Lorentz

/-- A body of mass m moving with Doppler factor D. -/
def body (m D : α) : LC α := ⟨m * D, m / D⟩

/-- A flash of light of energy ε moving right, and one moving left. -/
def flashRight (ε : α) : LC α := ⟨2 * ε, 0⟩
def flashLeft (ε : α) : LC α := ⟨0, 2 * ε⟩

def sub (a b : LC α) : LC α := ⟨a.u - b.u, a.w - b.w⟩

/-- Energy, momentum and mass squared. -/
def energy (p : LC α) : α := (p.u + p.w) / 2
def momentum (p : LC α) : α := (p.u - p.w) / 2
def massSq (p : LC α) : α := p.u * p.w

theorem two_energy (p : LC α) : energy p * 2 = p.u + p.w := OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ofNat_ne_zero 1)
theorem two_momentum (p : LC α) : momentum p * 2 = p.u - p.w := OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ofNat_ne_zero 1)

/-- At rest, a body's energy is its mass and its momentum is zero. -/
theorem body_rest (m : α) : energy (body m 1) = m ∧ momentum (body m 1) = 0 := by
  have e1 := two_energy (body m 1); have e2 := two_momentum (body m 1)
  have : m / 1 = m := by rw [OrderedFieldFacts.div_def]; constructive_arith
  simp only [body, this] at e1 e2
  show energy ⟨m * 1, m / 1⟩ = m ∧ momentum ⟨m * 1, m / 1⟩ = 0
  rw [this]
  constructor <;> constructive_arith

/-- The mass squared of a moving body is m², in every frame. -/
theorem body_massSq (m D : α) (hD : D ≠ 0) : massSq (body m D) = m * m := by
  unfold massSq body; simp only
  have : m / D * D = m := OrderedFieldFacts.div_mul_cancel hD
  constructive_arith

/-- Light has no mass. -/
theorem flash_massSq (ε : α) : massSq (flashRight ε) = 0 ∧ massSq (flashLeft ε) = 0 := by
  unfold massSq flashRight flashLeft; constructor <;> constructive_arith

/-- A boost is linear: it carries a difference to the difference of the boosted. -/
theorem boost_sub (D : α) (a b : LC α) : LC.boost D (sub a b) = sub (LC.boost D a) (LC.boost D b) := by
  unfold LC.boost sub; simp only [LC.mk.injEq]
  constructor
  · constructive_arith
  · rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_arith

/-- What is left after a body of mass M at rest gives off flashes of energy E/2 to the right and E/2 to the left:
its energy and momentum before, less the light's. -/
def emit (M E : α) : LC α := sub (sub (body M 1) (flashRight (E / 2))) (flashLeft (E / 2))

theorem halfE (E : α) : 2 * (E / 2) = E := by rw [OrderedFieldFacts.div_def]; constructive_arith

/-- The light given off carries energy E and no net momentum. -/
theorem emit_light (E : α) :
    energy (flashRight (E / 2)) + energy (flashLeft (E / 2)) = E ∧
    momentum (flashRight (E / 2)) + momentum (flashLeft (E / 2)) = 0 := by
  have a := two_energy (flashRight (E / 2)); have b := two_energy (flashLeft (E / 2))
  have c := two_momentum (flashRight (E / 2)); have d := two_momentum (flashLeft (E / 2))
  have h := halfE E
  simp only [flashRight, flashLeft] at a b c d ⊢
  constructor <;> constructive_arith

/-- What is left is (M − E, M − E). -/
theorem emit_eq (M E : α) : emit M E = ⟨M - E, M - E⟩ := by
  have h := halfE E
  have : M / 1 = M := by rw [OrderedFieldFacts.div_def]; constructive_arith
  unfold emit sub body flashRight flashLeft; simp only [this, LC.mk.injEq]
  constructor <;> constructive_arith

/-- What is left stays at rest, with energy M − E. -/
theorem emit_rest (M E : α) : momentum (emit M E) = 0 ∧ energy (emit M E) = M - E := by
  have a := two_energy (emit M E); have b := two_momentum (emit M E)
  rw [emit_eq] at a b ⊢
  constructor <;> constructive_arith

/-- What is left has mass squared (M − E)²: a mass of M − E, so the body lost mass E/c². -/
theorem emit_massSq (M E : α) : massSq (emit M E) = (M - E) * (M - E) := by
  rw [emit_eq]; rfl

end RealityCheck.FourMomentum
