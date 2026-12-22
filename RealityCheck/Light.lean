import RealityCheck.Provers

/-!
# A shared kit: Maxwell's light on a line, in rationals

Pieces of classical electromagnetism that stay inside the rationals, for any theory that contains Maxwell's
equations (Maxwell's own sheet, special relativity, later the Standard Model's classical limit).

- **Force laws** in a general system of units (Jackson, Classical Electrodynamics, appendix on units): the electric
  force between charges q₁, q₂ a distance r apart is ke·q₁q₂/r² (Coulomb), and the magnetic force per length between
  parallel currents i₁, i₂ is 2·km·i₁i₂/r (Ampère). SI has ke = 1/(4πε₀), km = μ₀/(4π); Gaussian units have
  ke = 1, km = 1/c².
- **Light's speed from the equations** (`PlaneWave.speed_sq`). In the same units the source-free equations for a
  wave along x with E along y and B along z read ∂E/∂x = −∂B/∂t (Faraday) and −∂B/∂x = (km/ke)·∂E/∂t
  (Ampère with Maxwell's displacement current). For fields E = e·(x − s·t), B = b·(x − s·t), a profile moving at
  speed s, the derivatives are numbers and the two equations read e = s·b and ke·b = km·s·e. A wave that is not zero
  then has s²·km = ke: the wave speed is fixed by the two force constants, Maxwell's prediction (1865) that light is
  this wave. Any profile f(x − s·t) gives the same two equations; the straight one keeps the derivatives exact.
- **d'Alembert's step** (`step_add`). In units where E and B are measured alike (Gaussian), every source-free field
  on a line is a right-moving part R and a left-moving part L, E = R + L and B = R − L, and after a time τ each part
  has moved c·τ. The step is written on whole field profiles, so it is exact for every profile, and a step by −τ
  undoes a step by τ.
- **Pulses and their energy in two halves of space** (`Pulse`). A pulse of height A on an interval of length ℓ
  moving one way carries field energy and momentum in proportion to A²ℓ. For a right-moving part f and a left-moving
  part g the energy density ½(E² + B²) is f² + g² and the momentum density E·B is f² − g² (`density_split`): the two
  parts never trade energy where they overlap. `negLen` and `posLen` are how much of an interval lies left and right
  of x = 0; they add up to its length (`len_split`).

No ready-made model: a theory meets a target only by handing over its own pieces built from these. Known
mathematics (d'Alembert 1747; Maxwell 1865; Poynting 1884; Jackson 1998).
-/

namespace RealityCheck.Light

open Lean.Grind Constructive

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE OrderedFieldFacts.decLtOfDecLE

-- Any ordered field whose order can be decided, such as the fractions.
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]

/-! ## Force laws -/

/-- Coulomb's law with force constant `ke`. -/
def coulomb (ke q₁ q₂ r : α) : α := ke * q₁ * q₂ / (r * r)

/-- Ampère's force per length between parallel currents, with magnetic constant `km`. -/
def ampere (km i₁ i₂ r : α) : α := 2 * km * i₁ * i₂ / r

theorem coulomb_mul (ke q₁ q₂ r : α) (hr : r ≠ 0) : coulomb ke q₁ q₂ r * (r * r) = ke * q₁ * q₂ := by
  have hrr : r * r ≠ 0 := fun h => by rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h with h | h <;> exact hr h
  exact OrderedFieldFacts.div_mul_cancel hrr

theorem ampere_mul (km i₁ i₂ r : α) (hr : r ≠ 0) : ampere km i₁ i₂ r * r = 2 * km * i₁ * i₂ :=
  OrderedFieldFacts.div_mul_cancel hr

/-! ## Light's speed from Maxwell's equations -/

/-- A plane wave along x with E = e·(x − s·t) along y and B = b·(x − s·t) along z, moving forward at speed s, that
solves the source-free Faraday and Ampère–Maxwell equations in units with constants `ke` and `km`, and is not
zero. -/
structure PlaneWave {α : Type} [Field α] [LT α] (ke km : α) where
  e : α
  b : α
  s : α
  /-- Faraday: ∂E/∂x = −∂B/∂t, that is e = −(−s·b). -/
  faraday : e = s * b
  /-- Ampère with the displacement current: −∂B/∂x = (km/ke)·∂E/∂t, that is −b = (km/ke)·(−s·e), times ke. -/
  ampereMaxwell : ke * b = km * s * e
  live : b ≠ 0
  forward : 0 < s

/-- Maxwell's result: a wave of the equations moves at a speed whose square times km is ke. -/
theorem PlaneWave.speed_sq {ke km : α} (w : PlaneWave ke km) : w.s * w.s * km = ke := by
  have h := w.ampereMaxwell
  rw [w.faraday] at h
  have h2 : (ke - w.s * w.s * km) * w.b = 0 := by constructive_arith
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h2 with h3 | h3
  · constructive_arith
  · exact absurd h3 w.live

/-- When ke = km·s² with s > 0 there is such a wave (with b = 1). -/
def PlaneWave.ofSpeed (ke km s : α) (hs : 0 < s) (h : ke = km * (s * s)) : PlaneWave ke km :=
  ⟨s, 1, s, by constructive_arith, by rw [h]; constructive_arith, OrderedFieldFacts.ofNat_ne_zero 0, hs⟩

/-! ## d'Alembert's step -/

/-- A field on a line: E (along y) and B (along z) at each place, in units where they are measured alike. -/
structure Fields (α : Type) where
  E : α → α
  B : α → α

/-- The field a time τ later, for light speed c: the right-moving part (E + B)/2 has moved c·τ to the right, the
left-moving part (E − B)/2 as far to the left. -/
def step (c τ : α) (F : Fields α) : Fields α :=
  ⟨fun x => ((F.E (x - c * τ) + F.B (x - c * τ)) + (F.E (x + c * τ) - F.B (x + c * τ))) / 2,
   fun x => ((F.E (x - c * τ) + F.B (x - c * τ)) - (F.E (x + c * τ) - F.B (x + c * τ))) / 2⟩

theorem half (a b : α) : (a + b) / 2 + (a - b) / 2 = a ∧ (a + b) / 2 - (a - b) / 2 = b := by
  constructor
  · rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_arith
  · rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_arith

/-- Stepping by τ then σ is stepping by τ + σ. -/
theorem step_add (c τ σ : α) (F : Fields α) : step c σ (step c τ F) = step c (σ + τ) F := by
  have e1 : ∀ x : α, x - c * σ - c * τ = x - c * (σ + τ) := fun x => by constructive_arith
  have e2 : ∀ x : α, x + c * σ + c * τ = x + c * (σ + τ) := fun x => by constructive_arith
  have e3 : ∀ x : α, x - c * σ + c * τ = x - c * (σ - τ) := fun x => by constructive_arith
  have e4 : ∀ x : α, x + c * σ - c * τ = x - c * (τ - σ) := fun x => by constructive_arith
  have hr : ∀ y : α, (step c τ F).E y + (step c τ F).B y = F.E (y - c * τ) + F.B (y - c * τ) :=
    fun y => (half _ _).1
  have hl : ∀ y : α, (step c τ F).E y - (step c τ F).B y = F.E (y + c * τ) - F.B (y + c * τ) :=
    fun y => (half _ _).2
  have r1 : ∀ x : α, (step c τ F).E (x - c * σ) + (step c τ F).B (x - c * σ)
      = F.E (x - c * (σ + τ)) + F.B (x - c * (σ + τ)) := fun x => by rw [hr, e1]
  have l1 : ∀ x : α, (step c τ F).E (x + c * σ) - (step c τ F).B (x + c * σ)
      = F.E (x + c * (σ + τ)) - F.B (x + c * (σ + τ)) := fun x => by rw [hl, e2]
  unfold step
  congr 1 <;> funext x
  · show ((step c τ F).E (x - c * σ) + (step c τ F).B (x - c * σ)
        + ((step c τ F).E (x + c * σ) - (step c τ F).B (x + c * σ))) / 2 = _
    rw [r1, l1]
  · show ((step c τ F).E (x - c * σ) + (step c τ F).B (x - c * σ)
        - ((step c τ F).E (x + c * σ) - (step c τ F).B (x + c * σ))) / 2 = _
    rw [r1, l1]

theorem step_zero (c : α) (F : Fields α) : step c 0 F = F := by
  cases F with
  | mk E B =>
    unfold step
    congr 1 <;> funext x
    · rw [show x - c * 0 = x by constructive_arith, show x + c * 0 = x by constructive_arith]
      rw [OrderedFieldFacts.div_def]; constructive_arith
    · rw [show x - c * 0 = x by constructive_arith, show x + c * 0 = x by constructive_arith]
      rw [OrderedFieldFacts.div_def]; constructive_arith

/-- A step by −τ undoes a step by τ. -/
theorem step_back (c τ : α) (F : Fields α) : step c (-τ) (step c τ F) = F := by
  rw [step_add, show -τ + τ = 0 by constructive_arith, step_zero]

/-! ## Pulses, and how much of an interval lies on each side of x = 0 -/

/-- The smaller of x and 0. -/
def lo (x : α) : α := if x ≤ 0 then x else 0

/-- How much of the interval [p, q] lies left of 0, and how much right of it (for p ≤ q). -/
def negLen (p q : α) : α := lo q - lo p
def posLen (p q : α) : α := (q - lo q) - (p - lo p)

/-- The two pieces add up to the length. -/
theorem len_split (p q : α) : negLen p q + posLen p q = q - p := by
  unfold negLen posLen; constructive_arith

/-- A pulse of height `amp` on [start, start + len], moving one way. -/
structure Pulse (α : Type) [Field α] [LE α] where
  start : α
  len : α
  amp : α
  len_nn : 0 ≤ len

/-- The pulse moved a distance d. -/
def Pulse.move (d : α) (p : Pulse α) : Pulse α := ⟨p.start + d, p.len, p.amp, p.len_nn⟩

/-- The pulse's weight A²·ℓ (its field energy, up to the units' constant) left and right of 0. -/
def Pulse.left (p : Pulse α) : α := p.amp * p.amp * negLen p.start (p.start + p.len)
def Pulse.right (p : Pulse α) : α := p.amp * p.amp * posLen p.start (p.start + p.len)

theorem Pulse.split (p : Pulse α) : p.left + p.right = p.amp * p.amp * p.len := by
  unfold Pulse.left Pulse.right
  have := len_split p.start (p.start + p.len)
  constructive_arith

theorem Pulse.move_add (a b : α) (p : Pulse α) : Pulse.move a (Pulse.move b p) = Pulse.move (a + b) p := by
  cases p; simp only [Pulse.move, Pulse.mk.injEq]; constructive_arith

theorem Pulse.move_zero (p : Pulse α) : Pulse.move 0 p = p := by
  cases p; simp only [Pulse.move, Pulse.mk.injEq]; constructive_arith

/-- Where a right-moving part f and a left-moving part g overlap, E = f + g and B = f − g, the energy density
½(E² + B²) is f² + g² and the momentum density E·B is f² − g²: no cross terms. -/
theorem density_split (f g : α) :
    ((f + g) * (f + g) + (f - g) * (f - g)) / 2 = f * f + g * g ∧ (f + g) * (f - g) = f * f - g * g := by
  constructor
  · rw [OrderedFieldFacts.div_def]; constructive_arith
  · constructive_arith

end RealityCheck.Light
