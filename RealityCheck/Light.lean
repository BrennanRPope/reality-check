import RealityCheck.Basic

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

/-! ## Force laws -/

/-- Coulomb's law with force constant `ke`. -/
def coulomb (ke q₁ q₂ r : Rat) : Rat := ke * q₁ * q₂ / (r * r)

/-- Ampère's force per length between parallel currents, with magnetic constant `km`. -/
def ampere (km i₁ i₂ r : Rat) : Rat := 2 * km * i₁ * i₂ / r

theorem sq_nn (r : Rat) : 0 ≤ r * r := by
  rcases (@Rat.le_total 0 r) with h | h
  · exact Rat.mul_nonneg h h
  · have h1 : 0 ≤ -r := by grind
    have := Rat.mul_nonneg h1 h1
    grind

theorem coulomb_mul (ke q₁ q₂ r : Rat) (hr : r ≠ 0) : coulomb ke q₁ q₂ r * (r * r) = ke * q₁ * q₂ := by
  have hrr : r * r ≠ 0 := fun h => by rcases Rat.mul_eq_zero.mp h with h | h <;> exact hr h
  exact Rat.div_mul_cancel hrr

theorem ampere_mul (km i₁ i₂ r : Rat) (hr : r ≠ 0) : ampere km i₁ i₂ r * r = 2 * km * i₁ * i₂ :=
  Rat.div_mul_cancel hr

/-! ## Light's speed from Maxwell's equations -/

/-- A plane wave along x with E = e·(x − s·t) along y and B = b·(x − s·t) along z, moving forward at speed s, that
solves the source-free Faraday and Ampère–Maxwell equations in units with constants `ke` and `km`, and is not
zero. -/
structure PlaneWave (ke km : Rat) where
  e : Rat
  b : Rat
  s : Rat
  /-- Faraday: ∂E/∂x = −∂B/∂t, that is e = −(−s·b). -/
  faraday : e = s * b
  /-- Ampère with the displacement current: −∂B/∂x = (km/ke)·∂E/∂t, that is −b = (km/ke)·(−s·e), times ke. -/
  ampereMaxwell : ke * b = km * s * e
  live : b ≠ 0
  forward : 0 < s

/-- Maxwell's result: a wave of the equations moves at a speed whose square times km is ke. -/
theorem PlaneWave.speed_sq {ke km : Rat} (w : PlaneWave ke km) : w.s * w.s * km = ke := by
  have h := w.ampereMaxwell
  rw [w.faraday] at h
  have h2 : (ke - w.s * w.s * km) * w.b = 0 := by grind
  rcases Rat.mul_eq_zero.mp h2 with h3 | h3
  · grind
  · exact absurd h3 w.live

/-- When ke = km·s² with s > 0 there is such a wave (with b = 1). -/
def PlaneWave.ofSpeed (ke km s : Rat) (hs : 0 < s) (h : ke = km * (s * s)) : PlaneWave ke km :=
  ⟨s, 1, s, by grind, by rw [h]; grind, by decide, hs⟩

/-! ## d'Alembert's step -/

/-- A field on a line: E (along y) and B (along z) at each place, in units where they are measured alike. -/
structure Fields where
  E : Rat → Rat
  B : Rat → Rat

/-- The field a time τ later, for light speed c: the right-moving part (E + B)/2 has moved c·τ to the right, the
left-moving part (E − B)/2 as far to the left. -/
def step (c τ : Rat) (F : Fields) : Fields :=
  ⟨fun x => ((F.E (x - c * τ) + F.B (x - c * τ)) + (F.E (x + c * τ) - F.B (x + c * τ))) / 2,
   fun x => ((F.E (x - c * τ) + F.B (x - c * τ)) - (F.E (x + c * τ) - F.B (x + c * τ))) / 2⟩

theorem half (a b : Rat) : (a + b) / 2 + (a - b) / 2 = a ∧ (a + b) / 2 - (a - b) / 2 = b := by
  constructor
  · rw [Rat.div_def, Rat.div_def]; grind
  · rw [Rat.div_def, Rat.div_def]; grind

/-- Stepping by τ then σ is stepping by τ + σ. -/
theorem step_add (c τ σ : Rat) (F : Fields) : step c σ (step c τ F) = step c (σ + τ) F := by
  have e1 : ∀ x : Rat, x - c * σ - c * τ = x - c * (σ + τ) := fun x => by grind
  have e2 : ∀ x : Rat, x + c * σ + c * τ = x + c * (σ + τ) := fun x => by grind
  have e3 : ∀ x : Rat, x - c * σ + c * τ = x - c * (σ - τ) := fun x => by grind
  have e4 : ∀ x : Rat, x + c * σ - c * τ = x - c * (τ - σ) := fun x => by grind
  have hr : ∀ y : Rat, (step c τ F).E y + (step c τ F).B y = F.E (y - c * τ) + F.B (y - c * τ) :=
    fun y => (half _ _).1
  have hl : ∀ y : Rat, (step c τ F).E y - (step c τ F).B y = F.E (y + c * τ) - F.B (y + c * τ) :=
    fun y => (half _ _).2
  have r1 : ∀ x : Rat, (step c τ F).E (x - c * σ) + (step c τ F).B (x - c * σ)
      = F.E (x - c * (σ + τ)) + F.B (x - c * (σ + τ)) := fun x => by rw [hr, e1]
  have l1 : ∀ x : Rat, (step c τ F).E (x + c * σ) - (step c τ F).B (x + c * σ)
      = F.E (x + c * (σ + τ)) - F.B (x + c * (σ + τ)) := fun x => by rw [hl, e2]
  unfold step
  congr 1 <;> funext x
  · show ((step c τ F).E (x - c * σ) + (step c τ F).B (x - c * σ)
        + ((step c τ F).E (x + c * σ) - (step c τ F).B (x + c * σ))) / 2 = _
    rw [r1, l1]
  · show ((step c τ F).E (x - c * σ) + (step c τ F).B (x - c * σ)
        - ((step c τ F).E (x + c * σ) - (step c τ F).B (x + c * σ))) / 2 = _
    rw [r1, l1]

theorem step_zero (c : Rat) (F : Fields) : step c 0 F = F := by
  cases F with
  | mk E B =>
    unfold step
    congr 1 <;> funext x
    · rw [show x - c * 0 = x by grind, show x + c * 0 = x by grind]
      rw [Rat.div_def]; grind
    · rw [show x - c * 0 = x by grind, show x + c * 0 = x by grind]
      rw [Rat.div_def]; grind

/-- A step by −τ undoes a step by τ. -/
theorem step_back (c τ : Rat) (F : Fields) : step c (-τ) (step c τ F) = F := by
  rw [step_add, show -τ + τ = 0 by grind, step_zero]

/-! ## Pulses, and how much of an interval lies on each side of x = 0 -/

/-- The smaller of x and 0. -/
def lo (x : Rat) : Rat := if x ≤ 0 then x else 0

/-- How much of the interval [p, q] lies left of 0, and how much right of it (for p ≤ q). -/
def negLen (p q : Rat) : Rat := lo q - lo p
def posLen (p q : Rat) : Rat := (q - lo q) - (p - lo p)

/-- The two pieces add up to the length. -/
theorem len_split (p q : Rat) : negLen p q + posLen p q = q - p := by
  unfold negLen posLen; grind

/-- A pulse of height `amp` on [start, start + len], moving one way. -/
structure Pulse where
  start : Rat
  len : Rat
  amp : Rat
  len_nn : 0 ≤ len

/-- The pulse moved a distance d. -/
def Pulse.move (d : Rat) (p : Pulse) : Pulse := ⟨p.start + d, p.len, p.amp, p.len_nn⟩

/-- The pulse's weight A²·ℓ (its field energy, up to the units' constant) left and right of 0. -/
def Pulse.left (p : Pulse) : Rat := p.amp * p.amp * negLen p.start (p.start + p.len)
def Pulse.right (p : Pulse) : Rat := p.amp * p.amp * posLen p.start (p.start + p.len)

theorem Pulse.split (p : Pulse) : p.left + p.right = p.amp * p.amp * p.len := by
  unfold Pulse.left Pulse.right
  have := len_split p.start (p.start + p.len)
  grind

theorem Pulse.move_add (a b : Rat) (p : Pulse) : Pulse.move a (Pulse.move b p) = Pulse.move (a + b) p := by
  cases p; simp only [Pulse.move, Pulse.mk.injEq]; grind

theorem Pulse.move_zero (p : Pulse) : Pulse.move 0 p = p := by
  cases p; simp only [Pulse.move, Pulse.mk.injEq]; grind

/-- Where a right-moving part f and a left-moving part g overlap, E = f + g and B = f − g, the energy density
½(E² + B²) is f² + g² and the momentum density E·B is f² − g²: no cross terms. -/
theorem density_split (f g : Rat) :
    ((f + g) * (f + g) + (f - g) * (f - g)) / 2 = f * f + g * g ∧ (f + g) * (f - g) = f * f - g * g := by
  constructor
  · rw [Rat.div_def]; grind
  · grind

end RealityCheck.Light
