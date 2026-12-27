import RealityCheck.Derive
import RealityCheck.Slope

/-!
# A shared kit: matter waves in Earth's gravity, and a pair's single-valued phase

Three results of non-relativistic quantum mechanics behind targets G13, G14 and Q12, as plain functions with
rational numbers, so a sheet can hand them over and work its numbers out from declared inputs.

- **A neutron's phase in gravity** (Colella, Overhauser and Werner 1975). Schrödinger's equation in the potential
  m·g·z keeps ħ²k²/(2m) + m·g·z fixed, so the wavenumber at height z obeys k(z)² = k₀² − 2m²gz/ħ² (`kSq`). To
  first order in the height the wave at height H is shorter in wavenumber by δ with 2k₀·δ = k₀² − k(H)²
  (`shift`; `kSq_eq` says what is left out: k(H)² = (k₀ − δ)² − δ²). Two paths of horizontal length L, one H above
  the other, then arrive out of step by L·δ, and with ħ = h/2π and k₀ = 2π/λ that is 2π·λ·m²·g·A/h² for the
  enclosed area A = L·H (`cowPhase_eq`).
- **A neutron above a mirror** (Nesvizhevsky et al. 2002). If f solves Airy's equation f'' = x·f, then
  ψ(z) = f(z/ℓ − a) solves Schrödinger's equation −(ħ²/2m)ψ'' + m·g·z·ψ = E·ψ with E = m·g·ℓ·a, provided the
  gravitational length ℓ has 2m²gℓ³ = ħ² (`bounce_schrodinger` is the algebra; `airy_solves` has the slopes too, on any
  numbers a theory can bring, without choice). The mirror makes ψ(0) = 0, so −a is a zero of f, and the state reaches up to
  its classical turning point E/(mg) = a·ℓ (`bounce_turning`). For the lowest state f is Airy's Ai (the solution
  that dies away upward) and a is its first zero, 2.33810741…; that Ai is that solution and where its zero lies
  are mathematics taken from tables (Abramowitz and Stegun, 10.4), not proved here.
- **Flux in a superconducting ring** (London 1948; Onsager 1961; Byers and Yang 1961). Deep inside the ring the
  current vanishes, so ħ times the gradient of the carriers' phase equals their charge q times the vector potential;
  going once round, the wavefunction must come back to itself, so the phase winds by 2πn and q·Φ = n·h
  (`FluxAllowed`). The allowed fluxes are the whole multiples of h/q (`fluxAllowed_iff`). For carriers that are
  bound pairs of electrons (Cooper 1956) the charge is 2e and the step is h/2e (`pair_step`); single electrons
  would give h/e.

Known physics; the kit hands over no model and meets no target by itself.
-/

namespace RealityCheck.MatterWaves

open Lean.Grind Constructive

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE OrderedFieldFacts.decLtOfDecLE

-- Any ordered field whose order can be decided, such as the fractions.
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]

/-! ## A neutron's phase in gravity -/

/-- The squared wavenumber at height `z` of a wave with wavenumber `k₀` at height 0, for a particle of mass `m`
in the potential m·g·z: Schrödinger's dispersion with the energy fixed. -/
def kSq (ħ m g k₀ z : α) : α := k₀ * k₀ - 2 * m * m * g * z / (ħ * ħ)

/-- The drop in wavenumber at height `H`, to first order: 2k₀·δ = k₀² − k(H)². -/
def shift (ħ m g k₀ H : α) : α := (k₀ * k₀ - kSq ħ m g k₀ H) / (2 * k₀)

/-- What the first-order drop leaves out: k(H)² = (k₀ − δ)² − δ². -/
theorem kSq_eq (ħ m g k₀ H : α) (hk : k₀ ≠ 0) :
    kSq ħ m g k₀ H = (k₀ - shift ħ m g k₀ H) * (k₀ - shift ħ m g k₀ H)
      - shift ħ m g k₀ H * shift ħ m g k₀ H := by
  have h2 : (2 * k₀) ≠ 0 := by constructive_arith
  have e := OrderedFieldFacts.div_mul_cancel (a := k₀ * k₀ - kSq ħ m g k₀ H) h2
  unfold shift
  generalize (k₀ * k₀ - kSq ħ m g k₀ H) / (2 * k₀) = d at e
  constructive_arith

/-- The interferometer's phase: two paths of horizontal length `L`, one `H` above the other, for neutrons of
mass `m` and wavelength `λ`; the lower path runs ahead by L·δ, with ħ = h/2π and k₀ = 2π/λ. -/
def cowPhase (h π m g lam L H : α) : α := L * shift (h / (2 * π)) m g (2 * π / lam) H

/-- The phase is 2π·λ·m²·g·A/h², with A = L·H the area the two paths enclose. -/
theorem cowPhase_eq {h π m g lam L H : α} (h0 : h ≠ 0) (π0 : π ≠ 0) (lam0 : lam ≠ 0) :
    cowPhase h π m g lam L H = 2 * π * lam * m * m * g * (L * H) / (h * h) := by
  unfold cowPhase shift kSq
  have e1 : h / (2 * π) * (2 * π) = h := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  have e2 : 2 * π / lam * lam = 2 * π := OrderedFieldFacts.div_mul_cancel lam0
  generalize hħ : h / (2 * π) = ħ at e1
  generalize hk : 2 * π / lam = k₀ at e2
  have ħ0 : ħ ≠ 0 := by intro z; rw [z] at e1; constructive_arith
  have k0 : k₀ ≠ 0 := by intro z; rw [z] at e2; constructive_arith
  have e3 : 2 * m * m * g * H / (ħ * ħ) * (ħ * ħ) = 2 * m * m * g * H := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  generalize 2 * m * m * g * H / (ħ * ħ) = u at e3
  have e4 : (k₀ * k₀ - (k₀ * k₀ - u)) / (2 * k₀) * (2 * k₀) = k₀ * k₀ - (k₀ * k₀ - u) :=
    OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  generalize (k₀ * k₀ - (k₀ * k₀ - u)) / (2 * k₀) = δ at e4
  have e5 : 2 * π * lam * m * m * g * (L * H) / (h * h) * (h * h) = 2 * π * lam * m * m * g * (L * H) :=
    OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  generalize 2 * π * lam * m * m * g * (L * H) / (h * h) = w at e5
  -- multiply both sides by 2k₀·ħ²·(2π)² ... compare L·δ with w through h = 2πħ and 2π = k₀λ
  have hh : h = 2 * π * ħ := by constructive_arith
  have hπ : 2 * π = k₀ * lam := by constructive_arith
  -- δ = u / (2 k₀) and u·ħ² = 2m²gH, w·h² = 2πλm²gLH
  have key : (L * δ - w) * (2 * k₀ * (ħ * ħ) * (k₀ * k₀)) = 0 := by
    rw [hh, hπ] at e5
    constructive_arith
  have nz : 2 * k₀ * (ħ * ħ) * (k₀ * k₀) ≠ 0 := by
    intro z
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with z | z
    · rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with z | z
      · rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with z | z
        · exact absurd z (OrderedFieldFacts.ofNat_ne_zero 1)
        · exact k0 z
      · rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with z | z <;> exact ħ0 z
    · rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with z | z <;> exact k0 z
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero key with z | z
  · constructive_arith
  · exact absurd z nz

/-! ## A neutron above a mirror -/

/-- With the gravitational length ℓ (2m²gℓ³ = ħ²), the substitution ψ(z) = f(z/ℓ − a) with f'' = x·f turns
Schrödinger's equation into an identity at every height: ψ'' = (z/ℓ − a)·ψ/ℓ², and
−(ħ²/2m)·(z/ℓ − a)/ℓ² + m·g·z = m·g·ℓ·a, the energy. -/
theorem bounce_schrodinger {ħ m g ℓ a : α} (hℓ : 2 * m * m * g * (ℓ * ℓ * ℓ) = ħ * ħ) (ℓ0 : ℓ ≠ 0)
    (m0 : m ≠ 0) (z : α) :
    -(ħ * ħ / (2 * m)) * ((z / ℓ - a) / (ℓ * ℓ)) + m * g * z = m * g * ℓ * a := by
  have e1 : ħ * ħ / (2 * m) * (2 * m) = ħ * ħ := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  have ℓℓ : ℓ * ℓ ≠ 0 := by intro h; rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h with h | h <;> exact ℓ0 h
  have e2 : (z / ℓ - a) / (ℓ * ℓ) * (ℓ * ℓ) = z / ℓ - a := OrderedFieldFacts.div_mul_cancel ℓℓ
  have e3 : z / ℓ * ℓ = z := OrderedFieldFacts.div_mul_cancel ℓ0
  generalize ħ * ħ / (2 * m) = A at e1
  generalize (z / ℓ - a) / (ℓ * ℓ) = B at e2
  generalize z / ℓ = C at e2 e3
  -- A = m²gℓ³·... : A·2m = 2m²gℓ³, so A = m·g·ℓ³
  have hA : A = m * g * (ℓ * ℓ * ℓ) := by
    have : (A - m * g * (ℓ * ℓ * ℓ)) * (2 * m) = 0 := by constructive_arith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
    · constructive_arith
    · exact absurd h (by constructive_arith)
  have hB : B * (ℓ * ℓ) * ℓ = z - a * ℓ := by constructive_arith
  rw [hA]
  have : m * g * (ℓ * ℓ * ℓ) * B = m * g * (B * (ℓ * ℓ) * ℓ) := by constructive_arith
  constructive_arith

/-- The state with energy m·g·ℓ·a reaches up to its classical turning point, the height a·ℓ. -/
theorem bounce_turning {m g ℓ a : α} (hmg : m * g ≠ 0) (zt : α) (h : m * g * zt = m * g * ℓ * a) :
    zt = a * ℓ := by
  have : (zt - a * ℓ) * (m * g) = 0 := by constructive_arith
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
  · constructive_arith
  · exact absurd h hmg

/-- The gravitational length from Planck's constant h: ℓ³ = h²/(8π²m²g) is 2m²gℓ³ = ħ² with ħ = h/2π. -/
theorem gravLength_hbar {h π m g ℓ : α} (π0 : π ≠ 0) (hD : 8 * π * π * (m * m * g) ≠ 0)
    (hℓ : ℓ * ℓ * ℓ = h * h / (8 * π * π * (m * m * g))) :
    2 * m * m * g * (ℓ * ℓ * ℓ) = h / (2 * π) * (h / (2 * π)) := by
  have e1 : h / (2 * π) * (2 * π) = h := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  have e2 : h * h / (8 * π * π * (m * m * g)) * (8 * π * π * (m * m * g)) = h * h := OrderedFieldFacts.div_mul_cancel hD
  rw [← hℓ] at e2
  generalize h / (2 * π) = ħ at e1
  -- both sides times 4π²: 8π²m²gℓ³ = h² = (2πħ)²
  have hπ : π * π ≠ 0 := by intro z; rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with z | z <;> exact π0 z
  have : (2 * m * m * g * (ℓ * ℓ * ℓ) - ħ * ħ) * (4 * (π * π)) = 0 := by
    rw [← e1] at e2; constructive_arith
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with z | z
  · constructive_arith
  · exact absurd z (by constructive_arith)

section Slopes
variable {β : Type} [CommRing β] [LE β] [LT β] [ConstructiveOrderedField β]

/-- **A neutron above a mirror solves Schrödinger's equation.** In plain words: take any curve that bends, at each place x, by x
times its height, stretch it by the length ℓ and slide it by a, and it solves the equation for steady energy in the potential m·g·z.
Formally: if f has the slope f′ everywhere and f′ the slope x·f (Airy's equation), and 2m²gℓ³ = ħ², then ψ(z) = f(z/ℓ − a) has the
slope ψ′ = f′(z/ℓ − a)/ℓ and that has the slope ψ″ = (z/ℓ − a)·ψ/ℓ², everywhere, and −(ħ²/2m)·ψ″ + m·g·z·ψ = (m·g·ℓ·a)·ψ. Here q stands for 1/ℓ and r for 1/(2m), so nothing is divided. -/
theorem airy_solves {f f' : β → β} (hf : ∀ x, Slope.HasSlope f x (f' x)) (hf' : ∀ x, Slope.HasSlope f' x (x * f x))
    {ħ m g ℓ a q r : β} (hℓ : 2 * m * m * g * (ℓ * ℓ * ℓ) = ħ * ħ) (hq : ℓ * q = 1) (hr : 2 * m * r = 1) (z : β) :
    Slope.HasSlope (fun z => f (q * z + -a)) z (f' (q * z + -a) * q) ∧
      Slope.HasSlope (fun z => f' (q * z + -a) * q) z ((q * z + -a) * f (q * z + -a) * (q * q)) ∧
      -(ħ * ħ * r) * ((q * z + -a) * f (q * z + -a) * (q * q)) + m * g * z * f (q * z + -a)
        = m * g * ℓ * a * f (q * z + -a) := by
  have second := ((hf' (q * z + -a)).along_line (m := q) (b := -a) (r := z)).scaled q
  rw [show (q * z + -a) * f (q * z + -a) * q * q = (q * z + -a) * f (q * z + -a) * (q * q) by constructive_ring] at second
  refine ⟨(hf (q * z + -a)).along_line (m := q) (b := -a) (r := z), second, ?_⟩
  generalize f (q * z + -a) = F
  calc -(ħ * ħ * r) * ((q * z + -a) * F * (q * q)) + m * g * z * F
      = -(2 * m * r * (m * g * ℓ) * (ℓ * q) * (ℓ * q) * (q * z + -a) * F) + m * g * z * F := by
        rw [← hℓ]; constructive_ring
    _ = -(m * g * ℓ * q * z * F) + m * g * ℓ * a * F + m * g * z * F := by rw [hr, hq]; constructive_ring
    _ = -(m * g * (ℓ * q) * z * F) + m * g * ℓ * a * F + m * g * z * F := by constructive_ring
    _ = m * g * ℓ * a * F := by rw [hq]; constructive_ring

end Slopes

/-! ## Flux in a superconducting ring -/

/-- A flux Φ through the ring is allowed when carriers of charge q have a single-valued phase round it: the phase
winds by 2πn, and q·Φ = n·h. -/
def FluxAllowed (h q Φ : α) : Prop := ∃ n : Int, q * Φ = (n : α) * h

/-- The allowed fluxes are the whole multiples of h/q. -/
theorem fluxAllowed_iff {h q Φ : α} (q0 : q ≠ 0) : FluxAllowed h q Φ ↔ ∃ n : Int, Φ = (n : α) * (h / q) := by
  have e : h / q * q = h := OrderedFieldFacts.div_mul_cancel q0
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (Φ - (n : α) * (h / q)) * q = 0 := by constructive_arith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with z | z
    · constructive_arith
    · exact absurd z q0
  · rintro ⟨n, rfl⟩
    exact ⟨n, by constructive_arith⟩

/-- The charge of a bound pair of electrons, each of charge e. -/
def pairCharge (e : α) : α := e + e

/-- For pairs, the step is h/2e. -/
theorem pair_step (h e : α) : h / pairCharge e = h / (2 * e) := by
  unfold pairCharge; congr 1; constructive_arith

end RealityCheck.MatterWaves
