import RealityCheck.Basic
import RealityCheck.Provers
import RealityCheck.Expansion
import RealityCheck.MatterEra
import RealityCheck.HeatRadiation

/-!
# ΛCDM, the standard model of cosmology: a first-pass answer sheet

General relativity applied to an even, expanding universe filled with ordinary matter, light, cold dark matter and
a cosmological constant, starting hot and nearly smooth, with six numbers fitted to the sky. Sources: Planck
Collaboration, 2018 results VI (2020); Peebles, Principles of Physical Cosmology (1993); Dodelson, Modern
Cosmology (2003); Weinberg, Cosmology (2008).

A first pass, written Dec 5, 2026. Corrections welcome.
This sheet proves four targets in Lean; one counts as met, and the others have pieces written in. Its numbers are the
library's constructive reals, and no proof behind a target uses the axiom of choice. The scale factor is ΛCDM's own for
matter and the cosmological constant, `a ∝ sinh^(2/3)` (`RealityCheck/Expansion.lean`). It proves: the expansion now at
the rate galaxies recede (K1); Planck's spectrum (K3, `RealityCheck/HeatRadiation.lean`); the growth of ripples in step
with the scale factor from redshift 99 to 3 (K5), with the matter era's growing mode (the cosmological constant's small
correction to the ripple left out); and the afterglow's temperature at redshift 0.89 (K7), worked out in Lean as today's
temperature times 1 + z from declared inputs (that formula is the model's own result for light in an expanding universe,
written in and not derived in Lean). ΛCDM is a model built on two other
theories, so most of what it leans on is marked unproven here (taken as given from general relativity or the
Standard Model), and its own six numbers are forced fits. What it derives itself, the expansion history, the
afterglow and the light elements, is worked out with differential equations and simulations, not in Lean, so those
are marked checked. Dark matter and the cosmological constant are named but not explained.

Domain: cosmology. It claims the universe as a whole and leans on general relativity and the Standard Model
for everything else, so the other targets are outside its domain.
-/

namespace Theories

open RealityCheck Constructive

namespace LCDM

/-- The measured constants K7's number is worked out from. Neither is a measurement of the afterglow's
temperature at an earlier time: one is its temperature today, the other is the redshift of the galaxy where the
gas sits, which the target gives as data. -/
def inputs : List Input := [
  { name := "T0", quantity := "T_CMB_today", num := 272548, den := 100, unit := "mK", sigmaNum := 57,
    source := "The afterglow's temperature today, 2.72548 ± 0.00057 K (COBE FIRAS and others; Fixsen 2009)" },
  { name := "z", quantity := "z_PKS1830_absorber", num := 89, den := 100,
    source := "Redshift of the galaxy in front of PKS 1830−211, 0.89 as Muller et al. (2013) give it" } ]

/-- The universe in the matter era, between the time radiation stops mattering and the time the cosmological
constant starts to, with time read as conformal time `η` (`a = 1` at `η = 1`, today). There ΛCDM's expansion is
matter's alone (Einstein and de Sitter 1932): `a(η) = η²`, which `scale_from_friedmann` checks
against Friedmann's equation, and a ripple grows in step with it, `δ = δ₀·a`, which
`contrast_from_growth` checks against the growth equation. The era is taken from `η = 1/10`
to `η = 1/2`, so `a` from 1/100 to 1/4 (redshift 99 to 3), where radiation (about 3% of matter at the start) and
the cosmological constant (about 3% at the end) are left out. `δ₀ = 10⁻⁵`, the ripples' size, is one of the model's
fitted numbers.

This kit is on the library's fractions and isn't the sheet's own model (that is `exact`, on the constructive reals, below); the
combined Standard Model and gravity sheet, whose numbers are those fractions, hands it over for K5. Only K5 is
claimed from it. The scale factor is matter's alone at every time, so it is not ΛCDM's today, when the
cosmological constant dominates, and K1 and K2 are not claimed from it. The occupancy is left at 0 and the
afterglow at one even temperature, 2.725 K, so K3 is not claimed from it either. -/
def matterEra : Cosmos fractionScalars :=
  { scale := fun η => η * η, now := 1,
    recession := fun d => 2 * d,
    stretch := fun t _ => 1 / (t * t),
    occupancyT := fun _ _ _ _ => 0,
    Dir := Unit, afterglowTemp := fun _ => 2725 / 1000,
    contrast := fun η => η * η / 100000,
    matterStart := 1 / 10, matterEnd := 1 / 2,
    angleExcess := fun _ => 0 }

/-- The one number this sheet predicts: K7's, in millikelvin. -/
def predictLCDM : String → Option Int := fun k => if k = "K7" then some 5151 else none

/-- The matter era alone, on the library's fractions. The combined Standard Model and gravity sheet hands this over
(its numbers are those fractions); this sheet's own model, `exact` below, is on the constructive reals. -/
def matterModel : Model := { cosmos := some matterEra, predict := predictLCDM }

/-- The sheet's scale factor solves Friedmann's equation for matter alone, at every fraction: its slope squared is four
times its height. -/
theorem scale_from_friedmann (q : Fraction) : MatterEra.SolvesFriedmann (α := Fraction) matterEra.scale q :=
  MatterEra.friedmann q

/-- The sheet's ripple solves the growth equation in the sheet's own universe, at every fraction but 0. -/
theorem contrast_from_growth (q : Fraction) (hq : q ≠ 0) :
    MatterEra.GrowsAt (α := Fraction) matterEra.scale matterEra.contrast q :=
  MatterEra.growing_mode (c := (100000 : Fraction)⁻¹)
    (fun (y : Fraction) => (OrderedFieldFacts.div_def (y * y) 100000 : y * y / 100000 = y * y * (100000 : Fraction)⁻¹))
    (apart_iff_ne.mpr hq)

/-! Both equations say something. At η = 1/2 the universe is a quarter of its size today and is 1 steep, and 1² = 4 × 1/4. A
universe whose size grows as η, as it does while radiation rules, is refused by both, here at time 1, with the same ripple. -/

example : 2 * (1 / 2 : Fraction) = 1 ∧ (1 : Fraction) * 1 = 4 * (1 / 2 * (1 / 2)) := by decide +kernel
example : ¬ MatterEra.SolvesFriedmann (fun y : Fraction => 1 * y) 1 := by
  intro ⟨s, h, e⟩
  obtain rfl := h.unique (Slope.hasSlope_line 1 1)
  exact absurd e (by decide +kernel)
example : ¬ MatterEra.GrowsAt (fun y : Fraction => 1 * y) (fun y => y * y) 1 := by
  intro ⟨a', H, d, dd, ha, hd, hb, e, growth⟩
  obtain rfl := ha.unique (Slope.hasSlope_line 1 1)
  obtain rfl := hd.unique (Slope.hasSlope_square 1)
  obtain rfl := hb.unique (Slope.bends_square 1)
  have eH : H = 1 := by
    calc H = 1 * 1 * H := by constructive_ring
      _ = 1 := e
  subst eH
  exact absurd growth (by decide +kernel)

/-- K5 for the matter era alone: from redshift 99 to 3 the ripple keeps growing, in step with the scale factor. -/
theorem k5_matter : Statement .K5 matterModel := by
  refine (Agreement.K5_iff (α := Fraction) matterEra).mpr ?_
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro (t : Fraction) (t' : Fraction) h1 h2 _
    have h1' : (1 / 10 : Fraction) ≤ t := h1
    have h2' : t < t' := h2
    have h0 : (0 : Fraction) < 1 / 10 := by decide +kernel
    have ht : (0 : Fraction) ≤ t := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_lt_of_le h0 h1')
    have h := OrderedFieldFacts.mul_lt_mul_of_pos_right (OrderedFieldFacts.mul_self_lt_mul_self ht h2')
      (show (0 : Fraction) < (100000 : Fraction)⁻¹ by decide +kernel)
    rw [← OrderedFieldFacts.div_def, ← OrderedFieldFacts.div_def] at h
    exact h
  · intro (t : Fraction) h1 _
    refine Near.of_eq ?_ ?_
    · show t * t / 100000 * (1 / 10 * (1 / 10)) = 1 / 10 * (1 / 10) / 100000 * (t * t)
      constructive_field
    · show (0 : Fraction) ≤ 1 / 10 * (1 / 10) / 100000 * (t * t) / 10
      have := OrderedFieldFacts.mul_self_nonneg t
      constructive_arith

open Formula in
/-- T₀·(1 + z), in millikelvin: radiation in an expanding universe cools in step with the stretch of its
wavelengths. -/
def earlierTemp : Formula := .mul (.input "T0") (.add (.nat 1) (.input "z"))


theorem k7_value :
    ∃ x : Fraction, Formula.Eval (inputEnv fractionScalars inputs) earlierTemp x ∧ InRange (sc := fractionScalars) "K7" x := by
  refine ⟨_, .mul (.input rfl) (.add .nat (.input rfl)), ?_⟩
  exact InRange.of (4880, 5280) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))

/-! ### The sheet's model, on the constructive reals

With matter and the cosmological constant (radiation left out, as it is after redshift a few thousand) and space
flat, Friedmann's equation has the solution `a(t) ∝ sinh^(2/3)(3√Ω_Λ·H₀t/2)` (Peebles 1993, §13). Time is read
in units of `2/(3√Ω_Λ·H₀)`, about 11.6 billion years, and from now, so `a = 1` at `t = 0`, with Ω_Λ = 0.685, one of
the model's fitted numbers (Planck 2018: 0.6847 ± 0.0073). That `a` solves Friedmann's equation is general
relativity's result, taken as given here and not checked in Lean.

`RealityCheck/Expansion.lean` works the curve out: read from now, it is the cube root of g(t)² with
g(t) = ((1 + μ)eᵗ + (1 − μ)e⁻ᵗ)/2 and μ = 1/√Ω_Λ, and counted from its start it is (sinh u / sinh u₀)^(2/3) with
tanh u₀ = √Ω_Λ (`growth_from_start`, `start_ratio`). Planck's spectrum is on the same reals
(`RealityCheck/HeatRadiation.lean`), so one model carries K1, K3 and K7, and the ripples too (K5): the scale factor grows
through the whole matter era. -/

/-- The afterglow: today's 2.72548 K in one direction, and one part in 10⁵ warmer in another, the size of the model's fitted starting
ripples. Its unevenness in full needs those ripples carried to the last scattering, which is not done here. -/
def afterglow (warmer : Bool) : Fraction := if warmer then 272548 / 100000 * (1 + 1 / 100000) else 272548 / 100000

/-- The universe from the matter era to now: the curve above, with recession speeds at the rate now times the distance (exactly so in
an even, expanding universe, for distances measured today) and a distant event slowed by `a(now)/a(t)`; Planck's photons per mode
1/(e^(ν/T) − 1), with frequencies in units of `k_B·(1 K)/h` and temperatures in kelvin; the afterglow; and a small ripple 10⁻⁵·a, the
matter era's growing mode, from `a = 1/100` to `a = 1/4` (redshift 99 to 3). Space is flat, the model's assumption. -/
def exactCosmos : Cosmos constructiveRealScalars :=
  { Expansion.cosmos with
    occupancyT := HeatRadiation.photons
    Dir := Bool
    afterglowTemp := fun d => ConstructiveReal.ofFraction (afterglow d)
    contrast := fun t => Expansion.scale t * ConstructiveReal.ofFraction (1 / 100000)
    matterStart := Expansion.matterStart
    matterEnd := Expansion.matterEnd }

/-- The sheet's model: the universe on the constructive reals, and the one predicted number. -/
def exact : Model := { sc := constructiveRealScalars, cosmos := some exactCosmos, predict := predictLCDM }

/-- K1: the scale factor grows now at the rate at which nearby galaxies recede, and a distant event is seen slowed by the factor the
universe has grown since. -/
theorem k1_exact : Statement .K1 exact := Expansion.k1

/-- K3: Planck's spectrum at every temperature, and an afterglow even to a part in 10³ but not perfectly even. -/
theorem k3_exact : Statement .K3 exact := by
  show Goals.K3 exactCosmos
  refine ⟨HeatRadiation.photons_pos, HeatRadiation.photons_falls,
    fun T hT => ⟨(1 : ConstructiveReal), ConstructiveOrderedField.zero_lt_one, fun ν hν h =>
      HeatRadiation.photons_steps T 1 ν hT ConstructiveOrderedField.zero_lt_one hν h⟩,
    fun l T ν hT hν hT' hν' _ => HeatRadiation.photons_scale l T ν hT hν hT' hν', fun (d : Bool) (d' : Bool) => ⟨?_, ?_, ?_⟩,
    ⟨true, false, .inr ?_⟩⟩
  · exact ConstructiveReal.lt_of_fractions (p := 0) (q := afterglow d) (by cases d <;> decide +kernel)
  · exact ConstructiveReal.of_fractions (p := ((1000 : Int) : Fraction) * (afterglow d + -afterglow d')) (q := afterglow d)
      (by cases d <;> cases d' <;> decide +kernel)
  · exact ConstructiveReal.of_fractions (p := ((1000 : Int) : Fraction) * (afterglow d' + -afterglow d)) (q := afterglow d)
      (by cases d <;> cases d' <;> decide +kernel)
  · exact ConstructiveReal.lt_of_fractions (p := afterglow false) (q := afterglow true) (by decide +kernel)

/-- K5: from redshift 99 to 3 the ripple keeps growing, in step with the scale factor. -/
theorem k5_exact : Statement .K5 exact := by
  show Goals.K5 exactCosmos
  have size : (0 : ConstructiveReal) < ConstructiveReal.ofFraction (1 / 100000) :=
    ConstructiveReal.lt_of_fractions (p := 0) (by decide +kernel)
  have pos : (0 : ConstructiveReal) < Expansion.scale Expansion.matterStart := by
    rw [Expansion.scale_at_start]; exact ConstructiveReal.lt_of_fractions (p := 0) (by decide +kernel)
  refine ⟨Expansion.start_before_end, ConstructiveOrderedField.mul_pos pos size, pos, ?_, ?_⟩
  · intro (t : ConstructiveReal) (t' : ConstructiveReal) h1 h2 _
    show Expansion.scale t * ConstructiveReal.ofFraction (1 / 100000) < Expansion.scale t' * ConstructiveReal.ofFraction (1 / 100000)
    have up := ConstructiveOrderedField.mul_pos (ConstructiveOrderedField.lt_iff_sub_pos.mp
      (Expansion.scale_rises (Expansion.growth_in_era h1) h2)) size
    refine ConstructiveOrderedField.lt_iff_sub_pos.mpr ?_
    generalize Expansion.scale t = a at *; generalize Expansion.scale t' = a' at *
    generalize ConstructiveReal.ofFraction (1 / 100000) = c at *
    rwa [show (a' - a) * c = a' * c - a * c by constructive_ring] at up
  · intro (t : ConstructiveReal) _ _
    refine NearPart.of_eq ?_ (ConstructiveOrderedField.mul_nonneg
      (ConstructiveOrderedField.le_of_lt (ConstructiveOrderedField.mul_pos pos size)) (Expansion.scale_nonneg t))
    show Expansion.scale t * ConstructiveReal.ofFraction (1 / 100000) * Expansion.scale Expansion.matterStart
      = Expansion.scale Expansion.matterStart * ConstructiveReal.ofFraction (1 / 100000) * Expansion.scale t
    generalize Expansion.scale t = a; generalize Expansion.scale Expansion.matterStart = s
    generalize ConstructiveReal.ofFraction (1 / 100000) = c
    constructive_ring

/-- K7, from the predicted number. -/
theorem k7_exact : Statement .K7 exact := NumGoal.of 5151 rfl (by decide)

/-- T₀·(1 + z) lands in the measured window on the constructive reals: with r = 1/100, it is 5151.1572 as r²·51511572. -/
theorem k7_value_exact : ∃ x : constructiveRealScalars.S,
    Formula.Eval (inputEnv constructiveRealScalars inputs) earlierTemp x ∧ InRange (sc := constructiveRealScalars) "K7" x := by
  refine ⟨_, .mul (.input rfl) (.add .nat (.input rfl)), ?_⟩
  have e : (100 : ConstructiveReal) * ConstructiveReal.reciprocal 100 (ConstructiveOrderedField.natCast_pos 99) = 1 := ConstructiveOrderedField.mul_recip _ _
  refine InRange.of (4880, 5280) (by decide) ?_ ?_
  · show (4880 : ConstructiveReal) ≤ 272548 * ConstructiveReal.reciprocal 100 (ConstructiveOrderedField.natCast_pos 99) *
      (1 + 89 * ConstructiveReal.reciprocal 100 (ConstructiveOrderedField.natCast_pos 99))
    generalize ConstructiveReal.reciprocal 100 _ = r at *
    have rr := ConstructiveOrderedField.mul_nonneg (show (0 : ConstructiveReal) ≤ 2711572 from Expansion.num_nonneg 2711572) (ConstructiveOrderedField.mul_self_nonneg r)
    refine Slope.le_of_eq_add ?_ rr
    calc _ = 272548 * r * (100 * r + 89 * r) := by rw [e]
      _ = 4880 * ((100 * r) * (100 * r)) + 2711572 * (r * r) := by constructive_ring
      _ = _ := by rw [e]; constructive_ring
  · show 272548 * ConstructiveReal.reciprocal 100 (ConstructiveOrderedField.natCast_pos 99) *
      (1 + 89 * ConstructiveReal.reciprocal 100 (ConstructiveOrderedField.natCast_pos 99)) ≤ (5280 : ConstructiveReal)
    generalize ConstructiveReal.reciprocal 100 _ = r at *
    have rr := ConstructiveOrderedField.mul_nonneg (show (0 : ConstructiveReal) ≤ 1288428 from Expansion.num_nonneg 1288428) (ConstructiveOrderedField.mul_self_nonneg r)
    refine Slope.le_of_eq_add ?_ rr
    calc (5280 : ConstructiveReal) = 5280 * ((100 * r) * (100 * r)) := by rw [e]; constructive_ring
      _ = 272548 * r * (100 * r + 89 * r) + 1288428 * (r * r) := by constructive_ring
      _ = _ := by rw [e]

/-- K7's number, on the constructive reals. -/
def derivedExact : List (Derived exact.sc inputs) := [
  { key := "K7", formula := earlierTemp, note := "T₀·(1 + z), in millikelvin", proof := Derived.atDeclared k7_value_exact } ]

end LCDM

def lambdaCDM : Theory := {
  name := "ΛCDM, the standard model of cosmology",
  domains := [.cosmology],
  model := LCDM.exact, inputs := LCDM.inputs,
  met := [⟨.K1, LCDM.k1_exact⟩, ⟨.K3, LCDM.k3_exact⟩, ⟨.K5, LCDM.k5_exact⟩, ⟨.K7, LCDM.k7_exact⟩],
  derived := LCDM.derivedExact,
  about := "General relativity applied to an even, expanding universe of ordinary matter, light, cold dark matter and a cosmological constant, with six numbers fitted to the sky. It builds on general relativity and the Standard Model, so most of what it leans on is unproven here; its own results on the universe as a whole are derived in the literature, and four are proved in Lean, on the library's constructive reals and with no use of choice: the expansion now at the rate galaxies recede, from ΛCDM's own scale factor; Planck's spectrum; ripples growing in step with the scale factor in the matter era; and the afterglow's temperature at an earlier time, worked out from declared inputs. Sources: Planck 2018 results VI; Peebles, Principles of Physical Cosmology (1993); Dodelson, Modern Cosmology (2003); Weinberg, Cosmology (2008).",
  answers := [
  { id := "M1", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "M2", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "M4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M7", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "M8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M9", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M10", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M12", evidence := .input, value := some 612,
    note := "The baryon-to-photon ratio is one of its six fitted numbers: about 612 per 10¹² photons.",
    origin := "Planck Collaboration, 2018 results VI: cosmological parameters (2020)" },
  { id := "M14", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "F1", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "F2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F6", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "G1", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G2", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G3", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G4", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G5", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G6", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G7", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G8", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G9", evidence := .adapted,
    note := "Each galaxy sits in a cold dark matter halo; simulations give the halo's shape, and its mass is fitted to the curve.",
    origin := "Navarro, Frenk and White (1996); Begeman (1989)" },
  { id := "G10", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G11", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G13", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G14", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "L1", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "L2", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "L3", evidence := .forcedFit,
    note := "Three space directions and one time are assumed." },
  { id := "L4", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "L5", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "L7", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "Q1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q7", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "Q8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q9", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q10", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q12", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T2", evidence := .partly,
    note := "Entropy rises from the assumed smooth start as structure forms.",
    origin := "Penrose (1979)" },
  { id := "T3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "C1", evidence := .partly,
    note := "Energy is conserved locally; no total energy is defined for the expanding universe.",
    origin := "Peebles, Principles of Physical Cosmology (1993)" },
  { id := "C2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "C3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "C4", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "K1", evidence := .proved, proofs := [``LCDM.k1_exact, ``RealityCheck.Expansion.near_rate, ``RealityCheck.Expansion.growth_from_start, ``RealityCheck.Expansion.start_ratio],
    built := "the scale factor is ΛCDM's own matter-plus-Λ curve, a(t) ∝ sinh^(2/3), with the rate today and the recession worked out from it in Lean (Expansion.near_rate); that this curve solves Friedmann's equation is taken as given",
    note := "Proved in Lean, with no use of choice, with ΛCDM's own scale factor for matter and the cosmological constant, a(t) ∝ sinh^(2/3)(3√Ω_Λ·H₀t/2) with the fitted Ω_Λ = 0.685. Read from now it is the cube root of ((1 + μ)eᵗ + (1 − μ)e⁻ᵗ)²/4 with μ = 1/√Ω_Λ, and counted from its start it is the sinh curve (Expansion.growth_from_start). It grows now at the rate H₀ = (2/3)·μ in the sheet's unit of time, worked out by squeezing it between cubes (Expansion.near_rate), and nearby galaxies recede at H₀ times their distance. Thin in places: recession at H·d and the slowing by a(now)/a(t) hold in any even, expanding universe, so the substance is the scale factor's own rate today. Taken as given: that this a(t) solves Friedmann's equation (general relativity's result, not checked here). No value of H₀ is asked; its fitted value and the two ways of measuring it disagree.",
    origin := "Friedmann (1922); Lemaître (1927); Planck Collaboration, 2018 results VI: cosmological parameters (2020)" },
  { id := "K2", evidence := .input,
    note := "The cosmological constant is fitted to make it so. The sheet's scale factor would bend upward now (in flat space the expansion speeds up once Ω_Λ is above a third), but Ω_Λ is fitted to the expansion's history, supernovae included, so this is not claimed as met and not proved here.",
    origin := "Riess et al. (1998); Perlmutter et al. (1999)" },
  { id := "K3", evidence := .proved, proofs := [``LCDM.k3_exact, ``RealityCheck.HeatRadiation.photons_pos, ``RealityCheck.HeatRadiation.photons_falls, ``RealityCheck.HeatRadiation.photons_steps, ``RealityCheck.HeatRadiation.photons_scale],
    note := "Proved in Lean, with no use of choice: heat radiation is Planck's occupancy 1/(e^(hν/kT) − 1) at every temperature (positive, falling with frequency, 1 + 1/n multiplying as frequencies add, a function of ν/T alone), with the library's own exponential on its constructive reals (RealityCheck.HeatRadiation). Thin in places: the afterglow is handed over as two directions, today's 2.72548 K and one part in 10⁵ warmer, the size of the model's fitted starting ripples; the pattern of its unevenness (the ripples carried to the last scattering) is not worked out here, and its temperature today is measured, not predicted. That a hot early universe leaves blackbody light is the model's result, taken as given.",
    origin := "Planck (1900); Alpher and Herman (1948); Fixsen (2009)" },
  { id := "K4", evidence := .established, value := some 2470,
    note := "Given the baryon density, standard nucleosynthesis gives 24.7% helium by mass. Not in Lean here: the share comes from a network of nuclear reaction rates followed numerically through the first minutes (the neutrons' freeze-out, their decay, the wait for deuterium). A one-line freeze-out estimate needs the exponential, which the formula language lacks, and a fitted freeze-out temperature, and is too rough for a window 5% wide.",
    origin := "Cyburt, Fields, Olive and Yeh (2016)" },
  { id := "K5", evidence := .proved, proofs := [``LCDM.k5_exact, ``RealityCheck.Expansion.scale_rises, ``RealityCheck.Expansion.scale_at_start, ``RealityCheck.Expansion.scale_at_end, ``LCDM.k5_matter, ``LCDM.contrast_from_growth, ``LCDM.scale_from_friedmann, ``RealityCheck.MatterEra.growing_mode, ``RealityCheck.MatterEra.friedmann],
    note := "Proved in Lean, with no use of choice, for redshift 99 to 3, with ΛCDM's own scale factor (matter and the cosmological constant) and the ripple δ = 10⁻⁵·a, the matter era's growing mode. The scale factor grows at every time after the start (Expansion.scale_rises), and the era runs from a = 1/100 to a = 1/4, exactly. That δ ∝ a solves the linear growth equation is proved for matter alone, with no use of choice (RealityCheck.MatterEra), for the matter-era kit on the rationals, which the combined Standard Model and gravity sheet hands over. A weak spot: with the cosmological constant in the expansion the exact growing mode lags δ ∝ a slightly, under 1% by redshift 3 (Heath 1977), and that correction is left out, not derived. Taken as given: Friedmann's equation and the growth equation (general relativity's results). The starting ripples' size is fitted, and the later, non-linear growth into galaxies is simulations', not Lean's.",
    origin := "Heath (1977); Peebles (1980); Dodelson, Modern Cosmology (2003)" },
  { id := "K6", evidence := .forcedFit, value := some 0,
    note := "Flat space is assumed in the six-parameter model; inflation, outside it, is the usual reason given.",
    origin := "Guth (1981); Planck Collaboration, 2018 results VI: cosmological parameters (2020)" },
  { id := "K7", evidence := .proved, value := some 5151, proofs := [``LCDM.k7_exact, ``LCDM.k7_value_exact, ``LCDM.k7_value],
    note := "5.151 K: today's 2.72548 K times 1 + z = 1.89, worked out in Lean from declared inputs and proved to lie in the measured window. That radiation cools as 1 + z is the model's own result for light in an expanding universe, written in as the formula, not yet derived in Lean from the expansion. It is one multiplication, so this is a thin pass.",
    origin := "Tolman (1934); Muller et al. (2013)" },
  { id := "N1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N5", evidence := .input, value := some 290,
    note := "The cosmological constant is fitted: about 2.9 × 10⁻¹²² in Planck units.",
    origin := "Planck Collaboration, 2018 results VI: cosmological parameters (2020)" },
  { id := "N6", evidence := .notYet,
    note := "Says nothing about this." }
] }

end Theories
