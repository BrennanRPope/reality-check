import RealityCheck.Basic
import RealityCheckCalculus.Ripples

/-!
# ΛCDM, the standard model of cosmology: a first-pass answer sheet

General relativity applied to an even, expanding universe filled with ordinary matter, light, cold dark matter and
a cosmological constant, starting hot and nearly smooth, with six numbers fitted to the sky. Sources: Planck
Collaboration, 2018 results VI (2020); Peebles, Principles of Physical Cosmology (1993); Dodelson, Modern
Cosmology (2003); Weinberg, Cosmology (2008).

A first pass, written Dec 5, 2026. Corrections welcome.
Only a target proved in Lean counts as met, and this sheet meets two: the afterglow's temperature at redshift 0.89
(K7), worked out in Lean as today's temperature times 1 + z from declared inputs (that formula is the model's own
result for light in an expanding universe, written in and not derived in Lean); and the growth of ripples in step
with the scale factor in the matter era (K5), from the matter-only solution of Friedmann's equation and the linear
growth equation, checked with Mathlib's derivatives in `RealityCheckCalculus.Ripples` (added Dec 6, 2026). ΛCDM is a model built on two other
theories, so most of what it leans on is marked unproven here (taken as given from general relativity or the
Standard Model), and its own six numbers are forced fits. What it derives itself, the expansion history, the
afterglow and the light elements, is worked out with differential equations and simulations, not in Lean, so
those are marked checked; the expansion today and the afterglow's spectrum need the exponential and its
relatives, which the rationals lack. Dark matter and the cosmological constant are named
but not explained.

Domain: cosmology. It claims the universe as a whole and leans on general relativity and the Standard Model
for everything else, so the other targets are outside its domain.
-/

namespace Theories

open RealityCheck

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
matter's alone (Einstein and de Sitter 1932): `a(η) = η²`, which `RealityCheckCalculus.Ripples.friedmann` checks
against Friedmann's equation, and a ripple grows in step with it, `δ = δ₀·a`, which
`RealityCheckCalculus.Ripples.growing_mode` checks against the growth equation. The era is taken from `η = 1/10`
to `η = 1/2`, so `a` from 1/100 to 1/4 (redshift 99 to 3), where radiation (about 3% of matter at the start) and
the cosmological constant (about 3% at the end) are left out. `δ₀ = 10⁻⁵`, the ripples' size, is one of the model's
fitted numbers.

Only K5 is claimed from this kit. The scale factor is matter's alone at every time, so it is not ΛCDM's today, when
the cosmological constant dominates: its rate today (`recession`, with `H = 2` in these units) is
Einstein–de Sitter's, and K1 and K2 are not claimed from it. The slowing of distant events is `a₀/a`, true in any
even expanding universe. Planck's spectrum needs the exponential, which the rationals lack, so the occupancy is
left at 0 and K3 is not claimed; the afterglow is set to one even temperature, 2.725 K. Space is flat, the
model's assumption (K6). -/
def matterEra : Cosmos ratScalars :=
  { scale := fun η => η * η, now := 1,
    recession := fun d => 2 * d,
    stretch := fun t => 1 / (t * t),
    occupancyT := fun _ _ => 0,
    Dir := Unit, afterglowTemp := fun _ => 2725 / 1000,
    contrast := fun η => η * η / 100000,
    matterStart := 1 / 10, matterEnd := 1 / 2,
    angleExcess := fun _ => 0 }

def model : Model :=
  { cosmos := some matterEra,
    predict := fun k => if k = "K7" then some 5151 else none }

/-- The sheet's scale factor is the calculus kit's `a(η) = η²`, at every rational time. -/
theorem scale_from_friedmann (q : Rat) :
    ((q * q : Rat) : ℝ) = Ripples.scale q ∧ deriv Ripples.scale q ^ 2 = 4 * Ripples.scale q := by
  refine ⟨?_, Ripples.friedmann q⟩
  push_cast; simp [Ripples.scale]; ring

/-- The sheet's ripple is the calculus kit's `δ₀·a(η)`, and solves the growth equation at every rational time
but 0. -/
theorem contrast_from_growth (q : Rat) (hq : q ≠ 0) :
    ((q * q / 100000 : Rat) : ℝ) = (1 / 100000 : ℝ) * Ripples.scale q ∧
      Ripples.growthOp (fun η => (1 / 100000 : ℝ) * Ripples.scale η) q = 0 := by
  refine ⟨?_, Ripples.growing_mode _ _ (by exact_mod_cast hq)⟩
  push_cast; simp [Ripples.scale]; ring

/-- K5: from redshift 99 to 3 the ripple keeps growing, in step with the scale factor. -/
theorem k5 : Statement .K5 model := by
  show Goals.K5 matterEra
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (1 / 10 : Rat) < 1 / 2; norm_num
  · show (0 : Rat) < 1 / 10 * (1 / 10) / 100000; norm_num
  · show (0 : Rat) < 1 / 10 * (1 / 10); norm_num
  · intro (t : Rat) (t' : Rat) h1 h2 h3
    show t * t / 100000 < t' * t' / 100000
    have h1' : (1 / 10 : Rat) ≤ t := h1
    have h2' : t < t' := h2
    have : t * t < t' * t' := by nlinarith
    linarith
  · intro (t : Rat) h1 _
    have h1' : (1 / 10 : Rat) ≤ t := h1
    show t * t / 100000 * (1 / 10 * (1 / 10)) - 1 / 10 * (1 / 10) / 100000 * (t * t) ≤
        1 / 10 * (1 / 10) / 100000 * (t * t) / 10 ∧
      1 / 10 * (1 / 10) / 100000 * (t * t) - t * t / 100000 * (1 / 10 * (1 / 10)) ≤
        1 / 10 * (1 / 10) / 100000 * (t * t) / 10
    constructor <;> nlinarith [sq_nonneg t]

open Formula in
/-- T₀·(1 + z), in millikelvin: radiation in an expanding universe cools in step with the stretch of its
wavelengths. -/
def earlierTemp : Formula := .mul (.input "T0") (.add (.nat 1) (.input "z"))

theorem k7_number : Statement .K7 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]

theorem k7_value :
    ∃ x : Rat, Formula.Eval (inputEnv ratScalars inputs) earlierTemp x ∧ InRange (sc := ratScalars) "K7" x := by
  refine ⟨_, .mul (.input rfl) (.add .nat (.input rfl)), ?_⟩
  exact InRange.of (4880, 5280) (by decide) (ratLe _ _ (by decide +kernel)) (ratLe _ _ (by decide +kernel))

end LCDM

def lambdaCDM : Theory := {
  name := "ΛCDM, the standard model of cosmology",
  domains := [.cosmology],
  model := LCDM.model, inputs := LCDM.inputs,
  met := [⟨.K5, LCDM.k5⟩, ⟨.K7, LCDM.k7_number⟩],
  derived := [
    { key := "K7", formula := LCDM.earlierTemp, note := "T₀·(1 + z), in millikelvin", proof := Derived.atDeclared LCDM.k7_value } ],
  about := "General relativity applied to an even, expanding universe of ordinary matter, light, cold dark matter and a cosmological constant, with six numbers fitted to the sky. It builds on general relativity and the Standard Model, so most of what it leans on is unproven here; its own results on the universe as a whole are derived in the literature, not in Lean, but for two: the afterglow's temperature at an earlier time, worked out in Lean from declared inputs, and ripples growing in step with the scale factor in the matter era, from the matter-only expansion and the growth equation checked with Mathlib's calculus. Sources: Planck 2018 results VI; Peebles, Principles of Physical Cosmology (1993); Dodelson, Modern Cosmology (2003); Weinberg, Cosmology (2008).",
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
  { id := "K1", evidence := .established,
    note := "Friedmann's equations with its contents give the expansion; the rate today is fitted, and the two ways of measuring it disagree. Not in Lean here: with matter and the cosmological constant the scale factor is a(t) ∝ sinh^(2/3)(3√Ω_Λ·H₀t/2), and the slowing of distant events needs it from today back to a universe 2.2 times smaller, where the cosmological constant matters. The rationals lack that function, and a model built on Mathlib's reals can't yet go through the runner (Lean can't compile it). The matter-era scale factor this sheet uses for K5 is not ΛCDM's today.",
    origin := "Friedmann (1922); Planck Collaboration, 2018 results VI: cosmological parameters (2020); Riess et al. (2022)" },
  { id := "K2", evidence := .input,
    note := "The cosmological constant is fitted to make it so.",
    origin := "Riess et al. (1998); Perlmutter et al. (1999)" },
  { id := "K3", evidence := .established,
    note := "A hot early universe leaves blackbody light, even to a part in 10⁵; its temperature today is measured, not predicted. Not in Lean here: Planck's occupancy 1/(e^(hν/kT) − 1) needs the exponential, which the rationals lack. The calculus layer has it over Mathlib's reals (RealityCheckCalculus.Planck), but a model built on the reals can't yet go through the runner. The afterglow's unevenness would also need the fitted starting ripples carried to the last scattering.",
    origin := "Alpher and Herman (1948); Fixsen (2009)" },
  { id := "K4", evidence := .established, value := some 2470,
    note := "Given the baryon density, standard nucleosynthesis gives 24.7% helium by mass. Not in Lean here: the share comes from a network of nuclear reaction rates followed numerically through the first minutes (the neutrons' freeze-out, their decay, the wait for deuterium). A one-line freeze-out estimate needs the exponential, which the formula language lacks, and a fitted freeze-out temperature, and is too rough for a window 5% wide.",
    origin := "Cyburt, Fields, Olive and Yeh (2016)" },
  { id := "K5", evidence := .proved, proofs := [``LCDM.k5, ``LCDM.contrast_from_growth, ``LCDM.scale_from_friedmann, ``RealityCheck.Ripples.growing_mode, ``RealityCheck.Ripples.friedmann],
    note := "In the matter era a ripple grows in step with the scale factor: proved in Lean for redshift 99 to 3, in conformal time, with a = η² and δ = 10⁻⁵·a. The calculus layer checks with Mathlib's derivatives that a = η² solves Friedmann's equation for matter alone and that δ ∝ a solves the linear growth equation; the sheet proves its rational pieces are those, then the goal. Taken as given: Friedmann's equation and the growth equation (general relativity's results), and leaving out radiation and the cosmological constant inside the era (each about 3% at its ends). The starting ripples' size is fitted, and the later, non-linear growth into galaxies is simulations', not Lean's.",
    origin := "Peebles (1980); Dodelson, Modern Cosmology (2003)" },
  { id := "K6", evidence := .forcedFit, value := some 0,
    note := "Flat space is assumed in the six-parameter model; inflation, outside it, is the usual reason given.",
    origin := "Guth (1981); Planck Collaboration, 2018 results VI: cosmological parameters (2020)" },
  { id := "K7", evidence := .proved, value := some 5151, proofs := [``LCDM.k7_value],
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
