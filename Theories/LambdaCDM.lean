import RealityCheck.Basic

/-!
# ΛCDM, the standard model of cosmology: a first-pass answer sheet

General relativity applied to an even, expanding universe filled with ordinary matter, light, cold dark matter and
a cosmological constant, starting hot and nearly smooth, with six numbers fitted to the sky. Sources: Planck
Collaboration, 2018 results VI (2020); Peebles, Principles of Physical Cosmology (1993); Dodelson, Modern
Cosmology (2003); Weinberg, Cosmology (2008).

A first pass, written Dec 5, 2026. Corrections welcome.
Only a target proved in Lean counts as met, and this sheet meets one: the afterglow's temperature at redshift 0.89
(K7), worked out in Lean as today's temperature times 1 + z from declared inputs. That formula is the model's
own result for light in an expanding universe, written in and not derived in Lean. ΛCDM is a model built on two other
theories, so most of what it leans on is marked unproven here (taken as given from general relativity or the
Standard Model), and its own six numbers are forced fits. What it derives itself, the expansion history, the
afterglow, the light elements and the growth of structure, is worked out with differential equations and
simulations, not in core Lean, so those are marked checked. Dark matter and the cosmological constant are named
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

def model : Model :=
  { predict := fun k => if k = "K7" then some 5151 else none }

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
  met := [⟨.K7, LCDM.k7_number⟩],
  derived := [
    { key := "K7", formula := LCDM.earlierTemp, note := "T₀·(1 + z), in millikelvin", proof := Derived.atDeclared LCDM.k7_value } ],
  about := "General relativity applied to an even, expanding universe of ordinary matter, light, cold dark matter and a cosmological constant, with six numbers fitted to the sky. It builds on general relativity and the Standard Model, so most of what it leans on is unproven here; its own results on the universe as a whole are derived in the literature, not in Lean, but for one number: the afterglow's temperature at an earlier time, worked out in Lean from declared inputs. Sources: Planck 2018 results VI; Peebles, Principles of Physical Cosmology (1993); Dodelson, Modern Cosmology (2003); Weinberg, Cosmology (2008).",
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
    note := "Friedmann's equations with its contents give the expansion; the rate today is fitted, and the two ways of measuring it disagree.",
    origin := "Friedmann (1922); Planck Collaboration, 2018 results VI: cosmological parameters (2020); Riess et al. (2022)" },
  { id := "K2", evidence := .input,
    note := "The cosmological constant is fitted to make it so.",
    origin := "Riess et al. (1998); Perlmutter et al. (1999)" },
  { id := "K3", evidence := .established,
    note := "A hot early universe leaves blackbody light, even to a part in 10⁵; its temperature today is measured, not predicted.",
    origin := "Alpher and Herman (1948); Fixsen (2009)" },
  { id := "K4", evidence := .established, value := some 2470,
    note := "Given the baryon density, standard nucleosynthesis gives 24.7% helium by mass.",
    origin := "Cyburt, Fields, Olive and Yeh (2016)" },
  { id := "K5", evidence := .established,
    note := "In the matter era ripples grow in step with the scale factor (linear theory, then simulations); the starting ripples' size and tilt are fitted.",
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
