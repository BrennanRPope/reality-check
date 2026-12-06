import RealityCheck.Basic
import RealityCheck.Derive

/-!
# General relativity (1915): a first-pass answer sheet

Einstein's theory of gravity on its own: spacetime is curved by energy and momentum, and free bodies follow its
straightest paths. Matter is put in by hand; there are no quanta. Sources: Einstein (1915, 1916); Misner, Thorne
and Wheeler, Gravitation (1973); Wald, General Relativity (1984); Will, "The Confrontation between General
Relativity and Experiment", Living Reviews in Relativity (2014).

A first pass, written Dec 5, 2026. Corrections welcome.
Only a target proved in Lean counts as met, and this sheet meets two, both as numbers worked out from declared
inputs with a Lean proof that the value lies in the measured window. G3, light bending at the Sun's limb, uses
the Sun's GM, the speed of light, the Sun's radius and π (none of them a light-bending measurement) in the
formula 4GM/(c²R). G11, the radar delay past the Sun, uses the Sun's GM and the speed of light (neither of them
a delay measurement) in the delay coefficient 2GM/c³. Both formulas are general relativity's weak-field results
and are written here, not yet derived in Lean from the field equations. The other strong answers (Mercury,
redshift, waves, the binary pulsar, frame dragging) need differential geometry and are marked "in the
literature, not yet in Lean". The flat-spacetime targets L1, L2, L4 and L5 are proved on the special relativity sheet; they hold in general
relativity only locally, and this sheet does not copy those proofs and claim them.

Domains: gravity, and spacetime and motion. General relativity on its own claims gravity and the spacetime
it curves (special relativity is its local limit). The universe as a whole is ΛCDM's sheet, so the cosmology
targets are outside this one's domain.
-/

namespace Theories

open RealityCheck

namespace GR

/-- The measured constants the two numbers are worked out from. None is a measurement of light bending or of
the radar delay. -/
def inputs : List Input := [
  { name := "GM_sun", quantity := "GM_sun", num := 132712440018, den := 1, unit := "10⁹ m³/s²",
    source := "Solar mass parameter from planetary ephemerides (IAU 2015 nominal value)" },
  { name := "c", quantity := "c", num := 299792458, unit := "m/s", source := "Exact by definition of the metre (SI, 1983)" },
  { name := "R_sun", quantity := "R_sun", num := 695700000, unit := "m",
    source := "Solar radius from helioseismology (IAU 2015 nominal value; Haberreiter et al. 2008)" },
  { name := "pi", quantity := "pi", num := 314159265358979, den := 100000000000000, source := "mathematics" } ]

def model : Model :=
  { predict := fun k => if k = "G3" then some 1751170 else if k = "G11" then some 9850982 else none }

open Formula in
/-- 4·GM/(c²·R) radians, in microarcseconds: times 180·3600·10⁶/π. GM is declared in units of 10⁹ m³/s². -/
def bending : Formula :=
  .div (.mul (.mul (.mul (.nat 4) (.mul (.input "GM_sun") (.nat 1000000000))) (.nat 648000)) (.nat 1000000))
    (.mul (.mul (.pow (.input "c") 2) (.input "R_sun")) (.input "pi"))

theorem g3_number : Statement .G3 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]

theorem g3_value :
    ∃ x : Rat, Formula.Eval (inputEnv ratScalars inputs) bending x ∧ InRange (sc := ratScalars) "G3" x := by
  refine ⟨_, .div (.mul (.mul (.mul .nat (.mul (.input rfl) .nat)) .nat) .nat)
    (.mul (.mul (.pow (.input rfl)) (.input rfl)) (.input rfl)) ?_, ?_⟩
  · exact ratNe _ _ (by decide +kernel)
  · exact InRange.of (1750750, 1751450) (by decide) (ratLe _ _ (by decide +kernel)) (ratLe _ _ (by decide +kernel))

open Formula in
/-- 2·GM/c³ seconds, in picoseconds: times 10¹². The one-way delay of a signal passing the Sun is this
coefficient times the logarithm of a ratio of distances; the 2 is 1 + γ with γ = 1. GM is declared in units of
10⁹ m³/s². -/
def delay : Formula :=
  .div (.mul (.mul (.nat 2) (.mul (.input "GM_sun") (.nat 1000000000))) (.nat 1000000000000))
    (.pow (.input "c") 3)

theorem g11_number : Statement .G11 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model]

theorem g11_value :
    ∃ x : Rat, Formula.Eval (inputEnv ratScalars inputs) delay x ∧ InRange (sc := ratScalars) "G11" x := by
  refine ⟨_, .div (.mul (.mul .nat (.mul (.input rfl) .nat)) .nat) (.pow (.input rfl)) ?_, ?_⟩
  · exact ratNe _ _ (by decide +kernel)
  · exact InRange.of (9850858, 9851312) (by decide) (ratLe _ _ (by decide +kernel)) (ratLe _ _ (by decide +kernel))

end GR

def generalRelativity : Theory := {
  name := "General relativity (1915)",
  domains := [.gravity, .motion],
  model := GR.model, inputs := GR.inputs,
  met := [⟨.G3, GR.g3_number⟩, ⟨.G11, GR.g11_number⟩],
  derived := [
    { key := "G3", formula := GR.bending, note := "4GM/(c²R), in microarcseconds", proof := Derived.atDeclared GR.g3_value },
    { key := "G11", formula := GR.delay, note := "2GM/c³, in picoseconds", proof := Derived.atDeclared GR.g11_value } ],
  about := "Einstein's theory of gravity on its own: curved spacetime, with matter put in by hand and no quanta. Its classic predictions are derived in the literature but need differential geometry, which core Lean lacks; two numbers (light bending and the radar delay past the Sun) are worked out in Lean from declared inputs by its weak-field formulas. Sources: Einstein (1915, 1916); Misner, Thorne and Wheeler, Gravitation (1973); Wald, General Relativity (1984); Will, Living Reviews in Relativity (2014).",
  answers := [
  { id := "M1", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M2", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M4", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M5", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M6", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M7", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M8", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M9", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M10", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M11", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M12", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "M14", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "F1", evidence := .unproven,
    note := "Maxwell's field is added as matter (the Einstein–Maxwell equations); the force itself is not explained.",
    origin := "Reissner (1916); Wald, General Relativity (1984)" },
  { id := "F2", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "F3", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "F4", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "F5", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "F6", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "G1", evidence := .established,
    note := "The equivalence principle is the starting postulate, and free bodies follow geodesics whatever they are made of.",
    origin := "Einstein (1907, 1915); Will, Living Reviews in Relativity (2014)" },
  { id := "G2", evidence := .established,
    note := "Newton's 1/r² pull is the weak-field, slow-motion limit; G is a measured input.",
    origin := "Einstein (1915); Misner, Thorne and Wheeler, Gravitation (1973), ch. 18" },
  { id := "G3", evidence := .proved, value := some 1751170, proofs := [``GR.g3_value],
    note := "1.7512 arcseconds at the limb, twice Newton's value: 4GM/(c²R) worked out in Lean from the Sun's GM and radius, c and π, and proved to lie in the measured window. The formula is the theory's weak-field result, written in, not yet derived in Lean from the field equations.",
    origin := "Einstein (1915); Dyson, Eddington and Davidson (1920)" },
  { id := "G4", evidence := .established, value := some 4298,
    note := "42.98 arcseconds a century.",
    origin := "Einstein (1915)" },
  { id := "G5", evidence := .established,
    note := "Gravitational redshift, from the equivalence principle.",
    origin := "Einstein (1911); Pound and Rebka (1960)" },
  { id := "G6", evidence := .established,
    note := "Linearized waves travel at c with two polarizations.",
    origin := "Einstein (1916, 1918)" },
  { id := "G7", evidence := .partly,
    note := "The Schwarzschild and Kerr solutions; Hawking's area theorem; numerical relativity matches merger signals. The target can't be met yet: no window is set until the mass and distance of the black hole at our galaxy's centre are confirmed.",
    origin := "Schwarzschild (1916); Kerr (1963); Hawking (1971)" },
  { id := "G8", evidence := .established, value := some 392,
    note := "39.2 milliarcseconds a year for Gravity Probe B's orbit.",
    origin := "Lense and Thirring (1918); Schiff (1960); Everitt et al. (2011)" },
  { id := "G9", evidence := .ruledOut,
    note := "With only the visible mass, it predicts speeds that fall off far out; matching the curve needs unseen matter put in.",
    origin := "Begeman (1989)" },
  { id := "G10", evidence := .established, value := some (-2403),
    note := "The quadrupole formula gives a period change of −2.40263 × 10⁻¹² from the pulsar's measured period, eccentricity, periastron advance and γ. Not in Lean here: the formula has 5/3 powers, whose roots the rationals lack, and deriving it needs differential geometry.",
    origin := "Einstein (1918); Peters and Mathews (1963); Weisberg and Huang (2016)" },
  { id := "G11", evidence := .proved, value := some 9850982, proofs := [``GR.g11_value],
    note := "9.851 microseconds: the delay coefficient 2GM/c³, worked out in Lean from the Sun's GM and c and proved to lie in the measured window. The 2 is the theory's weak-field result (γ = 1: curved space adds as much delay as slowed clocks), written in, not yet derived in Lean from the field equations.",
    origin := "Shapiro (1964); Bertotti, Iess and Tortora (2003)" },
  { id := "G13", evidence := .notYet,
    note := "No quanta in the theory, so it gives a neutron no wave and no phase. The g in the measured shift is its weak-field limit." },
  { id := "G14", evidence := .notYet,
    note := "No quanta in the theory: a body on a geodesic can bounce to any height." },
  { id := "L1", evidence := .established,
    note := "Locally, yes. In a small enough region spacetime is flat and special relativity holds, which is where the special relativity sheet's Lean proofs apply; this sheet builds no curved-spacetime pieces in Lean (that needs differential geometry, not in core Lean), so it claims none of them.",
    origin := "Einstein (1905, 1915)" },
  { id := "L2", evidence := .established,
    note := "Local Lorentz invariance is built in; in a small enough region spacetime is flat and special relativity holds, which is where the special relativity sheet's Lean proofs apply; this sheet builds no curved-spacetime pieces in Lean (that needs differential geometry, not in core Lean), so it claims none of them.",
    origin := "Misner, Thorne and Wheeler, Gravitation (1973)" },
  { id := "L3", evidence := .forcedFit,
    note := "A four-dimensional spacetime of signature (3, 1) is assumed." },
  { id := "L4", evidence := .partly,
    note := "Signals stay inside light cones, but some exact solutions have closed timelike curves, and only an added condition (chronology protection) rules them out.",
    origin := "Gödel (1949); Hawking (1992)" },
  { id := "L5", evidence := .established,
    note := "Holds in every local frame, as in special relativity; not proved on this sheet.",
    origin := "Misner, Thorne and Wheeler, Gravitation (1973)" },
  { id := "L7", evidence := .established,
    note := "Holds in every local frame, as in special relativity; not proved on this sheet.",
    origin := "Einstein (1905)" },
  { id := "Q1", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q2", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q3", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q5", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q6", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q7", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q8", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q9", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q10", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q11", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "Q12", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "T2", evidence := .partly,
    note := "A black hole's horizon area never shrinks, which behaves like an entropy; ordinary entropy is outside the theory.",
    origin := "Hawking (1971); Bekenstein (1973)" },
  { id := "T3", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "T4", evidence := .partly,
    note := "Initial data fix the evolution both ways where the solution stays regular, but singularities cut it off.",
    origin := "Choquet-Bruhat (1952); Penrose (1965)" },
  { id := "T5", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "C1", evidence := .partly,
    note := "Energy is conserved locally (the stress tensor has no divergence), and in total for an isolated system; in an expanding universe no total energy is defined.",
    origin := "Arnowitt, Deser and Misner (1962); Noether (1918)" },
  { id := "C2", evidence := .partly,
    note := "Conserved locally, and in total for an isolated system.",
    origin := "Arnowitt, Deser and Misner (1962)" },
  { id := "C3", evidence := .partly,
    note := "Conserved locally, and in total for an isolated system.",
    origin := "Arnowitt, Deser and Misner (1962)" },
  { id := "C4", evidence := .unproven,
    note := "Comes from Maxwell's equations, added as matter." },
  { id := "K1", evidence := .established,
    note := "Friedmann's and Lemaître's expanding solutions; the rate is measured, not predicted.",
    origin := "Friedmann (1922); Lemaître (1927)" },
  { id := "K2", evidence := .forcedFit,
    note := "Possible with a cosmological constant chosen to match.",
    origin := "Einstein (1917); Riess et al. (1998)" },
  { id := "K3", evidence := .unproven,
    note := "The expansion is its own; the hot gas and its blackbody light need thermal and atomic physics from outside.",
    origin := "Alpher and Herman (1948)" },
  { id := "K4", evidence := .unproven,
    note := "Sets the expansion rate; the nuclear reactions come from outside.",
    origin := "Alpher, Bethe and Gamow (1948)" },
  { id := "K5", evidence := .partly,
    note := "Small ripples in pressureless matter grow in step with the scale factor; the starting ripples and the dark matter are put in.",
    origin := "Lifshitz (1946)" },
  { id := "K6", evidence := .forcedFit,
    note := "Flatness is a choice of starting conditions." },
  { id := "K7", evidence := .unproven,
    note := "Radiation in an expanding universe cools as 1 + z, which is this theory's redshift; the afterglow itself and its temperature today come from outside. Worked out in Lean on the ΛCDM sheet, not here.",
    origin := "Tolman (1934)" },
  { id := "N1", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "N2", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "N3", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." },
  { id := "N4", evidence := .input,
    note := "G is a measured input." },
  { id := "N5", evidence := .forcedFit,
    note := "The cosmological constant is a free number in the field equations.",
    origin := "Einstein (1917)" },
  { id := "N6", evidence := .notYet,
    note := "Says nothing about this: matter and quanta are outside the theory." }
] }

end Theories
