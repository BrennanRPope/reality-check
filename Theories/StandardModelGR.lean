import RealityCheck.Basic

/-!
# Standard Model + general relativity: a first-pass answer sheet

The Standard Model of particle physics with general relativity for gravity, and Friedmann's cosmology with a
cosmological constant for the universe as a whole. Sources: the Particle Data Group's Review of Particle
Physics; Weinberg, The Quantum Theory of Fields; Will, "The Confrontation between General Relativity and
Experiment", Living Reviews in Relativity (2014); Planck 2018 cosmological parameters.

Almost everything here is derived and computed, often to many digits, but not proved in Lean, so it is
marked checked. Postulates the theory starts from (relativity, the equivalence principle, the rules of
quantum mechanics) are marked checked with a note, since a theory's own starting points count. Measured inputs
the theory doesn't explain (19 Standard Model parameters, Newton's G, the cosmological constant, three
generations, which fields feel the weak force) are forced fits. Published Lean: Physlib (formerly HepLean,
github.com/leanprover-community/Physlib, built on Mathlib) formalizes the CKM matrix, the Standard Model's
anomaly cancellation conditions and the Higgs potential's minimum, which touch M4 and F5 but prove no target
here, and this sheet imports nothing beyond Reality Check.

A first pass, written Dec 3, 2026, to show how a mainstream theory fares under the same rule as any other
(Brennan: "I also think we should include the reality checks for leading theories"). Corrections welcome.
Only a target proved in Lean counts as met, so this sheet meets none.
-/

namespace Theories

open RealityCheck

def standardModelGR : Theory := {
  name := "Standard Model + general relativity",
  about := "The Standard Model of particle physics with general relativity and Friedmann cosmology with a cosmological constant: today's mainstream physics. Derived and computed, often to many digits, on most targets, but nothing is proved in Lean. Inputs it does not explain (masses, α, three generations, the cosmological constant) are forced fits. Sources: the Particle Data Group's Review of Particle Physics; Weinberg, The Quantum Theory of Fields; Will, Living Reviews in Relativity (2014); Planck 2018.",
  answers := [
  { id := "M1", evidence := .checked,
    note := "The electron is the lightest charged particle, so charge conservation keeps it; the proton is kept by baryon number, an accidental symmetry." },
  { id := "M2", evidence := .checked,
    note := "Decay rates are computed (the muon's from the Fermi constant, a fitted input); exponential decay is quantum mechanics' standard approximation." },
  { id := "M3", evidence := .checked,
    note := "Every quantum of a field is identical, so each kind has one mass; the masses themselves are fitted (N2, N3)." },
  { id := "M4", evidence := .forcedFit,
    note := "Hypercharges are chosen to match; anomaly cancellation ties them together (formalized in Physlib). Quarks never alone: see M10." },
  { id := "M5", evidence := .checked,
    note := "Spin ½ comes from the Lorentz group's spinor representation (Dirac)." },
  { id := "M6", evidence := .checked,
    note := "The spin-statistics theorem, proved in axiomatic quantum field theory (Pauli; Streater and Wightman), not in Lean." },
  { id := "M7", evidence := .checked,
    note := "Particles are quanta of one field, so they are exactly identical." },
  { id := "M8", evidence := .checked,
    note := "The CPT theorem gives every particle an antiparticle of equal mass; QED gives annihilation into light." },
  { id := "M9", evidence := .forcedFit,
    note := "Three generations are put in by hand; nothing in the theory fixes the number." },
  { id := "M10", evidence := .checked,
    note := "Lattice QCD computations show confinement; a proof in the continuum is the open Yang–Mills mass-gap problem." },
  { id := "M11", evidence := .checked,
    note := "The electron is pointlike in the theory; lattice QCD gives the proton's radius to a few per cent." },
  { id := "M12", evidence := .ruledOut,
    note := "The Standard Model's CP violation and electroweak transition give far too little matter excess; something beyond it is needed." },
  { id := "F1", evidence := .checked,
    note := "QED gives the Coulomb force and light as the same field's wave." },
  { id := "F2", evidence := .forcedFit,
    note := "Only left-handed fields feel SU(2): chosen to match Wu's experiment, not derived." },
  { id := "F3", evidence := .checked,
    note := "Asymptotic freedom is computed (Gross, Wilczek, Politzer 1973); strong binding at long range from lattice QCD." },
  { id := "F4", evidence := .checked,
    note := "Gauge fields are spin 1 by construction of a gauge theory." },
  { id := "F5", evidence := .checked,
    note := "The Higgs mechanism predicted the boson; its mass is fitted. Physlib proves facts about the Higgs potential's minimum." },
  { id := "G1", evidence := .checked,
    note := "The equivalence principle, a starting postulate of general relativity." },
  { id := "G2", evidence := .checked,
    note := "Newton's pull is general relativity's weak-field limit; G is a measured input." },
  { id := "G3", evidence := .checked, value := some 1751200,
    note := "1.7512 arcseconds at the limb." },
  { id := "G4", evidence := .checked, value := some 4298,
    note := "42.98 arcseconds a century." },
  { id := "G5", evidence := .checked,
    note := "Gravitational redshift." },
  { id := "G6", evidence := .checked,
    note := "The quadrupole formula; waves at c with two polarizations." },
  { id := "G7", evidence := .checked,
    note := "Schwarzschild and Kerr solutions; numerical-relativity templates match LIGO and Virgo signals." },
  { id := "G8", evidence := .checked,
    note := "Frame dragging (Lense–Thirring), matched by Gravity Probe B." },
  { id := "G9", evidence := .ruledOut,
    note := "With only Standard Model matter, general relativity predicts falling rotation curves; dark matter beyond the Standard Model is needed." },
  { id := "L1", evidence := .checked,
    note := "A starting postulate of relativity." },
  { id := "L2", evidence := .checked,
    note := "A starting postulate of relativity." },
  { id := "L3", evidence := .forcedFit,
    note := "Three space dimensions and one time are put in, not derived." },
  { id := "L4", evidence := .checked,
    note := "Microcausality: fields commute outside the light cone." },
  { id := "L5", evidence := .checked,
    note := "Time dilation and length contraction follow from Lorentz transformations." },
  { id := "L6", evidence := .checked,
    note := "Thomas precession follows from composing Lorentz boosts." },
  { id := "Q1", evidence := .checked,
    note := "Non-commuting operators, a starting rule of quantum mechanics." },
  { id := "Q2", evidence := .checked,
    note := "Superposition of amplitudes." },
  { id := "Q3", evidence := .checked,
    note := "The Born rule, a starting postulate." },
  { id := "Q4", evidence := .checked,
    note := "Amplitudes are complex by construction." },
  { id := "Q5", evidence := .checked,
    note := "Quantum mechanics gives Tsirelson's 2√2 and the no-signalling theorem." },
  { id := "Q6", evidence := .partly,
    note := "Collapse is a postulate; how one result comes about (the measurement problem) is open." },
  { id := "Q7", evidence := .checked,
    note := "Quantized energy and discrete bound levels (hydrogen, from QED)." },
  { id := "Q8", evidence := .checked,
    note := "QED predicts g/2 to about one part in 10¹² given α (Aoyama, Kinoshita, Nio 2019); the comparison leans on α from another measurement." },
  { id := "Q9", evidence := .checked,
    note := "Heisenberg's bound follows from the commutator." },
  { id := "T1", evidence := .partly,
    note := "The laws are time-symmetric (CPT); the arrow comes from a low-entropy start put in by hand." },
  { id := "T2", evidence := .partly,
    note := "Statistical mechanics gives it from a low-entropy start, which the theory doesn't explain." },
  { id := "T3", evidence := .checked,
    note := "Landauer's bound from statistical mechanics." },
  { id := "T4", evidence := .partly,
    note := "Quantum evolution is unitary, but Hawking evaporation in general relativity seems to lose information (the information paradox)." },
  { id := "C1", evidence := .checked,
    note := "From time symmetry (Noether); in an expanding universe a global energy isn't generally defined." },
  { id := "C2", evidence := .checked,
    note := "From space symmetry (Noether)." },
  { id := "C3", evidence := .checked,
    note := "From rotation symmetry (Noether)." },
  { id := "C4", evidence := .checked,
    note := "From the U(1) gauge symmetry." },
  { id := "K1", evidence := .checked,
    note := "Friedmann's expanding solutions; the rate is measured." },
  { id := "K2", evidence := .forcedFit,
    note := "Needs a cosmological constant chosen to match." },
  { id := "K3", evidence := .checked,
    note := "The hot Big Bang gives a blackbody afterglow; its temperature is measured." },
  { id := "K4", evidence := .checked,
    note := "Big Bang nucleosynthesis gives about 25% helium." },
  { id := "K5", evidence := .borrowed,
    note := "Needs dark matter and an early ripple spectrum (from inflation), both beyond the theory." },
  { id := "K6", evidence := .forcedFit,
    note := "Flatness is set by the starting conditions (the flatness problem); inflation, beyond the theory, would explain it." },
  { id := "N1", evidence := .forcedFit,
    note := "α is a measured input." },
  { id := "N2", evidence := .forcedFit,
    note := "The electron's mass is an input; the proton's comes from lattice QCD to about a per cent, given fitted inputs." },
  { id := "N3", evidence := .forcedFit,
    note := "Both masses are inputs." },
  { id := "N4", evidence := .forcedFit,
    note := "G and the masses are inputs; why gravity is so weak (the hierarchy problem) is unexplained." },
  { id := "N5", evidence := .forcedFit,
    note := "An input; quantum field theory's naive estimate of the vacuum's energy is off by about 10¹²⁰." }
] }

end Theories
