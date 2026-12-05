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
Corrections welcome.
Only a target proved in Lean counts as met, so this sheet meets none.

Domains: all seven, because this sheet is the two leading theories put side by side and between them they
speak to every domain. It does **not** claim to unify: the two halves are separate theories that are known not
to fit together where gravity and quanta meet, and nobody presents the pair as one theory. So it is graded on
every experimental target and is not asked for the overlap tier.
-/

namespace Theories

open RealityCheck

def standardModelGR : Theory := {
  name := "Standard Model + general relativity",
  domains := [.gravity, .light, .quantum, .particles, .thermal, .cosmology, .motion],
  about := "The Standard Model of particle physics with general relativity and Friedmann cosmology with a cosmological constant: today's mainstream physics. Derived and computed, often to many digits, on most targets, but nothing is proved in Lean. Inputs it does not explain (masses, α, three generations, the cosmological constant) are forced fits. Sources: the Particle Data Group's Review of Particle Physics; Weinberg, The Quantum Theory of Fields; Will, Living Reviews in Relativity (2014); Planck 2018.",
  answers := [
  { id := "M1", evidence := .established,
    note := "The electron is the lightest charged particle, so charge conservation keeps it; the proton is kept by baryon number, an accidental symmetry.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "M2", evidence := .established,
    note := "Decay rates are computed (the muon's from the Fermi constant, a fitted input); exponential decay is quantum mechanics' standard approximation.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "M4", evidence := .forcedFit,
    note := "Hypercharges are chosen to match; anomaly cancellation ties them together (formalized in Physlib). Quarks never alone: see M10." },
  { id := "M5", evidence := .established,
    note := "Spin ½ comes from the Lorentz group's spinor representation (Dirac).",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "M6", evidence := .established,
    note := "The spin-statistics theorem, proved in axiomatic quantum field theory (Pauli; Streater and Wightman), not in Lean.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "M7", evidence := .established,
    note := "Particles are quanta of one field, so they are exactly identical.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "M8", evidence := .established,
    note := "The CPT theorem gives every particle an antiparticle of equal mass; QED gives annihilation into light.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "M9", evidence := .forcedFit,
    note := "Three generations are put in by hand; nothing in the theory fixes the number." },
  { id := "M10", evidence := .established,
    note := "Lattice QCD computations show confinement; a proof in the continuum is the open Yang–Mills mass-gap problem.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "M11", evidence := .partly,
    note := "The electron is pointlike in the theory; lattice QCD gives the proton's radius to a few per cent." },
  { id := "M12", evidence := .ruledOut,
    note := "The Standard Model's CP violation and electroweak transition give far too little matter excess; something beyond it is needed." },
  { id := "F1", evidence := .established,
    note := "QED gives the Coulomb force and light as the same field's wave.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "F2", evidence := .forcedFit,
    note := "Only left-handed fields feel SU(2): chosen to match Wu's experiment, not derived." },
  { id := "F3", evidence := .established,
    note := "Asymptotic freedom is computed (Gross, Wilczek, Politzer 1973); strong binding at long range from lattice QCD.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "F4", evidence := .established,
    note := "Gauge fields are spin 1 by construction of a gauge theory.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "F5", evidence := .established,
    note := "The Higgs mechanism predicted the boson; its mass is fitted. Physlib proves facts about the Higgs potential's minimum.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "G1", evidence := .established,
    note := "The equivalence principle, a starting postulate of general relativity.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "G2", evidence := .established,
    note := "Newton's pull is general relativity's weak-field limit; G is a measured input.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "G3", evidence := .established, value := some 1751200,
    note := "1.7512 arcseconds at the limb.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "G4", evidence := .established, value := some 4298,
    note := "42.98 arcseconds a century.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "G5", evidence := .established,
    note := "Gravitational redshift.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "G6", evidence := .established,
    note := "The quadrupole formula; waves at c with two polarizations.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "G7", evidence := .partly,
    note := "Schwarzschild and Kerr solutions; numerical-relativity templates match LIGO and Virgo signals. The target can't be met yet: no window is set until the mass and distance of the black hole at our galaxy's centre are confirmed." },
  { id := "G8", evidence := .established,
    note := "Frame dragging (Lense–Thirring), matched by Gravity Probe B.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "G9", evidence := .ruledOut,
    note := "With only Standard Model matter, general relativity predicts falling rotation curves; dark matter beyond the Standard Model is needed." },
  { id := "L1", evidence := .established,
    note := "A starting postulate of relativity.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "L2", evidence := .established,
    note := "A starting postulate of relativity.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "L3", evidence := .forcedFit,
    note := "Three space dimensions and one time are put in, not derived." },
  { id := "L4", evidence := .established,
    note := "Microcausality: fields commute outside the light cone.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "L5", evidence := .established,
    note := "Time dilation and length contraction follow from Lorentz transformations.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "Q1", evidence := .established,
    note := "Non-commuting operators, a starting rule of quantum mechanics.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "Q2", evidence := .established,
    note := "Superposition of amplitudes.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "Q3", evidence := .established,
    note := "The Born rule, a starting postulate.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "Q5", evidence := .established,
    note := "Quantum mechanics gives Tsirelson's 2√2 and the no-signalling theorem.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "Q6", evidence := .partly,
    note := "Collapse is a postulate; how one result comes about (the measurement problem) is open." },
  { id := "Q7", evidence := .established,
    note := "Quantized energy and discrete bound levels (hydrogen, from QED).",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "Q8", evidence := .established,
    note := "QED predicts g/2 to about one part in 10¹² given α (Aoyama, Kinoshita, Nio 2019); the comparison leans on α from another measurement.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "Q9", evidence := .established,
    note := "Heisenberg's bound follows from the commutator.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "T2", evidence := .partly,
    note := "Statistical mechanics gives it from a low-entropy start, which the theory doesn't explain." },
  { id := "T3", evidence := .established,
    note := "Landauer's bound from statistical mechanics.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "T4", evidence := .partly,
    note := "Quantum evolution is unitary, but Hawking evaporation in general relativity seems to lose information (the information paradox)." },
  { id := "C1", evidence := .established,
    note := "From time symmetry (Noether); in an expanding universe a global energy isn't generally defined.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "C2", evidence := .established,
    note := "From space symmetry (Noether).",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "C3", evidence := .established,
    note := "From rotation symmetry (Noether).",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "C4", evidence := .established,
    note := "From the U(1) gauge symmetry.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "K1", evidence := .established,
    note := "Friedmann's expanding solutions; the rate is measured.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "K2", evidence := .forcedFit,
    note := "Needs a cosmological constant chosen to match." },
  { id := "K3", evidence := .established,
    note := "The hot Big Bang gives a blackbody afterglow; its temperature is measured.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "K4", evidence := .established,
    note := "Big Bang nucleosynthesis gives about 25% helium.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "K5", evidence := .unproven,
    note := "Needs dark matter and an early ripple spectrum (from inflation), both beyond the theory." },
  { id := "K6", evidence := .forcedFit,
    note := "Flatness is set by the starting conditions (the flatness problem); inflation, beyond the theory, would explain it." },
  { id := "N1", evidence := .input,
    note := "α is a measured input." },
  { id := "N2", evidence := .input,
    note := "The electron's mass is an input; the proton's comes from lattice QCD to about a per cent, given fitted inputs." },
  { id := "N3", evidence := .input,
    note := "Both masses are inputs." },
  { id := "N4", evidence := .input,
    note := "G and the masses are inputs; why gravity is so weak (the hierarchy problem) is unexplained." },
  { id := "N5", evidence := .forcedFit,
    note := "An input; quantum field theory's naive estimate of the vacuum's energy is off by about 10¹²⁰." }
] }

end Theories
