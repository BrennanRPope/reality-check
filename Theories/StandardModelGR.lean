import RealityCheck.Basic
import RealityCheck.Derive
import Theories.StandardModel
import Theories.GeneralRelativity
import Theories.LambdaCDM

/-!
# Standard Model + general relativity: a first-pass answer sheet

The Standard Model of particle physics with general relativity for gravity, and Friedmann's cosmology with a
cosmological constant for the universe as a whole. Sources: the Particle Data Group's Review of Particle
Physics; Weinberg, The Quantum Theory of Fields; Will, "The Confrontation between General Relativity and
Experiment", Living Reviews in Relativity (2014); Planck 2018 cosmological parameters.

What the three sheets prove is met here (below). The rest is derived and computed in the literature, often to
many digits, but not proved in Lean, so it is marked "not yet in Lean". Postulates the theory starts from (relativity, the equivalence principle, the rules of
quantum mechanics) are marked checked with a note, since a theory's own starting points count. Measured inputs
the theory doesn't explain (19 Standard Model parameters, Newton's G, the cosmological constant, three
generations, which fields feel the weak force) are forced fits. Published Lean: Physlib (formerly HepLean,
github.com/leanprover-community/Physlib, built on Mathlib) formalizes the CKM matrix, the Standard Model's
anomaly cancellation conditions and the Higgs potential's minimum, which touch M4 and F5 but prove no target
here, and this sheet imports nothing beyond Reality Check and the three sheets it puts together.

A first pass, written Dec 3, 2026, to show how a mainstream theory fares under the same rule as any other.
Corrections welcome.

Filled Dec 7, 2026 (the owner: "Go on"): the sheet now hands over the pieces of the Standard Model, general
relativity and ΛCDM sheets side by side, and meets what each of them meets, with the same proofs: the particle,
quantum, light and motion targets through the Standard Model's model, the gravity targets through general
relativity's, and the matter-era ripples through ΛCDM's. Its derived numbers are theirs, carried over to the
longer list of inputs by `Derived.widen`, which checks that every input means the same there.

Where the two halves don't fit, the sheet says so rather than hiding it. A model holds one set of constants and one
spacetime: the constants are the Standard Model's (c = ħ = k = 1), and general relativity's gravity targets use
only c, which the two agree on; the spacetime handed over for light and motion is special relativity's flat one,
so the motion targets are met as the Standard Model meets them, and general relativity's curved spacetime enters
only through its gravity pieces. Nothing couples the two: no target where quanta and gravity meet (G13, G14) is
met, and the sheet does not claim to unify them.

Domains: all seven, because this sheet is the two leading theories put side by side and between them they
speak to every domain. It does **not** claim to unify: the two halves are separate theories that are known not
to fit together where gravity and quanta meet, and nobody presents the pair as one theory. So it is graded on
every experimental target and is not asked for the overlap tier.
-/

namespace Theories

open RealityCheck

namespace SMGR

/-- The pieces side by side: the Standard Model's constants, particles, flat spacetime, emission, collision and
echo; general relativity's gravity; ΛCDM's matter era. Each number is predicted by the sheet that derives it. -/
def predict (k : String) : Option Int :=
  match SM.predictSM k with
  | some x => some x
  | none => match GR.model.predict k with
    | some x => some x
    | none => LCDM.predictLCDM k

def model : Model :=
  { consts := some SM.consts, kin := some SR.kin, emission := some SR.emission, quanta := some SM.quanta,
    conserved := some SR.conserved, thermo := some SR.thermo, grav := some GR.grav,
    cosmos := some LCDM.matterEra, predict := predict }

/-- Both halves' measured inputs, and ΛCDM's. -/
def inputs : List Input := SM.inputs ++ GR.inputs ++ LCDM.inputs

/-- Every input of each half means the same in the longer list. -/
theorem sm_agrees : Agrees SM.inputs inputs = true := by decide +kernel
theorem gr_agrees : Agrees GR.inputs inputs = true := by decide +kernel
theorem lcdm_agrees : Agrees LCDM.inputs inputs = true := by decide +kernel

/-! The targets met: each is the proof on the sheet it comes from, about the same pieces. -/

theorem m1 : Statement .M1 model := SM.m1
theorem m5 : Statement .M5 model := SM.m5
theorem m6 : Statement .M6 model := SM.m6
theorem m7 : Statement .M7 model := SM.m7
theorem m8 : Statement .M8 model := SM.m8
theorem f1 : Statement .F1 model := SM.f1
theorem f4 : Statement .F4 model := SM.f4
theorem f5 : Statement .F5 model := SM.f5
theorem l1 : Statement .L1 model := SM.l1
theorem l2 : Statement .L2 model := SM.l2
theorem l4 : Statement .L4 model := SM.l4
theorem l5 : Statement .L5 model := SM.l5
theorem l7 : Statement .L7 model := SM.l7
theorem q1 : Statement .Q1 model := SM.q1
theorem q2 : Statement .Q2 model := SM.q2
theorem q3 : Statement .Q3 model := SM.q3
theorem q5 : Statement .Q5 model := SM.q5
theorem q7 : Statement .Q7 model := SM.q7
theorem q10 : Statement .Q10 model := SM.q10
theorem t4 : Statement .T4 model := SM.t4
theorem c1 : Statement .C1 model := SM.c1
theorem c2 : Statement .C2 model := SM.c2
theorem c3 : Statement .C3 model := SM.c3
theorem c4 : Statement .C4 model := SM.c4
theorem g1 : Statement .G1 model := GR.g1
theorem g2 : Statement .G2 model := GR.g2
theorem g5 : Statement .G5 model := GR.g5
theorem g6 : Statement .G6 model := GR.g6
theorem k5 : Statement .K5 model := LCDM.k5_matter

theorem q12 : Statement .Q12 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model, predict, SM.predictSM]
theorem g3 : Statement .G3 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model, predict, SM.predictSM, GR.model]
theorem g4 : Statement .G4 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model, predict, SM.predictSM, GR.model]
theorem g8 : Statement .G8 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model, predict, SM.predictSM, GR.model]
theorem g10 : Statement .G10 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model, predict, SM.predictSM, GR.model]
theorem g11 : Statement .G11 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model, predict, SM.predictSM, GR.model]
theorem k7 : Statement .K7 model := by
  simp [Statement, NumGoal, Predicts, TId.name, range, model, predict, SM.predictSM, GR.model, LCDM.predictLCDM]

/-- Which sheet each met target's answer comes from. The light and motion targets come from the Standard Model
sheet, because its flat spacetime is the one handed over. -/
def smIds : List String :=
  ["M1", "M5", "M6", "M7", "M8", "F1", "F4", "F5", "L1", "L2", "L4", "L5", "L7", "Q1", "Q2", "Q3", "Q5", "Q7",
    "Q10", "Q12", "T4", "C1", "C2", "C3", "C4"]
def grIds : List String := ["G1", "G2", "G3", "G4", "G5", "G6", "G8", "G10", "G11"]
def lcdmIds : List String := ["K7"]

/-- A met target's answer is its source sheet's, with a line saying so; every other answer is this sheet's own. -/
def borrow (own : List Answer) : List Answer :=
  own.map fun a =>
    let from_ (th : Theory) (label : String) : Answer :=
      match th.answers.find? (fun b => b.id == a.id) with
      | some b => { b with note := b.note ++ " Met here through the " ++ label ++ " sheet's pieces and proof, handed over unchanged." }
      | none => a
    if smIds.contains a.id then from_ standardModel "Standard Model"
    else if grIds.contains a.id then from_ generalRelativity "general relativity"
    else if lcdmIds.contains a.id then from_ lambdaCDM "ΛCDM"
    else a

end SMGR

def standardModelGR : Theory := {
  name := "Standard Model + general relativity",
  domains := [.gravity, .light, .quantum, .particles, .thermal, .cosmology, .motion],
  model := SMGR.model, inputs := SMGR.inputs,
  met := [⟨.M1, SMGR.m1⟩, ⟨.M5, SMGR.m5⟩, ⟨.M6, SMGR.m6⟩, ⟨.M7, SMGR.m7⟩, ⟨.M8, SMGR.m8⟩, ⟨.F1, SMGR.f1⟩,
    ⟨.F4, SMGR.f4⟩, ⟨.F5, SMGR.f5⟩, ⟨.L1, SMGR.l1⟩, ⟨.L2, SMGR.l2⟩, ⟨.L4, SMGR.l4⟩, ⟨.L5, SMGR.l5⟩, ⟨.L7, SMGR.l7⟩,
    ⟨.Q1, SMGR.q1⟩, ⟨.Q2, SMGR.q2⟩, ⟨.Q3, SMGR.q3⟩, ⟨.Q5, SMGR.q5⟩, ⟨.Q7, SMGR.q7⟩, ⟨.Q10, SMGR.q10⟩,
    ⟨.Q12, SMGR.q12⟩, ⟨.T4, SMGR.t4⟩, ⟨.C1, SMGR.c1⟩, ⟨.C2, SMGR.c2⟩, ⟨.C3, SMGR.c3⟩, ⟨.C4, SMGR.c4⟩,
    ⟨.G1, SMGR.g1⟩, ⟨.G2, SMGR.g2⟩, ⟨.G3, SMGR.g3⟩, ⟨.G4, SMGR.g4⟩, ⟨.G5, SMGR.g5⟩, ⟨.G6, SMGR.g6⟩,
    ⟨.G8, SMGR.g8⟩, ⟨.G10, SMGR.g10⟩, ⟨.G11, SMGR.g11⟩, ⟨.K5, SMGR.k5⟩, ⟨.K7, SMGR.k7⟩],
  derived := [
    { key := "Q12", formula := SM.fluxFormula, note := "h/2e, in units of 10⁻¹⁸ Wb (the Standard Model sheet's)",
      proof := Derived.widen SMGR.sm_agrees (Derived.atDeclared SM.q12_value) },
    { key := "G3", formula := GR.bending, note := "4GM/(c²R), in microarcseconds (general relativity's)",
      proof := Derived.widen SMGR.gr_agrees (Derived.atDeclared GR.g3_value) },
    { key := "G11", formula := GR.delay, note := "2GM/c³, in picoseconds (general relativity's)",
      proof := Derived.widen SMGR.gr_agrees (Derived.atDeclared GR.g11_value) },
    { key := "G4", formula := GR.perihelion, note := "6πGM/(c²a(1 − e²)) an orbit, in 0.01″ per century (general relativity's)",
      proof := Derived.widen SMGR.gr_agrees (Derived.atDeclared GR.g4_value) },
    { key := "G8", formula := GR.frameDragging, note := "GJ/(2c²a³) for a polar orbit, in 0.1 mas/yr (general relativity's)",
      proof := Derived.widen SMGR.gr_agrees (Derived.atDeclared GR.g8_value) },
    { key := "G10", formula := GR.pulsarPdot,
      note := "quadrupole formula with the masses from ω̇ and γ, in 10⁻¹⁵ s/s (general relativity's); inputs within 2σ where the roots are rational",
      proof := Derived.widen SMGR.gr_agrees ⟨GR.pulsarEnv, GR.pulsarEnv_within, GR.g10_value⟩ },
    { key := "K7", formula := LCDM.earlierTemp, note := "T₀·(1 + z), in millikelvin (ΛCDM's)",
      proof := Derived.widen SMGR.lcdm_agrees (Derived.atDeclared LCDM.k7_value) } ],
  about := "The Standard Model of particle physics with general relativity and Friedmann cosmology with a cosmological constant: today's mainstream physics, as two theories side by side. It hands over the Standard Model sheet's pieces, general relativity's gravity and ΛCDM's matter era, and meets what each of those sheets meets, with their proofs; nothing in it couples quanta to gravity, so no target where they meet is met. Inputs it does not explain (masses, α, three generations, the cosmological constant) are forced fits. Sources: the Particle Data Group's Review of Particle Physics; Weinberg, The Quantum Theory of Fields; Will, Living Reviews in Relativity (2014); Planck 2018.",
  answers := SMGR.borrow [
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
  { id := "M14", evidence := .input,
    note := "With neutrino masses and mixing added to the Standard Model, the mixing angles and mass gaps are measured inputs; the theory does not predict them.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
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
  { id := "F6", evidence := .input,
    note := "One complex phase in the quark mixing matrix breaks the symmetry; its size is a measured input.",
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
    note := "Schwarzschild and Kerr solutions; numerical-relativity templates match LIGO and Virgo signals. The shadow's size is general relativity's, not yet worked out in Lean from declared inputs." },
  { id := "G8", evidence := .established,
    note := "Frame dragging (Lense–Thirring), matched by Gravity Probe B.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "G9", evidence := .ruledOut,
    note := "With only Standard Model matter, general relativity predicts falling rotation curves; dark matter beyond the Standard Model is needed." },
  { id := "G10", evidence := .established, value := some (-2403),
    note := "The quadrupole formula gives −2.40263 × 10⁻¹² from the pulsar's timing.",
    origin := "Peters and Mathews (1963); Weisberg and Huang (2016)" },
  { id := "G11", evidence := .established, value := some 9850982,
    note := "The delay coefficient is 2GM/c³, 9.851 microseconds for the Sun; worked out in Lean on the general relativity sheet.",
    origin := "Shapiro (1964); Bertotti, Iess and Tortora (2003)" },
  { id := "G13", evidence := .established, value := some 22380,
    note := "Quantum mechanics in Newton's potential, the weak-field limit of general relativity: 2π·λ·m²·g·A/h², 223.80 rad here. The two theories are used side by side at this level without trouble. Not in Lean, and the best runs sit up to 1% below the formula.",
    origin := "Colella, Overhauser and Werner (1975); Littrell, Allman and Werner (1997)" },
  { id := "G14", evidence := .established, value := some 137,
    note := "Schrödinger's equation in the weak-field potential m·g·h: Airy-function states, the lowest reaching 13.7 µm. Not in Lean.",
    origin := "Nesvizhevsky et al. (2002, 2005)" },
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
  { id := "L7", evidence := .established,
    note := "A bound system's mass is its total energy over c².",
    origin := "Einstein (1905)" },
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
  { id := "Q10", evidence := .established,
    note := "Quantum theory gives 6 for any state of two two-level systems.",
    origin := "Kochen and Specker (1967); Cabello (2008)" },
  { id := "Q11", evidence := .established,
    note := "True given inputs: the strong force's part depends on which hadronic input is used. With lattice QCD the total agrees with the measurement; with the older cross-section data it sat lower.",
    origin := "Aoyama et al., Physics Reports 887 (2020); Aliberti et al., the 2025 White Paper update" },
  { id := "Q12", evidence := .established, value := some 2068,
    note := "Through quantum mechanics with paired electrons: steps of h/2e = 2067.83 × 10⁻¹⁸ Wb. Not in Lean.",
    origin := "Bardeen, Cooper and Schrieffer (1957)" },
  { id := "T2", evidence := .partly,
    note := "Statistical mechanics gives it from a low-entropy start, which the theory doesn't explain." },
  { id := "T3", evidence := .established,
    note := "Landauer's bound from statistical mechanics.",
    origin := "Weinberg, The Quantum Theory of Fields (1995); Misner, Thorne and Wheeler, Gravitation (1973); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "T4", evidence := .partly,
    note := "Quantum evolution is unitary, but Hawking evaporation in general relativity seems to lose information (the information paradox)." },
  { id := "T5", evidence := .established,
    note := "Through quantum mechanics: lattice vibrations come in quanta (Einstein, Debye). Not in Lean.",
    origin := "Einstein (1907); Debye (1912)" },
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
  { id := "K5", evidence := .proved, proofs := [``LCDM.k5_matter, ``LCDM.contrast_from_growth, ``LCDM.scale_from_friedmann, ``RealityCheck.Ripples.growing_mode, ``RealityCheck.Ripples.friedmann],
    built := "a = η² is checked with Mathlib's derivatives to solve Friedmann's equation for matter alone, and δ ∝ a to solve the linear growth equation; the sheet proves its rational pieces are those (LCDM.scale_from_friedmann, LCDM.contrast_from_growth). Friedmann's equation and the growth equation are taken as given",
    note := "In the matter era a ripple grows in step with the scale factor: proved in Lean for redshift 99 to 3, in conformal time, with a = η² and δ = 10⁻⁵·a. The calculus layer checks with Mathlib's derivatives that a = η² solves Friedmann's equation for matter alone and that δ ∝ a solves the linear growth equation; the sheet proves its rational pieces are those, then the goal. Taken as given: Friedmann's equation and the growth equation (general relativity's results), and leaving out radiation and the cosmological constant inside the era (each about 3% at its ends). The matter in it is mostly dark matter, which this theory lacks, and the starting ripples' size is fitted. Met here through the ΛCDM sheet's matter-era pieces on the rationals (ΛCDM's own sheet is now on the reals), handed over unchanged.",
    origin := "Peebles (1980); Dodelson, Modern Cosmology (2003)" },
  { id := "K6", evidence := .forcedFit,
    note := "Flatness is set by the starting conditions (the flatness problem); inflation, beyond the theory, would explain it." },
  { id := "K7", evidence := .established, value := some 5151,
    note := "Radiation in an expanding universe cools as 1 + z: 2.72548 K × 1.89 = 5.151 K. Worked out in Lean on the ΛCDM sheet.",
    origin := "Tolman (1934)" },
  { id := "N1", evidence := .input,
    note := "α is a measured input." },
  { id := "N2", evidence := .input,
    note := "The electron's mass is an input; the proton's comes from lattice QCD to about a per cent, given fitted inputs." },
  { id := "N3", evidence := .input,
    note := "Both masses are inputs." },
  { id := "N4", evidence := .input,
    note := "G and the masses are inputs; why gravity is so weak (the hierarchy problem) is unexplained." },
  { id := "N5", evidence := .forcedFit,
    note := "An input; quantum field theory's naive estimate of the vacuum's energy is off by about 10¹²⁰." },
  { id := "N6", evidence := .input,
    note := "The Higgs mass is a free parameter, fixed by measurement." }
] }

end Theories
