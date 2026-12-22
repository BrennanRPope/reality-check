import RealityCheck.Basic
import RealityCheck.Light

/-!
# Maxwell's electromagnetism (1865): a first-pass answer sheet

Maxwell's equations with the Lorentz force: classical electricity, magnetism and light. Sources: Maxwell, "A
Dynamical Theory of the Electromagnetic Field" (1865); Jackson, Classical Electrodynamics (3rd ed., 1998); the
Rayleigh–Jeans law (1900–1905) for its failure on light from hot bodies.

A first pass, written Dec 3, 2026, to show how far a past theory got under the same rule as any other
Corrections welcome.
Only a target proved in Lean counts as met. On Dec 6, 2026 the pieces below meet F1 (Coulomb's and Ampère's
forces, and light's speed derived from Faraday's and the Ampère–Maxwell equations), and, outside the sheet's own
domain, T4 (d'Alembert's step, undone by stepping back), using the shared kit RealityCheck.Light. C1 and C2 were
met with the two halves of space as the parts until the targets were tightened on Dec 6, 2026.

Domain: light and electromagnetism, the only thing Maxwell's equations claim to describe. It is a small
domain and the score page shows its size beside the score.
-/

namespace Theories

open RealityCheck RealityCheck.Constructive

/-! ## Maxwell's own pieces, on a line

Gaussian units with the unit of time chosen so that c = 1: the electric force constant ke = 1 and the magnetic one
km = 1/c² = 1, and E and B are measured alike. Field energies are given in units of 1/(4π) of the Gaussian unit, so
the energy density reads ½(E² + B²) and the momentum density E·B (c = 1); a constant factor changes no
conservation statement. The pieces use the shared kit RealityCheck.Light.

- **Forces and light (F1).** Coulomb's and Ampère's laws as Maxwell's theory gives them, and light waves as the
  plane waves that solve the source-free Faraday and Ampère–Maxwell equations; that their speed squared times km is
  ke is proved from the two equations.
- **The field's evolution (T4).** d'Alembert's solution: every field on a line is a right-moving and a left-moving
  part, each moving at c. One unit of time is a step on whole field profiles, undone by a step of −1.
- **Energy and momentum (C1, C2).** Not met: in empty space two light pulses pass through each other without
  trading energy or momentum (`Light.density_split`), and the targets ask for something to pass between two
  things. With charges and the Lorentz force it would. -/

namespace MaxwellPieces

open RealityCheck.Light

/-- c = 1. A classical theory has no quantum of action and no Boltzmann constant, so ħ and k are 0, which keeps
every goal that needs them false; no goal this sheet claims uses the year. -/
def consts : Constants fractionScalars := { c := 1, hbar := 0, kB := 0, year := 1 }

abbrev LightWave := PlaneWave (1 : Fraction) 1

/-- Only the electromagnetic pieces of the particle kit are filled: the forces and light. The theory has no
particles or quanta, so everything else is empty or false. -/
def quanta : Quanta fractionScalars where
  Amp := Fraction
  normSq := fun x => x * x
  i := 0
  State := Unit
  szero := ()
  sadd := fun _ _ => ()
  ssmul := fun _ _ => ()
  inner := fun _ _ => 0
  Obs := Empty
  Outcome := Empty
  prob := fun o => nomatch o
  after := fun o => nomatch o
  fullTurn := fun s => s
  Pair := Unit
  pzero := ()
  both := fun _ _ => ()
  swap := fun p => p
  PairObs := Empty
  expect := fun o => nomatch o
  Kind := Unit
  kindOf := fun _ => ()
  restMass := fun _ => (0 : Fraction)
  mass := fun _ => (0 : Fraction)
  charge := fun _ => (0 : Fraction)
  baryon := fun _ => 0
  spin2 := fun _ => 0
  anti := fun k => k
  photon := ()
  free := fun _ => False
  composite := fun _ => False
  colourless := fun _ => False
  quark := fun _ => False
  carrier := fun _ => False
  decays := fun _ => []
  survival := fun _ _ => (0 : Fraction)
  becomes := fun _ _ => False
  coulomb := coulomb 1
  ampere := ampere 1
  Wave := LightWave
  waveSpeed := fun w => w.s
  weakL := fun _ => (0 : Fraction)
  weakR := fun _ => (0 : Fraction)
  weakStrength := (0 : Fraction)
  strongCoupling := fun _ => (0 : Fraction)
  yukawa := fun _ => (0 : Fraction)
  hydrogenLevel := fun _ => (0 : Fraction)
  boundEnergy := fun _ => False
  SetA := Empty
  SetB := Empty
  joint := fun a => nomatch a

/-- A wave moving right: E = B = x. -/
def ramp : Fields Fraction := ⟨fun x => x, fun x => x⟩

/-- A wave moving left: E = x, B = −x. -/
def rampBack : Fields Fraction := ⟨fun x => x, fun x => -x⟩

/-- The field's evolution over one unit of time, by d'Alembert's step (T4). The coarse cell is whether the
electric field at the origin is below zero, and the start is a right-moving and a left-moving ramp, both zero
there. One step sends them to different cells, and a step of −1 undoes it. -/
def thermo : Thermo fractionScalars where
  Micro := Fields Fraction
  step := step 1 1
  micros := [ramp, rampBack]
  cell := fun F => if F.E 0 < 0 then 1 else 0
  startCell := 0
  eraseHeat := fun _ => (0 : Fraction)

def model : Model :=
  { consts := some consts, quanta := some quanta, thermo := some thermo }

/-! ### The proofs -/

/-- A light wave moves at exactly 1, the speed c. -/
theorem wave_speed (w : LightWave) : w.s = 1 := by
  have h := w.speed_sq
  have hs := w.forward
  have h2 : (w.s - 1) * (w.s + 1) = 0 := by constructive_arith
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h2 with h3 | h3 <;> constructive_arith

theorem near_self (x tol : Fraction) (h : 0 ≤ tol) : @Near fractionScalars x x tol :=
  ⟨show x - x ≤ tol by constructive_arith, show x - x ≤ tol by constructive_arith⟩

/-- F1: Coulomb's force times r² is ke·q₁q₂ and Ampère's force per length times r is 2·km·i₁i₂ at every distance;
light waves exist; and every one moves at a speed whose square times km is ke (from Faraday's and the
Ampère–Maxwell equations), which is c. -/
theorem f1 : Statement .F1 model := by
  show Goals.F1 consts quanta
  refine ⟨show (0:Fraction) < 1 by constructive_arith, 1, 1, 1, 1, 10, by constructive_arith, by constructive_arith, by constructive_arith, by constructive_arith, by constructive_arith,
    fun (q₁ q₂ r : Fraction) _ _ hr _ => ?_, fun (i₁ i₂ r : Fraction) hr _ => ?_,
    ⟨PlaneWave.ofSpeed 1 1 1 (by decide +kernel) (by decide +kernel), trivial⟩, fun (w : LightWave) => ?_⟩
  · have hr' : (1:Fraction) ≤ r := hr
    have hr0 : r ≠ 0 := fun e => absurd (e ▸ hr') (by decide)
    show Near (sc := fractionScalars) (coulomb 1 q₁ q₂ r * (r * r) : Fraction) (1 * q₁ * q₂ : Fraction)
      (3 * 1 * (q₁ * q₁ + q₂ * q₂) / fracOfInt (10^15) : Fraction)
    rw [coulomb_mul _ _ _ _ hr0]
    refine near_self _ _ ?_
    have := OrderedFieldFacts.mul_self_nonneg q₁; have := OrderedFieldFacts.mul_self_nonneg q₂
    rw [OrderedFieldFacts.div_def]
    exact OrderedFieldFacts.mul_nonneg (by constructive_arith) (by decide +kernel)
  · have hr' : (1:Fraction) ≤ r := hr
    have hr0 : r ≠ 0 := fun e => absurd (e ▸ hr') (by decide)
    exact ampere_mul 1 i₁ i₂ r hr0
  · have hs := wave_speed w
    show Near (sc := fractionScalars) (w.s * w.s * 1 : Fraction) (1 : Fraction) (1 / fracOfInt (10^4) : Fraction) ∧
      Near (sc := fractionScalars) (w.s : Fraction) (1 : Fraction) (1 / fracOfInt (10^8) : Fraction)
    rw [hs, show (1 : Fraction) * 1 * 1 = 1 by constructive_arith]
    exact ⟨near_self 1 (1 / fracOfInt (10^4)) (by decide +kernel), near_self 1 (1 / fracOfInt (10^8)) (by decide +kernel)⟩

/-- T4: a right-moving and a left-moving ramp, both zero at the origin, are sent by one unit of time to
different cells, and the step is undone by a step of −1. -/
theorem t4 : Statement .T4 model := by
  show Goals.T4 thermo
  refine ⟨by decide +kernel, ⟨1, by decide +kernel⟩, step 1 (-1), fun (F : Fields Fraction) => ⟨step_back 1 1 F, ?_⟩⟩
  show step 1 1 (step 1 (-1) F) = F
  rw [step_add, show (1 : Fraction) + -1 = 0 by constructive_arith, step_zero]

end MaxwellPieces

def maxwell : Theory := {
  name := "Maxwell's electromagnetism (1865)",
  domains := [.light],
  about := "Maxwell's equations with the Lorentz force: classical electricity, magnetism and light, without quanta. It explains the 1/r² force, light as an electromagnetic wave and the conservation of charge, and fails on the light from hot bodies. Sources: Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics; Rayleigh and Jeans on blackbody light.",
  model := MaxwellPieces.model,
  met := [⟨.F1, MaxwellPieces.f1⟩, ⟨.T4, MaxwellPieces.t4⟩],
  answers := [
  { id := "M1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M7", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M9", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M10", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M12", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M14", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F1", evidence := .proved, proofs := [``MaxwellPieces.f1, ``Light.PlaneWave.speed_sq],
    note := "In Gaussian units with c = 1 (ke = 1, km = 1/c² = 1): Coulomb's force times r² is ke·q₁q₂ and Ampère's force per length times r is 2·km·i₁i₂, exactly; light waves are the plane waves that solve Faraday's and the Ampère–Maxwell equations, and Lean derives from those two equations that their speed squared times km is ke: the wave speed is fixed by the two force constants, Maxwell's 1865 prediction, matched by Weber and Kohlrausch's ratio of the units. The force laws are written in as the theory's formulas (deriving Coulomb's law from Gauss's law needs integrals over a sphere); the wave's speed is derived, for straight profiles moving along one line.",
    origin := "Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998), appendix on units" },
  { id := "F2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F4", evidence := .notYet,
    note := "The field is a classical wave, not particles." },
  { id := "F5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G7", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G9", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G10", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G13", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G14", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "L1", evidence := .partly,
    note := "The equations give one speed for light, c; Maxwell took it to hold in an ether's frame." },
  { id := "L2", evidence := .partly,
    note := "The equations turned out to be unchanged by Lorentz boosts (Lorentz, Poincaré), but Maxwell assumed an ether." },
  { id := "L3", evidence := .forcedFit,
    note := "Three space directions and one time are assumed." },
  { id := "L4", evidence := .established,
    note := "Fields spread at c from their sources (retarded solutions). Not in Lean: the goal also asks that every slower-than-light observer agrees on what is an influence, which needs boosts. Maxwell's own change of frame was Galilean (an ether's frame); that his equations keep their form under Lorentz boosts was found by Lorentz (1904) and Einstein (1905), so meeting L4 here would mean taking special relativity's kinematics into this sheet. d'Alembert's step (kit RealityCheck.Light) already shows the field moving at exactly c.",
    origin := "Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998)" },
  { id := "L5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "L7", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q2", evidence := .partly,
    note := "Waves interfere, but a classical wave can't explain single detected particles." },
  { id := "Q3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q7", evidence := .ruledOut,
    note := "Classical fields share energy continuously, which gives infinite light from hot bodies (the ultraviolet catastrophe)." },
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
  { id := "T2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T4", evidence := .proved, proofs := [``MaxwellPieces.t4, ``Light.step_back],
    note := "The equations run the same backwards. Proved for every field on a line with no charges: by d'Alembert's solution each field is a right-moving and a left-moving part moving at c, and a step of −1 undoes a unit of time exactly. A right-moving and a left-moving ramp that start alike at the origin end in different cells after a unit of time, and running back brings them together again.",
    origin := "Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998)" },
  { id := "T5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "C1", evidence := .established,
    note := "Poynting's theorem, with the Lorentz force: energy passes between the field and charges, and the total stays (radiation pressure, a charge speeding up in a field). Not in Lean here: this sheet has light in empty space only, and two light pulses pass through each other without trading energy, so nothing passes between two things. Until Dec 6, 2026 this was met with the two halves of space as the parts; the target was tightened so the parts must be things.",
    origin := "Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998)" },
  { id := "C2", evidence := .established,
    note := "The field carries momentum, and with the Lorentz force it passes to charges and back (radiation pressure). Not in Lean here, for the same reason as C1: in empty space two light pulses don't trade momentum.",
    origin := "Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998)" },
  { id := "C3", evidence := .established,
    note := "The field carries angular momentum; the total is conserved (Poynting 1909; Beth's 1936 plate turned by circularly polarized light). Not in Lean: the sheet's waves live on one line and have no sideways extent, so they carry no angular momentum, and circular polarization needs sines and cosines the rationals lack.",
    origin := "Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998)" },
  { id := "C4", evidence := .established,
    note := "Charge conservation follows from the equations: the divergence of the Ampère–Maxwell equation, with Gauss's law, gives the continuity equation. Not in Lean: proving it needs derivatives of fields in three directions, which core Lean lacks, and the goal is about particle kinds and their decays, with a charged kind that never decays (the electron); Maxwell's theory has a charge density, no list of kinds, and says nothing about the electron's stability.",
    origin := "Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998)" },
  { id := "K1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K3", evidence := .ruledOut,
    note := "The afterglow itself is outside the theory, but the blackbody curve the target asks for is not: classical fields share heat equally among their modes, which gives the Rayleigh–Jeans curve and endless light at high frequency, not the measured curve." },
  { id := "K4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K7", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N1", evidence := .forcedFit,
    note := "The charge is a measured input." },
  { id := "N2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N6", evidence := .notYet,
    note := "Says nothing about this." }
] }

end Theories
