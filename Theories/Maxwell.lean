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
domain, T4 (d'Alembert's step, undone by stepping back) and C1 and C2 (light pulses carrying field energy and
momentum from one half of space to the other), using the shared kit RealityCheck.Light.

Domain: light and electromagnetism, the only thing Maxwell's equations claim to describe. It is a small
domain and the score page shows its size beside the score.
-/

namespace Theories

open RealityCheck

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
- **Energy and momentum on the move (C1, C2).** A light pulse moving right and one moving left, each of some height
  on an interval. The two parts of the system are the two halves of space, x < 0 and x ≥ 0: field energy and
  momentum flow from one half into the other as a pulse crosses (Poynting's theorem, in one dimension), and the
  totals stay. Where the pulses overlap they don't trade energy (`Light.density_split`). -/

namespace MaxwellPieces

open RealityCheck.Light

/-- c = 1. A classical theory has no quantum of action and no Boltzmann constant, so ħ and k are 0, which keeps
every goal that needs them false; no goal this sheet claims uses the year. -/
def consts : Constants ratScalars := { c := 1, hbar := 0, kB := 0, year := 1 }

abbrev LightWave := PlaneWave 1 1

/-- Only the electromagnetic pieces of the particle kit are filled: the forces and light. The theory has no
particles or quanta, so everything else is empty or false. -/
def quanta : Quanta ratScalars where
  Amp := Rat
  real := fun x => x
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
  spreadX := fun _ => (0 : Rat)
  spreadP := fun _ => (0 : Rat)
  fullTurn := fun s => s
  Pair := Unit
  pzero := ()
  both := fun _ _ => ()
  swap := fun p => p
  PairObs := Empty
  expect := fun o => nomatch o
  Kind := Unit
  kindOf := fun _ => ()
  restMass := fun _ => (0 : Rat)
  mass := fun _ => (0 : Rat)
  charge := fun _ => (0 : Rat)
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
  survival := fun _ _ => (0 : Rat)
  becomes := fun _ _ => False
  coulomb := coulomb 1
  ampere := ampere 1
  Wave := LightWave
  waveSpeed := fun w => w.s
  weakL := fun _ => (0 : Rat)
  weakR := fun _ => (0 : Rat)
  weakStrength := (0 : Rat)
  strongCoupling := fun _ => (0 : Rat)
  yukawa := fun _ => (0 : Rat)
  hydrogenLevel := fun _ => (0 : Rat)
  boundEnergy := fun _ => False
  SetA := Empty
  SetB := Empty
  joint := fun a => nomatch a

/-- The field's evolution over one unit of time, by d'Alembert's step. -/
def thermo : Thermo ratScalars where
  Micro := Fields
  step := step 1 1
  micros := []
  cell := fun _ => 0
  startCell := 0
  eraseHeat := fun _ => (0 : Rat)

/-- Two light pulses, one moving right and one moving left. -/
structure Sys where
  right : Pulse
  left : Pulse

/-- After a time t each has moved c·t = t its own way. -/
def evolve (t : Rat) (s : Sys) : Sys := ⟨s.right.move t, s.left.move (-t)⟩

/-- Field energy left of 0 (part 0) and right of it (part 1): each pulse's A²·ℓ, shared by where it lies. -/
def energyOf (i : Fin 2) (s : Sys) : Rat :=
  if i = 0 then s.right.left + s.left.left else s.right.right + s.left.right

/-- Field momentum along x in each half: the right-moving pulse's counts forward, the left-moving one's back. -/
def momentumOf (i : Fin 2) (s : Sys) (j : Fin 3) : Rat :=
  if j = 0 then (if i = 0 then s.right.left - s.left.left else s.right.right - s.left.right) else 0

def conserved : Conserved ratScalars where
  Sys := Sys
  evolve := evolve
  energyOf := energyOf
  momentumOf := momentumOf
  angMomOf := fun _ _ _ => (0 : Rat)

def model : Model :=
  { consts := some consts, quanta := some quanta, thermo := some thermo, conserved := some conserved }

/-! ### The proofs -/

/-- A light wave moves at exactly 1, the speed c. -/
theorem wave_speed (w : LightWave) : w.s = 1 := by
  have h := w.speed_sq
  have hs := w.forward
  have h2 : (w.s - 1) * (w.s + 1) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h2 with h3 | h3 <;> grind

theorem near_self (x tol : Rat) (h : 0 ≤ tol) : @Near ratScalars x x tol :=
  ⟨show x - x ≤ tol by grind, show x - x ≤ tol by grind⟩

/-- F1: Coulomb's force times r² is ke·q₁q₂ and Ampère's force per length times r is 2·km·i₁i₂ at every distance;
light waves exist; and every one moves at a speed whose square times km is ke (from Faraday's and the
Ampère–Maxwell equations), which is c. -/
theorem f1 : Statement .F1 model := by
  show Goals.F1 consts quanta
  refine ⟨show (0:Rat) < 1 by grind, 1, 1, 1, 1, 10, by grind, by grind, by grind, by grind, by grind,
    fun (q₁ q₂ r : Rat) _ _ hr _ => ?_, fun (i₁ i₂ r : Rat) hr _ => ?_,
    ⟨PlaneWave.ofSpeed 1 1 1 (by decide +kernel) (by decide +kernel), trivial⟩, fun (w : LightWave) => ?_⟩
  · have hr' : (1:Rat) ≤ r := hr
    have hr0 : r ≠ 0 := fun e => absurd (e ▸ hr') (by decide)
    show Near (sc := ratScalars) (coulomb 1 q₁ q₂ r * (r * r) : Rat) (1 * q₁ * q₂ : Rat)
      (3 * 1 * (q₁ * q₁ + q₂ * q₂) / ratOfInt (10^15) : Rat)
    rw [coulomb_mul _ _ _ _ hr0]
    refine near_self _ _ ?_
    have := sq_nn q₁; have := sq_nn q₂
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (by decide +kernel)
  · have hr' : (1:Rat) ≤ r := hr
    have hr0 : r ≠ 0 := fun e => absurd (e ▸ hr') (by decide)
    exact ampere_mul 1 i₁ i₂ r hr0
  · have hs := wave_speed w
    show Near (sc := ratScalars) (w.s * w.s * 1 : Rat) (1 : Rat) (1 / ratOfInt (10^4) : Rat) ∧
      Near (sc := ratScalars) (w.s : Rat) (1 : Rat) (1 / ratOfInt (10^8) : Rat)
    rw [hs, show (1 : Rat) * 1 * 1 = 1 by grind]
    exact ⟨near_self 1 (1 / ratOfInt (10^4)) (by decide +kernel), near_self 1 (1 / ratOfInt (10^8)) (by decide +kernel)⟩

/-- A wave moving right: E = B = x. -/
def ramp : Fields := ⟨fun x => x, fun x => x⟩

/-- T4: a unit of time of the field's evolution is undone by a step of −1, and the right-moving ramp moves. -/
theorem t4 : Statement .T4 model := by
  show Goals.T4 thermo
  refine ⟨⟨ramp, ?_⟩, step 1 (-1), fun (F : Fields) => ⟨step_back 1 1 F, ?_⟩⟩
  · intro e
    have := congrFun (congrArg Fields.E e) 0
    revert this; decide +kernel
  · show step 1 1 (step 1 (-1) F) = F
    rw [step_add, show (1 : Rat) + -1 = 0 by grind, step_zero]

theorem evolve_zero (s : Sys) : evolve 0 s = s := by
  cases s; simp only [evolve, show -(0:Rat) = 0 by grind, Pulse.move_zero]

theorem evolve_add (a b : Rat) (s : Sys) : evolve (a + b) s = evolve a (evolve b s) := by
  cases s; simp only [evolve, Pulse.move_add, show -(a + b) = -a + -b by grind]

theorem flow : conserved.flow := ⟨evolve_zero, fun a b s _ _ => evolve_add a b s⟩

theorem energy_eq (s : Sys) : conserved.energy s =
    (s.right.amp * s.right.amp * s.right.len + s.left.amp * s.left.amp * s.left.len : Rat) := by
  show (s.right.left + s.left.left) + (s.right.right + s.left.right) = _
  have := s.right.split; have := s.left.split; grind

theorem momentum_eq (s : Sys) : conserved.momentum s 0 =
    (s.right.amp * s.right.amp * s.right.len - s.left.amp * s.left.amp * s.left.len : Rat) := by
  show (s.right.left - s.left.left) + (s.right.right - s.left.right) = _
  have := s.right.split; have := s.left.split; grind

theorem momentum_side (s : Sys) (j : Fin 3) (hj : j ≠ 0) : conserved.momentum s j = (0 : Rat) := by
  show momentumOf 0 s j + momentumOf 1 s j = (0 : Rat)
  simp only [momentumOf, hj, ite_false]; grind

/-- A pulse of height 1 on [−1, 0] moving right, and an empty one moving left. -/
def flash : Sys := ⟨⟨-1, 1, 1, by decide⟩, ⟨0, 0, 0, by decide⟩⟩
def dark : Sys := ⟨⟨0, 0, 0, by decide⟩, ⟨0, 0, 0, by decide⟩⟩

theorem flash_left_before : energyOf 0 flash = 1 := by decide +kernel
theorem flash_left_after : energyOf 0 (evolve 1 flash) = 0 := by decide +kernel
theorem flash_mom_before : momentumOf 0 flash 0 = 1 := by decide +kernel
theorem flash_mom_after : momentumOf 0 (evolve 1 flash) 0 = 0 := by decide +kernel

/-- C1: the field's evolution is a flow, the total field energy stays (each pulse keeps its A²·ℓ), it differs
between states, and as the pulse crosses x = 0 its energy passes from the left half to the right. -/
theorem c1 : Statement .C1 model := by
  show Goals.C1 conserved
  refine ⟨flow, fun (t : Rat) (s : Sys) => ?_, ⟨flash, dark, ?_⟩, ⟨1, flash, ?_⟩⟩
  · exact (energy_eq (evolve t s)).trans (energy_eq s).symm
  · have hf : conserved.energy flash = (1 : Rat) := by
      rw [energy_eq]; exact (by decide +kernel : (flash.right.amp * flash.right.amp * flash.right.len + flash.left.amp * flash.left.amp * flash.left.len : Rat) = 1)
    have hd : conserved.energy dark = (0 : Rat) := by
      rw [energy_eq]; exact (by decide +kernel : (dark.right.amp * dark.right.amp * dark.right.len + dark.left.amp * dark.left.amp * dark.left.len : Rat) = 0)
    intro h; rw [hf, hd] at h; exact absurd h (show (1 : Rat) ≠ 0 by decide)
  · show energyOf 0 (evolve 1 flash) ≠ energyOf 0 flash
    rw [flash_left_before, flash_left_after]; decide +kernel

/-- C2: the same for the field's momentum along x. -/
theorem c2 : Statement .C2 model := by
  show Goals.C2 conserved
  refine ⟨flow, fun (t : Rat) (s : Sys) (j : Fin 3) => ?_, ⟨flash, dark, 0, ?_⟩, ⟨1, flash, 0, ?_⟩⟩
  · by_cases hj : j = 0
    · subst hj; exact (momentum_eq (evolve t s)).trans (momentum_eq s).symm
    · exact (momentum_side (evolve t s) j hj).trans (momentum_side s j hj).symm
  · have hf : conserved.momentum flash 0 = (1 : Rat) := by
      rw [momentum_eq]; exact (by decide +kernel : (flash.right.amp * flash.right.amp * flash.right.len - flash.left.amp * flash.left.amp * flash.left.len : Rat) = 1)
    have hd : conserved.momentum dark 0 = (0 : Rat) := by
      rw [momentum_eq]; exact (by decide +kernel : (dark.right.amp * dark.right.amp * dark.right.len - dark.left.amp * dark.left.amp * dark.left.len : Rat) = 0)
    intro h; rw [hf, hd] at h; exact absurd h (show (1 : Rat) ≠ 0 by decide)
  · show momentumOf 0 (evolve 1 flash) 0 ≠ momentumOf 0 flash 0
    rw [flash_mom_before, flash_mom_after]; decide +kernel

end MaxwellPieces

def maxwell : Theory := {
  name := "Maxwell's electromagnetism (1865)",
  domains := [.light],
  about := "Maxwell's equations with the Lorentz force: classical electricity, magnetism and light, without quanta. It explains the 1/r² force, light as an electromagnetic wave and the conservation of charge, and fails on the light from hot bodies. Sources: Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics; Rayleigh and Jeans on blackbody light.",
  model := MaxwellPieces.model,
  met := [⟨.F1, MaxwellPieces.f1⟩, ⟨.T4, MaxwellPieces.t4⟩, ⟨.C1, MaxwellPieces.c1⟩, ⟨.C2, MaxwellPieces.c2⟩],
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
    note := "The equations run the same backwards. Proved for every field on a line with no charges: by d'Alembert's solution each field is a right-moving and a left-moving part moving at c, a unit of time is a step on whole field profiles, a step of −1 undoes it exactly, and a right-moving wave moves.",
    origin := "Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998)" },
  { id := "T5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "C1", evidence := .proved, proofs := [``MaxwellPieces.c1, ``Light.density_split],
    note := "Poynting's theorem: field energy is conserved. Proved for a right-moving and a left-moving light pulse, with the two halves of space as the two parts: field energy (density ½(E² + B²), in units of 1/(4π) of the Gaussian unit) flows from one half into the other as a pulse crosses, the total stays, and where the pulses overlap they never trade energy. Box-shaped pulses solve the equations only in the weak sense (their edges are jumps); there are no charges here, so field energy is never turned into motion.",
    origin := "Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Jackson, Classical Electrodynamics (1998)" },
  { id := "C2", evidence := .proved, proofs := [``MaxwellPieces.c2],
    note := "The field carries momentum; total momentum is conserved. Proved for the same two pulses: the field's momentum along x (density E·B with c = 1, forward for the right-moving pulse and back for the left-moving one) flows from one half of space into the other, and the total stays.",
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
