import RealityCheck.Basic
import RealityCheck.Complex
import RealityCheck.Hydrogen

/-!
# Bohr's atom (1913): a first-pass answer sheet

Bohr's model of the atom. Sources: Bohr, "On the Constitution of Atoms and Molecules", Philosophical Magazine
(1913); Pais, Niels Bohr's Times (1991). Most of physics outside the atom is taken from classical mechanics and
Coulomb's law, so it is marked borrowed.

A first pass, written Dec 3, 2026, to show how far a past theory got under the same rule as any other
Corrections welcome.
Only a target proved in Lean counts as met. Dec 6, 2026: the model now hands over hydrogen's levels as Bohr worked
them out, from his two conditions on a circular orbit (the Coulomb pull is the centripetal force; the angular
momentum is a whole number of ħ), solved in Lean in the shared kit RealityCheck.Hydrogen, and meets Q7. The rest
of the quantum kit is left empty: Bohr's model has orbits, not states that add, measurements or particle kinds.

Domain: quantum and atomic. Bohr's model claims the atom's levels and lines and nothing else.
-/

namespace Theories

open RealityCheck RealityCheck.Constructive

namespace Bohr

open RealityCheck.Cx

/-- Bohr's pieces. Only hydrogen's levels are the model's own: level `i` is the energy of the orbit with angular
momentum (i + 1)·ħ, in atomic units (hartrees), and the bound energies are the energies of Bohr's orbits. Every
other field is left empty or zero: the model has no superposition, no measurement rule and no list of kinds. -/
def quanta : Quanta fractionScalars where
  Amp := Cx Fraction
  normSq := Cx.normSq
  i := I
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
  coulomb := fun _ _ _ _ => (0 : Fraction)
  ampere := fun _ _ _ _ => (0 : Fraction)
  Wave := Empty
  waveSpeed := fun w => nomatch w
  weakL := fun _ => (0 : Fraction)
  weakR := fun _ => (0 : Fraction)
  weakStrength := (0 : Fraction)
  strongCoupling := fun _ _ => (0 : Fraction)
  yukawa := fun _ => (0 : Fraction)
  hydrogenLevel := Hydrogen.level
  boundEnergy := Hydrogen.bohrBound 1 1 1
  SetA := Empty
  SetB := Empty
  joint := fun a => nomatch a

def model : Model := { quanta := some quanta }

/-- Q7: Bohr's levels −1/(2n²) rise in steps, stay below zero and crowd up to it; the energies of his orbits are
exactly these (`Hydrogen.bohrBound_iff`, solving his two conditions); and the gaps follow 1 − 1/n². -/
theorem q7 : Statement .Q7 model := by
  show Goals.Q7 quanta
  refine ⟨fun n => ⟨Hydrogen.level_steps n, Hydrogen.level_neg n⟩, fun ε hε => Hydrogen.level_crowd (α := Fraction) ε hε,
    fun x => Hydrogen.bohrBound_iff x, Hydrogen.level_ratio⟩

end Bohr

def bohrModel : Theory := {
  name := "Bohr's atom (1913)",
  domains := [.quantum],
  model := Bohr.model,
  met := [⟨.Q7, Bohr.q7⟩],
  about := "Bohr's model of the atom: electrons on circular orbits with angular momentum in whole steps of ħ, jumping between them by emitting light. It explains hydrogen's discrete levels and spectrum, borrows the rest from classical physics, and fails beyond hydrogen-like atoms. Sources: Bohr, On the Constitution of Atoms and Molecules (1913); Pais, Niels Bohr's Times (1991).",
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
  { id := "F1", evidence := .unproven,
    note := "Uses Coulomb's law from classical electromagnetism." },
  { id := "F2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F4", evidence := .notYet,
    note := "Says nothing about this." },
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
    note := "Orbits with fixed steps, not waves: it gives no phase to a free neutron." },
  { id := "G14", evidence := .notYet,
    note := "Not worked out here. The model's rule of whole-number steps was made for orbits in an atom." },
  { id := "L1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "L2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "L3", evidence := .unproven,
    note := "Takes three-dimensional space from classical physics." },
  { id := "L4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "L5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "L7", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q1", evidence := .notYet,
    note := "No operators; orbits are classical paths." },
  { id := "Q2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q7", evidence := .proved, proofs := [``Bohr.q7, ``Hydrogen.bohr_energy, ``Hydrogen.bohrBound_iff],
    built := "the levels are the energies of Bohr's circular orbits, solved in Lean from his two conditions (the theory's starting postulates) in Hydrogen.bohr_energy",
    note := "Proved from Bohr's two conditions on a circular orbit: the Coulomb pull is the centripetal force (m·v²/r = k/r²) and the angular momentum is a whole number of ħ (m·v·r = n·ħ). Lean solves them, v = k/(nħ) and r = n²ħ²/(mk), so the orbit's energy m·v²/2 − k/r is −m·k²/(2n²ħ²); the model's bound energies are the energies of these orbits, and they are exactly the levels. The levels then rise in steps, stay below zero, crowd up to it, and their gaps follow 1 − 1/n² exactly. Atomic units (m = k = ħ = 1, hartrees): the goal is about ratios. The two conditions are Bohr's postulates, not derived from anything deeper.",
    origin := "Bohr, Philosophical Magazine 26 (1913)" },
  { id := "Q8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q9", evidence := .ruledOut,
    note := "Orbits have exact positions and momenta." },
  { id := "Q10", evidence := .notYet,
    note := "Says nothing about this: the model has orbits, not measurements that can be made together." },
  { id := "Q11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q12", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T5", evidence := .notYet,
    note := "Einstein's 1907 quantum solid is older than this model and is not part of it." },
  { id := "C1", evidence := .unproven,
    note := "Taken from classical mechanics." },
  { id := "C2", evidence := .unproven,
    note := "Taken from classical mechanics." },
  { id := "C3", evidence := .unproven,
    note := "Taken from classical mechanics, with the angular momentum quantized." },
  { id := "C4", evidence := .unproven,
    note := "Taken from classical electromagnetism." },
  { id := "K1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K7", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N1", evidence := .forcedFit,
    note := "Built from the measured charge and Planck's constant." },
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
