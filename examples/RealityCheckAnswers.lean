import RealityCheck
-- Import your theory's library here, then cite its theorems in `proofs`, e.g.
-- import MyTheory

/-!
# Reality Check answer sheet: reality-check

One answer per target (https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md).
Every target starts at `.notYet`. Change an answer as the theory gets further:

    { id := "L1", evidence := .proved, proofs := [``MyTheory.top_speed], note := "velocity addition caps at c" }

Evidence: .proved (in Lean), .checked (by a script), .partly, .adapted, .forcedFit, .unproven, .notYet, .ruledOut.
Each shows as a coloured label: Derived (.proved and met), Partly derived (.checked, .partly), Adapted
(.adapted, .forcedFit), Unproven (.unproven, or the older .borrowed), Not yet, Ruled out. Add `origin := "..."` to credit where an idea came from.
A target counts as met only when it is .proved and `met` holds a proof of its goal for your `model`
(see RealityCheck/Goals.lean and examples/ToyTheory.lean in the Reality Check repo). A target whose goal is a
predicted number caps at Adapted for now, and the last line audits every proof here: nothing may rest on
sorry, native_decide or an axiom of your own.
-/

namespace RealityCheckAnswers

open RealityCheck

def theory : Theory := { name := "reality-check", answers := [
  { id := "M1", evidence := .notYet },  -- Some particles last indefinitely: the electron and the proton have never been seen to de…
  { id := "M2", evidence := .notYet },  -- Unstable particles decay at random, each kind with its own fixed half-life, so a sample…
  { id := "M3", evidence := .notYet },  -- Particles come in a few discrete kinds, and every particle of a kind has the same mass.
  { id := "M4", evidence := .notYet },  -- Charge comes in whole steps of the electron's charge; quarks carry thirds and are never…
  { id := "M5", evidence := .notYet },  -- Matter particles have spin one half: a full turn flips their sign and only two full turn…
  { id := "M6", evidence := .notYet },  -- Two identical spin-½ particles never share a state (exclusion), while whole-spin particl…
  { id := "M7", evidence := .notYet },  -- Particles of one kind are exactly identical: swapping two changes nothing measurable.
  { id := "M8", evidence := .notYet },  -- Every particle has an antiparticle with the same mass and opposite charge, and a pair ca…
  { id := "M9", evidence := .notYet },  -- Matter comes in three copies (generations) that differ only in mass.
  { id := "M10", evidence := .notYet },  -- Quarks are confined: they come in colourless threes and pairs, and pulling them apart ma…
  { id := "M11", evidence := .notYet },  -- Particles have definite sizes: the electron shows none down to about 10⁻¹⁸ m, while the…
  { id := "M12", evidence := .notYet },  -- The universe holds far more matter than antimatter.
  { id := "F1", evidence := .notYet },  -- Charges pull or push as 1/r², and light is a wave of the same field.
  { id := "F2", evidence := .notYet },  -- The weak force acts only on left-handed matter (parity is broken).
  { id := "F3", evidence := .notYet },  -- The strong force binds quarks into protons and neutrons, weakens at short range and stre…
  { id := "F4", evidence := .notYet },  -- Forces are carried by whole-spin particles: the photon, the W and Z, and gluons.
  { id := "F5", evidence := .notYet },  -- Particles get their masses from a field whose quantum is a spin-0 boson.
  { id := "G1", evidence := .notYet },  -- Everything falls the same way, whatever it is made of.
  { id := "G2", evidence := .notYet },  -- Gravity pulls as 1/r² at long range, grows with mass and never cancels.
  { id := "G3", evidence := .notYet },  -- Light grazing the Sun bends.
  { id := "G4", evidence := .notYet },  -- Mercury's orbit turns faster than Newton's pull from the other planets explains.
  { id := "G5", evidence := .notYet },  -- Clocks run slower lower down in a gravitational field.
  { id := "G6", evidence := .notYet },  -- Orbiting pairs lose energy to gravitational waves, which travel at light speed with two…
  { id := "G7", evidence := .notYet },  -- Black holes exist: they merge, ring down and cast shadows, and a merger never shrinks th…
  { id := "G8", evidence := .notYet },  -- A spinning mass drags the space round it.
  { id := "G9", evidence := .notYet },  -- Galaxies spin faster at their edges than their visible matter explains.
  { id := "L1", evidence := .notYet },  -- There is one top speed, the same for every observer.
  { id := "L2", evidence := .notYet },  -- The laws are the same in every moving frame: there is no preferred frame.
  { id := "L3", evidence := .notYet },  -- Space has three directions and time has one.
  { id := "L4", evidence := .notYet },  -- Nothing outruns light, and causes come before their effects.
  { id := "L5", evidence := .notYet },  -- Moving clocks run slow and moving rulers shorten.
  { id := "L6", evidence := .notYet },  -- Two boosts in different directions leave a rotation (Thomas precession).
  { id := "Q1", evidence := .notYet },  -- Order matters: measuring position then momentum is not the same as measuring them the ot…
  { id := "Q2", evidence := .notYet },  -- Single particles interfere with themselves, even sent one at a time.
  { id := "Q3", evidence := .notYet },  -- Odds are the squared size of an amplitude (the Born rule).
  { id := "Q4", evidence := .notYet },  -- Amplitudes need complex numbers; real ones are not enough.
  { id := "Q5", evidence := .notYet },  -- Entangled pairs beat Bell's limit of 2, up to 2√2, and still send no signal.
  { id := "Q6", evidence := .notYet },  -- A measurement gives one definite result.
  { id := "Q7", evidence := .notYet },  -- Energy comes in quanta set by Planck's constant, and bound systems have discrete levels.
  { id := "Q8", evidence := .notYet },  -- The electron's magnetic moment is g/2 = 1.00115965218059(13).
  { id := "Q9", evidence := .notYet },  -- Position and momentum can't both be sharp: the product of their spreads is at least ħ/2.
  { id := "T1", evidence := .notYet },  -- Time has a direction: we remember the past, not the future.
  { id := "T2", evidence := .notYet },  -- The entropy of a closed system never falls (the second law).
  { id := "T3", evidence := .notYet },  -- Erasing a bit of information costs at least kT ln 2 of heat.
  { id := "T4", evidence := .notYet },  -- Closed quantum systems lose no information: their evolution can be undone.
  { id := "C1", evidence := .notYet },  -- Energy is conserved.
  { id := "C2", evidence := .notYet },  -- Momentum is conserved.
  { id := "C3", evidence := .notYet },  -- Angular momentum is conserved.
  { id := "C4", evidence := .notYet },  -- Electric charge is conserved.
  { id := "K1", evidence := .notYet },  -- The universe expands: farther galaxies recede faster.
  { id := "K2", evidence := .notYet },  -- The expansion is speeding up.
  { id := "K3", evidence := .notYet },  -- Space is filled with light from a hot, even early universe, the same in every direction…
  { id := "K4", evidence := .notYet },  -- The light elements formed in the first minutes: about a quarter of ordinary matter is he…
  { id := "K5", evidence := .notYet },  -- Galaxies and clusters grew from small early ripples.
  { id := "K6", evidence := .notYet },  -- Space is close to flat on the largest scales.
  { id := "N1", evidence := .notYet },  -- Electromagnetism's strength, the fine-structure constant α.
  { id := "N2", evidence := .notYet },  -- The proton is 1836.15267343 times as heavy as the electron.
  { id := "N3", evidence := .notYet },  -- The muon is 206.7682830 times as heavy as the electron.
  { id := "N4", evidence := .notYet },  -- Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their…
  { id := "N5", evidence := .notYet }  -- The vacuum's energy (the cosmological constant) is tiny, about 10⁻¹²² in Planck units.
] }

end RealityCheckAnswers

def main : IO UInt32 := RealityCheck.run RealityCheckAnswers.theory

#reality_check_audit
