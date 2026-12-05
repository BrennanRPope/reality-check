import RealityCheck

/-!
# An empty-handed model: every statement goal must reject it

A fairness check on the goals themselves (Dec 5, 2026). The model below hands over every kit, but with nothing in
it: one-point types, every number zero, every rule the trivial one. A goal such a model could pass would be too
weak to mean anything, so for each of the 43 statement goals this file proves the model does **not** meet it. CI
compiles the file on every push; a goal loosened by mistake stops it compiling.

The number goals aren't here: they are false for any model that predicts nothing, and capped at adapted for one
that does.
-/

namespace RealityCheckDegenerate

open RealityCheck

def consts : Constants ratScalars := { c := 1, hbar := 1, kB := 1 }

def kin : Kinematics ratScalars :=
  { Vel := Unit, add := fun _ _ => (), speed := fun _ => 0, Disp := Unit, dadd := fun _ _ => (),
    smul := fun _ _ => (), time := fun _ => 0, dist := fun _ => 0, interval := fun _ => 0,
    influences := fun _ => True, boost := fun _ d => d, clockRate := fun _ => 1, History := Unit,
    allowed := fun _ => True, boostHistory := fun _ h => h }

def grav : Gravity ratScalars :=
  { Body := Unit, Start := Unit, Path := Unit, fall := fun _ _ => (), pull := fun _ _ _ => 0, Place := Unit,
    potential := fun _ => 0, clockRate := fun _ => 1, waveSpeed := 0, Mode := Unit, madd := fun _ _ => (),
    msmul := fun _ _ => (), turnMode := fun _ _ w => w, Solution := Unit, horizon := fun _ => False,
    area := fun _ => 0, merges := fun _ _ _ => False }

def quanta : Quanta ratScalars :=
  { Amp := Int, real := fun _ => 0, normSq := fun _ => 0, i := 0, State := Unit, szero := (),
    sadd := fun _ _ => (), ssmul := fun _ _ => (), inner := fun _ _ => 0, Obs := Unit, Outcome := Unit,
    prob := fun _ _ _ => 0, after := fun _ _ s => s, eigen := fun _ _ => (), Op := Unit, omul := fun _ _ => (),
    osub := fun _ _ => (), ofAmp := fun _ => (), position := (), momentum := (), spreadX := fun _ => 0,
    spreadP := fun _ => 0, fullTurn := fun s => s, Pair := Unit, pzero := (), both := fun _ _ => (),
    swap := fun p => p, PairObs := Unit, expect := fun _ _ => 0, Kind := Unit, kindOf := fun _ => (),
    restMass := fun _ => 0, mass := fun _ => 0, charge := fun _ => 0, baryon := fun _ => 0, spin2 := fun _ => 0,
    anti := fun k => k, photon := (), free := fun _ => True, colourless := fun _ => True, quark := fun _ => False,
    carrier := fun _ => True, leftHanded := fun _ => False, rightHanded := fun _ => False, decays := fun _ => [],
    survival := fun _ _ => 1, becomes := fun _ _ => True, coulomb := fun _ _ _ => 0, Wave := Unit,
    waveSpeed := fun _ => 0, weakCharge := fun _ => 0, strongCoupling := fun _ => 0,
    separationEnergy := fun _ => 0, yukawa := fun _ => 0, hydrogenLevel := fun _ => 0,
    boundEnergy := fun _ => False, SetA := Unit, SetB := Unit, corr := fun _ _ => 0, aliceProb := fun _ _ => 0 }

def thermo : Thermo ratScalars :=
  { Hist := Unit, fromStart := fun _ => True, entropy := fun _ _ => 0, record := fun _ _ _ => False,
    eraseHeat := fun _ => 0, Micro := Unit, step := fun x => x }

def conserved : Conserved ratScalars :=
  { Sys := Unit, evolve := fun _ x => x, energyOf := fun _ _ => 0, momentumOf := fun _ _ _ => 0,
    angMomOf := fun _ _ _ => 0, chargeOf := fun _ _ => 0 }

def cosmos : Cosmos ratScalars :=
  { scale := fun _ => 0, now := 0, recession := fun _ => 0, occupancy := fun _ => 0, Dir := Unit,
    afterglowTemp := fun _ => 0, contrast := fun _ => 0, matterStart := 0, matterEnd := 0 }

def model : Model :=
  { consts := some consts, kin := some kin, grav := some grav, quanta := some quanta, thermo := some thermo,
    conserved := some conserved, cosmos := some cosmos }

theorem lt_irr (h : (0:Rat) < 0) : False := by grind

/-! ## Matter and particles -/

theorem m1 : ¬ Statement .M1 model := fun ⟨_, ⟨_, _, _, h⟩, _⟩ => h rfl
theorem m2 : ¬ Statement .M2 model := fun ⟨⟨_, h⟩, _⟩ => h rfl
theorem m3 : ¬ Statement .M3 model := fun ⟨_, ⟨_, _, h, _⟩, _⟩ => h rfl
theorem m4 : ¬ Statement .M4 model := fun ⟨_, _, _, _, ⟨_, _, h⟩, _⟩ => h rfl
theorem m5 : ¬ Statement .M5 model := fun ⟨⟨_, _, h⟩, _⟩ => h rfl
theorem m6 : ¬ Statement .M6 model := fun ⟨⟨_, _, h⟩, _⟩ => h rfl
theorem m7 : ¬ Statement .M7 model := fun ⟨_, _, ⟨_, h⟩, _⟩ => h rfl
theorem m8 : ¬ Statement .M8 model := fun ⟨_, _, _, _, ⟨_, h, _⟩⟩ => h rfl
theorem m9 : ¬ Statement .M9 model := fun ⟨_, _, _, h, _⟩ => h rfl
theorem m10 : ¬ Statement .M10 model := fun ⟨_, _, ⟨_, h, _⟩, _⟩ => h

/-! ## Forces -/

theorem f1 : ¬ Statement .F1 model := fun ⟨_, _, _, h⟩ => by
  have : (0:Rat) = 1 := h (); grind
theorem f2 : ¬ Statement .F2 model := fun ⟨_, ⟨_, h⟩, _⟩ => h
theorem f3 : ¬ Statement .F3 model := fun ⟨h, _⟩ => lt_irr (h 1 (by grind))
theorem f4 : ¬ Statement .F4 model := fun ⟨_, ⟨_, _, h⟩, _⟩ => lt_irr h
theorem f5 : ¬ Statement .F5 model := fun ⟨_, h, _⟩ => h

/-! ## Gravity -/

theorem g1 : ¬ Statement .G1 model := fun ⟨⟨_, _, h⟩, _⟩ => h rfl
theorem g2 : ¬ Statement .G2 model := fun ⟨G, hG, h⟩ => by
  obtain ⟨R, hR⟩ := h (1 / 2) (by grind)
  have hG' : (0:Rat) < G := hG
  have key : (G:Rat) * 1 * 1 - 0 * (R * R) ≤ 1 / 2 * G * 1 * 1 := (hR 1 1 R (by grind) (by grind) (Rat.le_refl)).2
  have e : (1:Rat) / 2 * 2 = 1 := Rat.div_mul_cancel (by grind)
  generalize (1:Rat) / 2 = x at *
  grind
theorem g5 : ¬ Statement .G5 model := fun ⟨_, _, h, _⟩ => by
  obtain ⟨_, hp, _⟩ := h 1 (by grind); exact hp rfl
theorem g6 : ¬ Statement .G6 model := fun ⟨_, h, _⟩ => by
  have : (0:Rat) = 1 := h; grind
theorem g7 : ¬ Statement .G7 model := fun ⟨⟨_, _, _, h, _⟩, _⟩ => h

/-! ## Light, the speed limit and moving frames -/

theorem l1 : ¬ Statement .L1 model := fun ⟨_, ⟨_, h⟩, _⟩ => by
  have : (0:Rat) = 1 := h; grind
theorem l2 : ¬ Statement .L2 model := fun ⟨_, _, ⟨_, h⟩, _⟩ => h trivial
theorem l3 : ¬ Statement .L3 model := fun ⟨e, _, h, _⟩ => by
  have := congrFun (h (fun _ => 0) (fun _ => 1) rfl) 0
  have : (0:Rat) = 1 := this
  grind
theorem l4 : ¬ Statement .L4 model := fun ⟨_, _, ⟨_, _, _, h⟩⟩ => lt_irr h
theorem l5 : ¬ Statement .L5 model := fun ⟨_, ⟨_, h, _⟩, _⟩ => lt_irr h
theorem l6 : ¬ Statement .L6 model := fun ⟨_, _, _, ⟨_, _, _, h⟩, _⟩ => h rfl

/-! ## Quantum behaviour -/

theorem q1 : ¬ Statement .Q1 model := fun ⟨_, _, _, _, h⟩ => h rfl
theorem q2 : ¬ Statement .Q2 model := fun ⟨_, ⟨_, _, _, h, _⟩⟩ => lt_irr h
theorem q3 : ¬ Statement .Q3 model := fun ⟨_, ⟨_, _, _, _, h, _⟩⟩ => lt_irr h
theorem q4 : ¬ Statement .Q4 model := fun ⟨_, h⟩ => h
theorem q5 : ¬ Statement .Q5 model := fun ⟨_, _, ⟨_, _, _, _, h⟩, _⟩ => by
  have : (14:Rat) ≤ 5 * (0 + 0 + 0 - 0) := h
  grind
theorem q6 : ¬ Statement .Q6 model := fun ⟨⟨_, _, _, h, _⟩, _⟩ => lt_irr h
theorem q7 : ¬ Statement .Q7 model := fun ⟨h, _⟩ => lt_irr (h 0).2
theorem q9 : ¬ Statement .Q9 model := fun ⟨_, h, _⟩ => by
  obtain ⟨_, hs, _⟩ := h 1 (by grind)
  have : (0:Int) = 1 := hs
  omega

/-! ## Time, heat and information -/

theorem t1 : ¬ Statement .T1 model := fun ⟨_, ⟨_, _, _, _, _, h⟩⟩ => h
theorem t2 : ¬ Statement .T2 model := fun ⟨_, ⟨_, _, _, h⟩⟩ => lt_irr h
theorem t3 : ¬ Statement .T3 model := fun ⟨_, h⟩ => by
  have : (6931:Rat) / 10000 * (1 * 1) ≤ 0 := (h 1 (by grind)).1
  have e : (6931:Rat) / 10000 * 10000 = 6931 := Rat.div_mul_cancel (by grind)
  grind
theorem t4 : ¬ Statement .T4 model := fun ⟨⟨_, h⟩, _⟩ => h rfl

/-! ## What is conserved -/

theorem c1 : ¬ Statement .C1 model := fun ⟨_, _, ⟨_, _, h⟩, _⟩ => h rfl
theorem c2 : ¬ Statement .C2 model := fun ⟨_, _, ⟨_, _, _, h⟩, _⟩ => h rfl
theorem c3 : ¬ Statement .C3 model := fun ⟨_, _, ⟨_, _, _, h⟩, _⟩ => h rfl
theorem c4 : ¬ Statement .C4 model := fun ⟨_, _, ⟨_, _, h⟩, _⟩ => h rfl

/-! ## The universe as a whole -/

theorem k1 : ¬ Statement .K1 model := fun ⟨h, _⟩ => lt_irr h
theorem k2 : ¬ Statement .K2 model := fun ⟨e, he, h⟩ => by
  have : (2:Rat) * 0 < 0 + 0 := h e he (Rat.le_refl)
  grind
theorem k3 : ¬ Statement .K3 model := fun ⟨h, _⟩ => lt_irr (h 1 (by grind))
theorem k5 : ¬ Statement .K5 model := fun ⟨h, _⟩ => lt_irr h

/-! ## Old loopholes, kept shut

Each of these once passed a goal and no longer does. -/

/-- L5 with c ≤ 0: no speed is below c, so "every clock below c" was empty. -/
def backwardLight : Model := { consts := some { c := -1, hbar := 1, kB := 1 }, kin := some kin }
theorem l5_backward : ¬ Statement .L5 backwardLight := fun ⟨h, _⟩ => by
  have : (0:Rat) < -1 := h; grind

/-- M11 is a number goal: a model can write both numbers in and Lean will agree they are in range, so the target
list marks it as a number (it caps at adapted, like the rest). -/
def writesM11 : Model :=
  { predict := fun k => if k = "M11.electron" then some 1 else if k = "M11.proton" then some 8409 else none }
theorem m11_written_in : Statement .M11 writesM11 := by
  simp [Statement, Predicts, writesM11, electronSizeRange, protonRadiusRange, range]
theorem m11_capped : (targets.find? (fun t => t.id == "M11")).map (·.goal.isNumber) = some true := by decide

end RealityCheckDegenerate

#reality_check_audit
