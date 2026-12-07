import RealityCheck

/-!
# An empty-handed model: every statement goal must reject it

A fairness check on the goals themselves (Dec 5, 2026; redone for the audited list). The model below hands over
every kit, but with nothing in it: one-point types, every number zero, every rule the trivial one. A goal such a
model could pass would be too weak to mean anything, so for each of the 44 statement goals (forms S and W) this
file proves the model does **not** meet it. CI compiles the file on every push; a goal loosened by mistake stops
it compiling.

The derived-number goals aren't here: they are false for any model that predicts nothing, and capped at adapted
for one that writes a number in. The merged targets (M3, L6, Q4, T1) and G7 have no goal at all.
-/

namespace RealityCheckDegenerate

open RealityCheck

def consts : Constants ratScalars := { c := 1, hbar := 1, kB := 1, year := 1 }

def kin : Kinematics ratScalars :=
  { Vel := Unit, add := fun _ _ => (), speedSq := fun _ => 0, Disp := Unit, dadd := fun _ _ => (),
    smul := fun _ _ => (), time := fun _ => 0, distSq := fun _ => 0, interval := fun _ => 0,
    influences := fun _ => True, boost := fun _ d => d, clockRate := fun _ => 1, History := Unit,
    steps := fun _ => [], allowed := fun _ => True, boostHistory := fun _ h => h }

def grav : Gravity ratScalars :=
  { Body := Unit, Start := Unit, accel := fun _ _ => 0, pull := fun _ _ _ => 0, Place := Unit,
    potential := fun _ => 0, clockRate := fun _ => 1, waveSpeed := 0, Mode := Unit, madd := fun _ _ => (),
    msmul := fun _ _ => (), turnMode := fun _ _ w => w }

def quanta : Quanta ratScalars :=
  { Amp := Int, normSq := fun _ => 0, i := 0, State := Unit, szero := (),
    sadd := fun _ _ => (), ssmul := fun _ _ => (), inner := fun _ _ => 0, Obs := Unit, Outcome := Unit,
    prob := fun _ _ _ => 0, after := fun _ _ s => s, spreadX := fun _ => 0,
    spreadP := fun _ => 0, fullTurn := fun s => s, Pair := Unit, pzero := (), both := fun _ _ => (),
    swap := fun p => p, PairObs := Unit, expect := fun _ _ => 0, Kind := Unit, kindOf := fun _ => (),
    restMass := fun _ => 0, mass := fun _ => 0, charge := fun _ => 0, baryon := fun _ => 0, spin2 := fun _ => 0,
    anti := fun k => k, photon := (), free := fun _ => True, composite := fun _ => False,
    colourless := fun _ => True, quark := fun _ => False, carrier := fun _ => True, decays := fun _ => [],
    survival := fun _ _ => 1, becomes := fun _ _ => True, coulomb := fun _ _ _ => 0, ampere := fun _ _ _ => 0,
    Wave := Unit, waveSpeed := fun _ => 0, weakL := fun _ => 0, weakR := fun _ => 0, weakStrength := 0,
    strongCoupling := fun _ => 0, yukawa := fun _ => 0, hydrogenLevel := fun _ => 0,
    boundEnergy := fun _ => False, SetA := Unit, SetB := Unit, joint := fun _ _ _ _ => 0 }

def thermo : Thermo ratScalars :=
  { Micro := Unit, step := fun x => x, micros := [()], cell := fun _ => 0, startCell := 0,
    eraseHeat := fun _ => 0 }

def conserved : Conserved ratScalars :=
  { Sys := Unit, evolve := fun _ x => x, Part := Unit, part := fun _ x => x, alone := fun _ p => p,
    energyOf := fun _ => 0, momentumOf := fun _ _ => 0, angMomOf := fun _ _ => 0 }

def cosmos : Cosmos ratScalars :=
  { scale := fun _ => 0, now := 0, recession := fun _ => 0, stretch := fun _ => 0, occupancyT := fun _ _ => 0,
    Dir := Unit, afterglowTemp := fun _ => 0, contrast := fun _ => 0, matterStart := 0, matterEnd := 0,
    angleExcess := fun _ => 0 }

def emission : Emission ratScalars :=
  { Process := Unit, massBefore := fun _ => 0, massAfter := fun _ => 0, energyOut := fun _ => 0 }

def model : Model :=
  { consts := some consts, emission := some emission, kin := some kin, grav := some grav, quanta := some quanta, thermo := some thermo,
    conserved := some conserved, cosmos := some cosmos }

theorem lt_irr (h : (0:Rat) < 0) : False := by grind

/-! ## Matter and particles -/

theorem m1 : ¬ Statement .M1 model := fun ⟨_, _, _, _, _, ⟨_, _, h, _⟩, _⟩ => List.not_mem_nil h
theorem m2 : ¬ Statement .M2 model := fun ⟨_, _, h, _⟩ => h rfl
theorem m4 : ¬ Statement .M4 model := fun ⟨_, _, _, _, _, h⟩ => h rfl
theorem m5 : ¬ Statement .M5 model := fun ⟨⟨_, _, h⟩, _⟩ => h rfl
theorem m6 : ¬ Statement .M6 model := fun ⟨⟨_, _, h⟩, _⟩ => h rfl
theorem m7 : ¬ Statement .M7 model := fun ⟨_, _, _, ⟨_, _, h, _⟩, _⟩ => h rfl
theorem m8 : ¬ Statement .M8 model := fun ⟨_, _, _, _, ⟨_, h, _⟩⟩ => h rfl
theorem m9 : ¬ Statement .M9 model := fun ⟨_, _, _, h, _⟩ => h rfl
theorem m10 : ¬ Statement .M10 model := fun ⟨_, _, _, _, ⟨_, h⟩, _⟩ => h

/-! ## Forces -/

theorem le_of_ten {a b : Rat} (h0 : 0 < a) (h : 10 * a ≤ b) : a ≤ b := by grind
theorem f1_aux {km r : Rat} (hk : 0 < km) (h : 0 * r = 2 * km * 1 * 1) : False := by grind
theorem f1 : ¬ Statement .F1 model := fun ⟨_, _, _, _, R₁, _, _, hkm, _, hR₁, hR, _, hamp, _⟩ =>
  f1_aux hkm (hamp 1 1 R₁ Rat.le_refl (le_of_ten hR₁ hR))
theorem f2 : ¬ Statement .F2 model := fun ⟨_, _, ⟨_, h, _⟩⟩ => h rfl
theorem f3 : ¬ Statement .F3 model := fun ⟨m, hm, h, _⟩ => by
  have hm' : (0:Rat) < m := hm
  exact lt_irr (h m Rat.le_refl (by grind))
theorem f4 : ¬ Statement .F4 model := fun ⟨_, h, _⟩ => absurd h (by decide)
theorem f5 : ¬ Statement .F5 model := fun ⟨_, _, _, _, _, h, _⟩ => lt_irr h

/-! ## Gravity -/

theorem g1 : ¬ Statement .G1 model := fun ⟨⟨_, _, h⟩, _⟩ => h rfl
theorem g2_aux {G A₁ A₂ R₁ R₂ : Rat} (hG : 0 < G) (hA₁ : 0 < A₁) (hA : 1000 * A₁ ≤ A₂) (hR₁ : 0 < R₁)
    (hR : (1000000000000000 : Rat) * R₁ ≤ R₂)
    (h : ∀ m₁ m₂ r : Rat, R₁ ≤ r → r ≤ R₂ → A₁ * r * r ≤ m₁ → m₁ ≤ A₂ * r * r → A₁ * r * r ≤ m₂ →
      m₂ ≤ A₂ * r * r → G * m₁ * m₂ - 0 * (r * r) ≤ G * m₁ * m₂ / 100) : False := by
  have hm : 0 < A₁ * R₁ * R₁ := Rat.mul_pos (Rat.mul_pos hA₁ hR₁) hR₁
  have hRR : 0 < R₁ * R₁ := Rat.mul_pos hR₁ hR₁
  have hup : A₁ * R₁ * R₁ ≤ A₂ * R₁ * R₁ := by
    have : 0 ≤ (A₂ - A₁) * (R₁ * R₁) := Rat.mul_nonneg (by grind) (Rat.le_of_lt hRR)
    grind
  have hR₂ : R₁ ≤ R₂ := by grind
  have hX : 0 < G * (A₁ * R₁ * R₁) * (A₁ * R₁ * R₁) := Rat.mul_pos (Rat.mul_pos hG hm) hm
  have key := h (A₁ * R₁ * R₁) (A₁ * R₁ * R₁) R₁ Rat.le_refl hR₂ Rat.le_refl hup Rat.le_refl hup
  generalize G * (A₁ * R₁ * R₁) * (A₁ * R₁ * R₁) = X at *
  have e : X / 100 * 100 = X := Rat.div_mul_cancel (by decide)
  generalize X / 100 = Y at *
  grind
theorem big : @Eq Rat (@ofInt ratScalars (10^15)) (1000000000000000 : Rat) :=
  (of_decide_eq_true (by decide +kernel : decide (((10^15 : Int) : Rat) = 1000000000000000) = true) :
    ((10^15 : Int) : Rat) = 1000000000000000)
theorem g2 : ¬ Statement .G2 model := fun ⟨_, _, _, _, _, hG, hA₁, hA, hR₁, hR, h⟩ =>
  g2_aux hG hA₁ hA hR₁ (big ▸ hR) (fun m₁ m₂ r a b c d e f => (h m₁ m₂ r a b c d e f).2)
theorem g5 : ¬ Statement .G5 model := fun ⟨_, _, h, _⟩ => by
  obtain ⟨_, hp, _⟩ := h 1 (by grind); exact hp rfl
theorem g6 : ¬ Statement .G6 model := fun ⟨_, _, _, _, _, _, h, _⟩ => by
  have : (0:Rat) = 1 := (h 0 0 1 1 rfl).1; grind

/-! ## Light, the speed limit and moving frames -/

theorem l1 : ¬ Statement .L1 model := fun ⟨_, ⟨_, h⟩, _⟩ => by
  have : (0:Rat) = 1 * 1 := h; grind
theorem l2 : ¬ Statement .L2 model := fun ⟨_, _, _, ⟨_, _, _, h⟩, _⟩ => h rfl
theorem l3 : ¬ Statement .L3 model := fun ⟨⟨e, _, h, _⟩, _⟩ => by
  have := congrFun (h (fun _ => 0) (fun _ => 1) rfl) 0
  have : (0:Rat) = 1 := this
  grind
theorem l4 : ¬ Statement .L4 model := fun ⟨_, _, ⟨_, _, h, _⟩, _⟩ => lt_irr h
theorem l5 : ¬ Statement .L5 model := fun ⟨_, ⟨_, h, _⟩, _⟩ => by
  have : (1024:Rat) * (1 * 1) ≤ 10000 * 0 := h; grind

theorem l7 : ¬ Statement .L7 model := fun ⟨_, ⟨_, h⟩, _⟩ => lt_irr h

/-! ## Quantum behaviour -/

theorem q1 : ¬ Statement .Q1 model := fun ⟨_, _, _, _, _, h, _⟩ => lt_irr h
theorem q2 : ¬ Statement .Q2 model := fun ⟨_, _, _, _, _, h, _⟩ => lt_irr h
theorem q3 : ¬ Statement .Q3 model := fun ⟨_, h⟩ => q2 h
theorem q5 : ¬ Statement .Q5 model := fun ⟨_, h, _⟩ => by
  have : (0:Rat) + 0 + 0 + 0 = 1 := h () (); grind
theorem q10 : ¬ Statement .Q10 model := fun ⟨_, h, _⟩ => by
  have : (0:Rat) + 0 + 0 + 0 + 0 + 0 + 0 + 0 = 1 := h true 0; grind
theorem q6 : ¬ Statement .Q6 model := fun ⟨⟨_, _, _, h, _⟩, _⟩ => lt_irr h
theorem q7 : ¬ Statement .Q7 model := fun ⟨h, _⟩ => lt_irr (h 0).2
theorem q9 : ¬ Statement .Q9 model := fun ⟨_, h, _⟩ => by
  obtain ⟨_, hs, _⟩ := h 1 (by grind)
  have : (0:Int) = 1 := hs
  omega

/-! ## Time, heat and information -/

theorem together_one (n : Nat) : thermo.together n = 1 := by
  simp [Thermo.together, Thermo.start, thermo]
theorem t2 : ¬ Statement .T2 model := fun ⟨_, _, ⟨n, h⟩⟩ => by
  have h' : thermo.together n < thermo.together 0 := h
  rw [together_one, together_one] at h'; omega
theorem t3 : ¬ Statement .T3 model := fun ⟨_, h⟩ => by
  have : (65:Rat) * (1 * 1) ≤ 100 * 0 := (h 1 (by grind)).1
  grind
theorem t4 : ¬ Statement .T4 model := fun ⟨_, ⟨n, h⟩, _⟩ => by
  have h' : thermo.together n < thermo.together 0 := h
  rw [together_one, together_one] at h'; omega

/-! ## What is conserved -/

theorem c1 : ¬ Statement .C1 model := fun h => h.elim (fun ⟨_, ⟨_, _, _, _, _, h⟩, _⟩ => h rfl) (fun ⟨_, hk, _⟩ => by cases hk)
theorem c2 : ¬ Statement .C2 model := fun h => h.elim (fun ⟨_, ⟨_, _, _, _, _, h⟩, _⟩ => h rfl) (fun ⟨_, hk, _⟩ => by cases hk)
theorem c3 : ¬ Statement .C3 model := fun h => h.elim (fun ⟨_, ⟨_, _, _, _, _, h⟩, _⟩ => h rfl) (fun ⟨_, hk, _⟩ => by cases hk)
theorem c4 : ¬ Statement .C4 model := fun ⟨_, _, ⟨_, _, _, _, _, _, h⟩, _⟩ => h rfl

/-! ## The universe as a whole -/

theorem no_hubble_aux {H : Rat} (hH : 0 < H)
    (h : ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧ ∀ d : Rat, 0 < d → d < δ → H * d - 0 ≤ ε * H * d) : False := by
  obtain ⟨δ, hδ, hd⟩ := h (1 / 2) (by decide +kernel)
  have e : δ / 2 * 2 = δ := Rat.div_mul_cancel (by decide)
  have hy : 0 < δ / 2 ∧ δ / 2 < δ := by generalize δ / 2 = y at e ⊢; grind
  have key := hd (δ / 2) hy.1 hy.2
  have hX : 0 < H * (δ / 2) := Rat.mul_pos hH hy.1
  have e2 : (1 : Rat) / 2 * 2 = 1 := Rat.div_mul_cancel (by decide)
  generalize (1 : Rat) / 2 = x at *
  generalize δ / 2 = y at *
  have e3 : x * H * y * 2 = H * y := by
    have : x * H * y * 2 = (x * 2) * (H * y) := by grind
    rw [this, e2]; grind
  grind

theorem no_hubble {H : Rat} (hH : 0 < H) : ¬ cosmos.hubble H := fun h =>
  no_hubble_aux hH (fun ε hε => let ⟨δ, hδ, hd⟩ := h ε hε; ⟨δ, hδ, fun d h1 h2 => (hd d h1 h2).2⟩)

theorem k1 : ¬ Statement .K1 model := fun ⟨h, _⟩ => lt_irr h
theorem k2 : ¬ Statement .K2 model := fun ⟨_, e, _, he, _, h⟩ => by
  have : (2:Rat) * 0 < 0 + 0 := h e he (Rat.le_refl)
  grind
theorem k3 : ¬ Statement .K3 model := fun ⟨h, _⟩ => lt_irr (h 1 1 (by grind) (by grind))
theorem k5 : ¬ Statement .K5 model := fun ⟨h, _⟩ => lt_irr h
theorem k6 : ¬ Statement .K6 model := fun ⟨_, _, hH, h, _⟩ => no_hubble hH h

/-! ## Merged targets and G7 have no goal -/

theorem merged : ¬ Statement .M3 model ∧ ¬ Statement .L6 model ∧ ¬ Statement .Q4 model ∧ ¬ Statement .T1 model ∧
    ¬ Statement .G7 model := ⟨id, id, id, id, id⟩

/-! ## Old loopholes, kept shut

Each of these once passed a goal and no longer does. -/

/-- L5 with c ≤ 0: no speed is below c, so "every clock below c" was empty. -/
def backwardLight : Model := { consts := some { c := -1, hbar := 1, kB := 1, year := 1 }, kin := some kin }
theorem l5_backward : ¬ Statement .L5 backwardLight := fun ⟨h, _⟩ => by
  have : (0:Rat) < -1 := h; grind

/-- M11 is a number goal: a model can write the number in and Lean will agree it is in range, so the target list
marks it as a number (it caps at adapted, like the rest, until it is derived from declared inputs). -/
def writesM11 : Model := { predict := fun k => if k = "M11" then some 8409 else none }
theorem m11_written_in : Statement .M11 writesM11 := by
  simp [Statement, NumGoal, Predicts, writesM11, range, TId.name]
theorem m11_capped : (targets.find? (fun t => t.id == "M11")).map (·.goal.isNumber) = some true := by decide

/-- The old T1 passed with "record := earlier" and the old T2 with any rising function called entropy. Coarse
entropy is now computed from the evolution itself, so an evolution that does nothing (above) can't pass T2. -/
theorem t2_needs_spreading : ∀ n, thermo.together n = thermo.together 0 := fun n => by
  rw [together_one, together_one]

end RealityCheckDegenerate

#reality_check_audit
