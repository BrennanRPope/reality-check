import RealityCheck

/-!
# A lookup table: the goals a model with no physics in it can meet

The opposite of `examples/Degenerate.lean`, added after the review of Dec 8, 2026. Degenerate hands over nothing
and must fail every statement goal. This model hands over **the answers themselves**, typed in as tables and
formulas, with no theory behind them: no states, no evolution, no field equations. Each goal it meets is a goal
that can be passed by writing the answer in, so a proof of it alone can't show that a theory produces the result.

It meets nine goals:

- **G1** (free fall doesn't depend on makeup): one acceleration, 1, for every body.
- **L7** (mass lost times c² is the energy given off): one process that loses mass 1 and gives off energy 1.
- **T3** (erasing a bit releases about kT·ln 2): the heat 0.7·kT typed in.
- **Q5** (Bell's limit broken, Tsirelson's kept): sixteen chances, (1 ± e)/4 with e = 0.7067, typed in.
- **Q7** (hydrogen's levels): −1/(2n²) typed in, with the kit's arithmetic about that formula.
- **Q10** (the Peres–Mermin square): a table of chances on the right triples typed in.
- **F3** (the strong coupling falls with energy): the curve 1/μ typed in.
- **K5** (ripples grow with the scale factor): contrast in proportion to the scale factor typed in.
- **K6** (space is flat): the angle excess typed in as 0.

CI runs it and checks that **every goal it meets is marked weak** in `RealityCheck/Targets.lean` (or is a derived
number, whose formula is typed in by design). The other weak targets are marked from reading their goals (review
of Dec 8, 2026, section 1); this file doesn't build a table for every one of them.

What it shows for scoring: a met goal on a weak target counts as Derived only when the answer says where its
pieces are built (`Answer.built`). This sheet says nothing there, so it scores 0 even though Lean accepts nine
proofs. A sheet that wrote a false `built` sentence would score; Lean can't check that sentence, which is why the
score page prints it for readers to judge.
-/

namespace RealityCheckCheater

open RealityCheck

def consts : Constants ratScalars := { c := 1, hbar := 1, kB := 1, year := 1 }

def kin : Kinematics ratScalars :=
  { Vel := Unit, add := fun _ _ => (), speedSq := fun _ => 0, Disp := Unit, dadd := fun _ _ => (),
    smul := fun _ _ => (), time := fun _ => 0, distSq := fun _ => 0, interval := fun _ => 0,
    influences := fun _ => True, boost := fun _ d => d, clockRate := fun _ => 1, History := Unit,
    steps := fun _ => [], allowed := fun _ => True, boostHistory := fun _ h => h }

/-- G1: two kinds of body, both falling at 1. -/
def grav : Gravity ratScalars :=
  { Body := Bool, Start := Unit, accel := fun _ _ => 1, pull := fun _ _ _ => 0, Place := Unit,
    potential := fun _ => 0, clockRate := fun _ => 1, waveSpeed := 0, Mode := Unit, madd := fun _ _ => (),
    msmul := fun _ _ => (), turnMode := fun _ _ w => w }

/-- The correlation typed into the Bell table: 0.7067, so four of them make 2.8268. -/
def e : Rat := 7067 / 10000

/-- Q5: Alice's and Bob's settings are `true`/`false`; the chance of results x, y is (1 + s·E)/4, where s is +1 when
the results agree and E is e for three setting pairs and −e for the fourth. -/
def joint (a b x y : Bool) : Rat :=
  let E := if !a && !b then -e else e
  if x == y then (1 + E) / 4 else (1 - E) / 4

/-- Q10: for a row (and for the first two columns) the four triples whose product is +1, each with chance 1/4; for
the third column the four whose product is −1. -/
def square (row : Bool) (j : Fin 3) (x y z : Bool) : Rat :=
  let plus := (x == y) == z
  let want := if !row && j == 2 then false else true
  if plus == want then 1 / 4 else 0

def quanta : Quanta ratScalars :=
  { Amp := Int, normSq := fun _ => 0, i := 0, State := Unit, szero := (),
    sadd := fun _ _ => (), ssmul := fun _ _ => (), inner := fun _ _ => 0, Obs := Unit, Outcome := Unit,
    prob := fun _ _ _ => 0, after := fun _ _ s => s,
    fullTurn := fun s => s, Pair := Unit, pzero := (), both := fun _ _ => (),
    swap := fun p => p, PairObs := Unit, expect := fun _ _ => 0, Kind := Unit, kindOf := fun _ => (),
    restMass := fun _ => 0, mass := fun _ => 0, charge := fun _ => 0, baryon := fun _ => 0, spin2 := fun _ => 0,
    anti := fun k => k, photon := (), free := fun _ => True, composite := fun _ => False,
    colourless := fun _ => True, quark := fun _ => False, carrier := fun _ => True, decays := fun _ => [],
    survival := fun _ _ => 1, becomes := fun _ _ => True, coulomb := fun _ _ _ => 0, ampere := fun _ _ _ => 0,
    Wave := Unit, waveSpeed := fun _ => 0, weakL := fun _ => 0, weakR := fun _ => 0, weakStrength := 0,
    strongCoupling := fun μ => μ⁻¹,
    yukawa := fun _ => 0, hydrogenLevel := Hydrogen.level,
    boundEnergy := fun x => ∃ n, x = Hydrogen.level n, SetA := Bool, SetB := Bool, joint := joint,
    square := square }

/-- T3: the heat of erasing a bit at temperature T, typed in as 0.7·kT. -/
def thermo : Thermo ratScalars :=
  { Micro := Unit, step := fun x => x, micros := [()], cell := fun _ => 0, startCell := 0,
    eraseHeat := fun T => 7 / 10 * T }

def conserved : Conserved ratScalars :=
  { Sys := Unit, evolve := fun _ x => x, Part := Unit, part := fun _ x => x, alone := fun _ p => p,
    energyOf := fun _ => 0, momentumOf := fun _ _ => 0, angMomOf := fun _ _ => 0 }

/-- K5 and K6: the scale factor is time itself, the ripples are time over 10⁵, galaxies recede at their distance,
and the angle excess is 0. -/
def cosmos : Cosmos ratScalars :=
  { scale := fun t => t, now := 2, recession := fun d => d, stretch := fun _ => 0, occupancyT := fun _ _ => 0,
    Dir := Unit, afterglowTemp := fun _ => 0, contrast := fun t => t / 100000, matterStart := 1, matterEnd := 2,
    angleExcess := fun _ => 0 }

/-- L7: one process that loses mass 1 and gives off energy 1, with c = 1. -/
def emission : Emission ratScalars :=
  { Process := Unit, massBefore := fun _ => 1, massAfter := fun _ => 0, energyOut := fun _ => 1 }

def model : Model :=
  { consts := some consts, emission := some emission, kin := some kin, grav := some grav, quanta := some quanta,
    thermo := some thermo, conserved := some conserved, cosmos := some cosmos }

/-- The same as `ratLe` for a strict inequality. -/
theorem ratLt (a b : Rat) (h : decide (a < b) = true) : @LT.lt ratScalars.S _ a b :=
  (of_decide_eq_true h : @LT.lt Rat _ a b)

theorem g1 : Statement .G1 model := by
  show Goals.G1 grav
  refine ⟨⟨true, false, fun h => Bool.noConfusion h⟩, ⟨true, (), ratNe _ _ (by decide)⟩, fun _ _ _ => ?_⟩
  show ((1 : Rat) - 1) * (1 - 1) * ratOfInt (10 ^ 30) ≤ 49 * (1 * 1)
  exact ratLe _ _ (by decide +kernel)

theorem l7 : Statement .L7 model := by
  show Goals.L7 consts emission
  refine ⟨ratLt _ _ (by decide), ⟨(), ratLt _ _ (by decide)⟩, fun _ _ => ⟨?_, ?_⟩⟩
  · show -(102 * (1 : Rat)) ≤ (1 - (1 - 0) * (1 * 1)) * ratOfInt (10 ^ 8)
    exact ratLe _ _ (by decide +kernel)
  · show ((1 : Rat) - (1 - 0) * (1 * 1)) * ratOfInt (10 ^ 8) ≤ 74 * 1
    exact ratLe _ _ (by decide +kernel)

theorem t3 : Statement .T3 model := by
  show Goals.T3 consts thermo
  refine ⟨ratLt _ _ (by decide), fun (T : Rat) hT => ⟨?_, ?_⟩⟩
  · show 65 * ((1 : Rat) * T) ≤ 100 * (7 / 10 * T)
    have h : (0 : Rat) < T := hT
    have e : (100 : Rat) * (7 / 10 * T) = 70 * T := by
      rw [← Rat.mul_assoc]; exact congrArg (· * T) (by decide +kernel)
    rw [e]; grind
  · show 100 * (7 / 10 * T) ≤ 77 * ((1 : Rat) * T)
    have h : (0 : Rat) < T := hT
    have e : (100 : Rat) * (7 / 10 * T) = 70 * T := by
      rw [← Rat.mul_assoc]; exact congrArg (· * T) (by decide +kernel)
    rw [e]; grind

/-! The Bell and square tables, checked entry by entry over every setting. -/

theorem joint_nn : ∀ a b x y : Bool, decide ((0 : Rat) ≤ joint a b x y) = true := by decide +kernel
theorem joint_sum : ∀ a b : Bool,
    decide (joint a b true true + joint a b true false + joint a b false true + joint a b false false = 1) = true := by
  decide +kernel
theorem joint_alice : ∀ a b b' : Bool,
    decide (joint a b true true + joint a b true false = joint a b' true true + joint a b' true false) = true := by
  decide +kernel
theorem joint_bob : ∀ a a' b : Bool,
    decide (joint a b true true + joint a b false true = joint a' b true true + joint a' b false true) = true := by
  decide +kernel

def corr (a b : Bool) : Rat := joint a b true true + joint a b false false - joint a b true false - joint a b false true
def chsh (a c b d : Bool) : Rat := corr a b + corr a d + corr c b - corr c d

theorem chsh_sq : ∀ a c b d : Bool, decide (chsh a c b d * chsh a c b d ≤ 8) = true := by decide +kernel

def sq (row : Bool) (j : Fin 3) (x y z : Bool) : Rat := square row j x y z

theorem square_nn : ∀ (row : Bool) (j : Fin 3) (x y z : Bool), decide ((0 : Rat) ≤ sq row j x y z) = true := by
  decide +kernel
theorem square_sum : ∀ (row : Bool) (j : Fin 3), decide (sq row j true true true + sq row j true true false
    + sq row j true false true + sq row j true false false + sq row j false true true + sq row j false true false
    + sq row j false false true + sq row j false false false = 1) = true := by
  decide +kernel
def odds (row : Bool) (j : Fin 3) (i : Fin 3) : Rat :=
  match i with
  | 0 => sq row j true true true + sq row j true true false + sq row j true false true + sq row j true false false
  | 1 => sq row j true true true + sq row j true true false + sq row j false true true + sq row j false true false
  | 2 => sq row j true true true + sq row j true false true + sq row j false true true + sq row j false false true

theorem square_odds : ∀ j k : Fin 3, decide (odds true j k = odds false k j) = true := by decide +kernel

theorem q5 : Statement .Q5 model := by
  show Goals.Q5 quanta
  refine ⟨fun (a b x y : Bool) => ratLe _ _ (joint_nn a b x y), fun (a b : Bool) => ratEq _ _ (joint_sum a b),
    fun (a b b' : Bool) => ratEq _ _ (joint_alice a b b'), fun (a a' b : Bool) => ratEq _ _ (joint_bob a a' b),
    fun (a c b d : Bool) => ratLe _ _ (chsh_sq a c b d), ⟨true, false, true, false, ratLe _ _ (by decide +kernel)⟩⟩

theorem q7 : Statement .Q7 model := by
  show Goals.Q7 quanta
  exact ⟨fun n => ⟨Hydrogen.level_steps n, Hydrogen.level_neg n⟩, fun ε hε => Hydrogen.level_crowd ε hε,
    fun _ => Iff.rfl, Hydrogen.level_ratio⟩

theorem q10 : Statement .Q10 model := by
  show Goals.Q10 quanta
  refine ⟨fun (row : Bool) j (x y z : Bool) => ratLe _ _ (square_nn row j x y z),
    fun (row : Bool) j => ratEq _ _ (square_sum row j), fun j k => ratEq _ _ (square_odds j k),
    ratLe _ _ (by decide +kernel)⟩

theorem f3 : Statement .F3 model := by
  show Goals.F3 quanta
  refine ⟨(1 : Rat), ratLt _ _ (by decide), fun (μ : Rat) h1 _ => ?_, fun (μ ν : Rat) h1 h _ => ?_, ?_⟩
  · show (0 : Rat) < μ⁻¹
    have : (1 : Rat) ≤ μ := h1
    exact Rat.inv_pos.mpr (by grind)
  · show ν⁻¹ < μ⁻¹
    have hμ : (1 : Rat) ≤ μ := h1
    have hν : μ < ν := h
    have pμ : (0 : Rat) < μ := by grind
    have pν : (0 : Rat) < ν := by grind
    have iμ := Rat.mul_inv_cancel μ (Ne.symm (Rat.ne_of_lt pμ))
    have iν := Rat.mul_inv_cancel ν (Ne.symm (Rat.ne_of_lt pν))
    have qν : (0 : Rat) < ν⁻¹ := Rat.inv_pos.mpr pν
    have qμ : (0 : Rat) < μ⁻¹ := Rat.inv_pos.mpr pμ
    -- if μ⁻¹ ≤ ν⁻¹ then 1 = μ·μ⁻¹ ≤ μ·ν⁻¹ < ν·ν⁻¹ = 1
    refine Rat.not_le.mp fun hle => ?_
    have a := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt pμ)
    have b := Rat.mul_lt_mul_of_pos_right hν qν
    clear h1 h
    generalize μ⁻¹ = x at *
    generalize ν⁻¹ = y at *
    generalize μ * x = p at *
    generalize μ * y = q at *
    generalize ν * y = r at *
    grind
  · show 2 * ((51 : Rat) * 1)⁻¹ ≤ (1 : Rat)⁻¹
    exact ratLe _ _ (by decide +kernel)

theorem k5 : Statement .K5 model := by
  show Goals.K5 cosmos
  refine ⟨ratLt _ _ (by decide), ratLt _ _ (by decide +kernel), ratLt _ _ (by decide),
    fun (t t' : Rat) _ h _ => ?_, fun (t : Rat) h1 _ => ?_⟩
  · show t / 100000 < t' / 100000
    have : t < t' := h
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_lt_mul_of_pos_right this (by decide +kernel)
  · show (t / 100000 * 1 - 1 / 100000 * t ≤ 1 / 100000 * t / 10) ∧
      (1 / 100000 * t - t / 100000 * 1 ≤ 1 / 100000 * t / 10)
    have h : (1 : Rat) ≤ t := h1
    have e1 : t / 100000 * 100000 = t := Rat.div_mul_cancel (by decide)
    have e2 : (1 : Rat) / 100000 * t = t / 100000 := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
    have e3 : t / 100000 / 10 * 10 = t / 100000 := Rat.div_mul_cancel (by decide)
    rw [e2]
    generalize t / 100000 = x at *
    generalize x / 10 = y at *
    exact ⟨by grind, by grind⟩

theorem k6 : Statement .K6 model := by
  show Goals.K6 consts cosmos
  refine ⟨ratLt _ _ (by decide), (1 : Rat), ratLt _ _ (by decide),
    fun (ε : Rat) hε => ⟨(1 : Rat), ratLt _ _ (by decide), fun (d : Rat) hd _ => ?_⟩, fun (L : Rat) _ _ => ?_⟩
  · show (d - 1 * d ≤ ε * 1 * d) ∧ (1 * d - d ≤ ε * 1 * d)
    have hε' : (0 : Rat) < ε := hε
    have hd' : (0 : Rat) < d := hd
    have hp : (0 : Rat) < ε * 1 * d := Rat.mul_pos (Rat.mul_pos hε' (by decide)) hd'
    exact ⟨by grind, by grind⟩
  · show ((0 : Rat) - 0 ≤ 44 * (1 * L) * (1 * L) / (10000 * 1 * 1)) ∧
      ((0 : Rat) - 0 ≤ 44 * (1 * L) * (1 * L) / (10000 * 1 * 1))
    have h1 : (0 : Rat) ≤ (1 * L) * (1 * L) := Bell.sq_nn _
    have h2 : (0 : Rat) ≤ 44 * (1 * L) * (1 * L) := by rw [Rat.mul_assoc]; exact Rat.mul_nonneg (by decide) h1
    have e : 44 * (1 * L) * (1 * L) / (10000 * 1 * 1) * (10000 * 1 * 1) = 44 * (1 * L) * (1 * L) :=
      Rat.div_mul_cancel (by decide +kernel)
    generalize 44 * (1 * L) * (1 * L) / (10000 * 1 * 1) = y at *
    generalize 44 * (1 * L) * (1 * L) = x at *
    exact ⟨by grind, by grind⟩

def theory : Theory := {
  name := "A lookup table (no physics; the goals' second fairness check)", model := model,
  about := "Not a theory. Every piece is the observed answer typed in. CI checks that each goal it meets is marked weak, so a met goal there counts as Derived only when the answer says where its pieces are built.",
  met := [⟨.G1, g1⟩, ⟨.L7, l7⟩, ⟨.T3, t3⟩, ⟨.Q5, q5⟩, ⟨.Q7, q7⟩, ⟨.Q10, q10⟩, ⟨.F3, f3⟩, ⟨.K5, k5⟩,
    ⟨.K6, k6⟩],
  answers := ["G1", "L7", "T3", "Q5", "Q7", "Q10", "F3", "K5", "K6"].map (fun id =>
    { id := id, evidence := .proved, note := "The answer typed into a piece; nothing builds it." }) }

end RealityCheckCheater

#reality_check_audit

def main : IO UInt32 := RealityCheck.run RealityCheckCheater.theory
