import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import RealityCheck.Goals
import RealityCheck.Derive
import RealityCheckCalculus.Reals

/-!
# Calculus layer: carrying a rational kit to the reals

A theory may build its exact, finite core on the fractions, where no proof needs choice, and still want the reals on top, for the pieces that
only exist as limits (an exponential, a wave). This file carries a rational `Quanta` or `Thermo` kit to the reals
without touching its states: every reading it hands over (a chance, an expectation, a mass, a level) is the same
rational, read as a real. The fields that take a number as input (a survival time, a distance, an energy) can't be
carried that way, so they are given anew.

Each goal statement the rational kit meets is then met by the carried kit (`m5_toReals` and so on), and a number
derived from declared inputs in the rationals is derived in the reals too (`derived_toReals`). Nothing here scores
anything and nothing is assumed: the rational proofs are the evidence, read again as statements about reals.
Known mathematics (the rationals sit inside the reals as an ordered subfield).
-/

namespace RealityCheck

open Goals Constructive

/-- A rational reading, read as a real. -/
noncomputable def toR (x : fractionScalars.S) : ℝ := Fraction.cast (α := ℝ) x

/-- The fractions sit inside the reals as they are: order, sums, products and quotients all carry over
(`Fraction.cast_add` and the rest, choice-free facts about any ordered field, read at ℝ). -/
theorem toR_le {a b : fractionScalars.S} : toR a ≤ toR b ↔ a ≤ b := Fraction.cast_le_iff (α := ℝ)
theorem toR_lt {a b : fractionScalars.S} : toR a < toR b ↔ a < b := Fraction.cast_lt_iff (α := ℝ)
theorem toR_natCast (n : Nat) : toR (OfNat.ofNat n : Fraction) = (n : ℝ) :=
  (Fraction.cast_ofNat (α := ℝ) n).trans (Lean.Grind.Semiring.ofNat_eq_natCast (α := ℝ) n)
@[simp, push_cast] theorem toR_zero : toR (0 : Fraction) = 0 := (toR_natCast 0).trans Nat.cast_zero

/-- A fraction apart from zero is a real apart from zero, and the other way round. -/
theorem apart_zero_toR {a : fractionScalars.S} : Apart (toR a) 0 ↔ Apart a 0 := by
  rw [← toR_zero]; exact or_congr toR_lt toR_lt

/-- A `Quanta` kit on the fractions carried to the reals: the same states, measurements and kinds, every reading cast.
Survival chances, the two forces and the strong coupling take a real number as input, so they are given anew;
an energy is a bound level when it is a rational one. -/
noncomputable def Quanta.toReals (q : Quanta fractionScalars) (survival : q.Kind → ℝ → ℝ)
    (coulomb ampere : (x₁ x₂ r : ℝ) → 0 < r → ℝ := fun _ _ _ _ => 0) (strongCoupling : (μ : ℝ) → 0 < μ → ℝ := fun _ _ => 0) :
    Quanta realScalars where
  Amp := q.Amp
  ampRing := q.ampRing
  normSq a := toR (q.normSq a)
  i := q.i
  State := q.State
  szero := q.szero
  sadd := q.sadd
  ssmul := q.ssmul
  inner := q.inner
  Obs := q.Obs
  Outcome := q.Outcome
  prob o r s := toR (q.prob o r s)
  after o r s h := q.after o r s (apart_zero_toR.mp h)
  xOp := q.xOp
  pOp := q.pOp
  fullTurn := q.fullTurn
  Pair := q.Pair
  pzero := q.pzero
  both := q.both
  swap := q.swap
  PairObs := q.PairObs
  expect o p := toR (q.expect o p)
  Kind := q.Kind
  kindOf := q.kindOf
  restMass s := toR (q.restMass s)
  mass k := toR (q.mass k)
  charge k := toR (q.charge k)
  baryon := q.baryon
  spin2 := q.spin2
  anti := q.anti
  photon := q.photon
  free := q.free
  composite := q.composite
  colourless := q.colourless
  quark := q.quark
  carrier := q.carrier
  decays := q.decays
  survival := survival
  becomes := q.becomes
  coulomb := coulomb
  ampere := ampere
  Wave := q.Wave
  waveSpeed w := toR (q.waveSpeed w)
  weakL k := toR (q.weakL k)
  weakR k := toR (q.weakR k)
  weakStrength := toR q.weakStrength
  strongCoupling := strongCoupling
  yukawa k := toR (q.yukawa k)
  hydrogenLevel n := toR (q.hydrogenLevel n)
  boundEnergy x := ∃ E : Fraction, toR E = x ∧ q.boundEnergy E
  SetA := q.SetA
  SetB := q.SetB
  joint a b x y := toR (q.joint a b x y)
  square row j x y z := toR (q.square row j x y z)

/-- A rational `Thermo` kit carried to the reals: the same states and evolution; the heat of erasing a bit takes
a temperature, so it is given anew. -/
def Thermo.toReals (t : Thermo fractionScalars) (eraseHeat : ℝ → ℝ) : Thermo realScalars where
  Micro := t.Micro
  step := t.step
  micros := t.micros
  cell := t.cell
  startCell := t.startCell
  eraseHeat := eraseHeat

section Casts

theorem toR_inj {a b : fractionScalars.S} : toR a = toR b ↔ a = b := Fraction.cast_inj (α := ℝ)

-- stated on `Fraction`, not `fractionScalars.S` (the same type), so that `simp` finds them on a sheet's own pieces
@[simp, push_cast] theorem toR_add (a b : Fraction) : toR (a + b) = toR a + toR b := Fraction.cast_add a b
@[simp, push_cast] theorem toR_sub (a b : Fraction) : toR (a - b) = toR a - toR b := Fraction.cast_sub a b
@[simp, push_cast] theorem toR_mul (a b : Fraction) : toR (a * b) = toR a * toR b := Fraction.cast_mul a b
@[simp, push_cast] theorem toR_div (a b : Fraction) : toR (a / b) = toR a / toR b := Fraction.cast_div a b
@[simp, push_cast] theorem toR_neg (a : Fraction) : toR (-a) = -toR a := Fraction.cast_neg a
theorem toR_inv (a : Fraction) : toR a⁻¹ = (toR a)⁻¹ := Fraction.cast_inv a
theorem toR_ofInt (n : Int) : toR (ofInt n) = (ofInt n : realScalars.S) := Fraction.cast_intCast (α := ℝ) n
@[simp, push_cast] theorem toR_one : toR (1 : Fraction) = 1 := (toR_natCast 1).trans Nat.cast_one
@[simp, push_cast] theorem toR_ofNat (n : Nat) [n.AtLeastTwo] : toR (no_index (OfNat.ofNat n : Fraction)) = (OfNat.ofNat n : ℝ) :=
  toR_natCast n

/-- `Near` is the same statement read in either number system. -/
theorem near_toR {a b c : fractionScalars.S} : Near (sc := realScalars) (toR a) (toR b) (toR c) ↔ Near a b c := by
  unfold Near
  show toR a - toR b ≤ toR c ∧ toR b - toR a ≤ toR c ↔ _
  rw [← toR_sub, ← toR_sub, toR_le, toR_le]

theorem nearPart_toR {n : Int} {a b c : fractionScalars.S} :
    NearPart (sc := realScalars) n (toR a) (toR b) (toR c) ↔ NearPart n a b c := by
  unfold NearPart
  show ofInt n * (toR a - toR b) ≤ toR c ∧ ofInt n * (toR b - toR a) ≤ toR c ↔ _
  rw [← toR_ofInt, ← toR_sub, ← toR_sub, ← toR_mul, ← toR_mul, toR_le, toR_le]

end Casts

section Transfer
variable (q : Quanta fractionScalars) (sv : q.Kind → ℝ → ℝ) (co am : (x₁ x₂ r : ℝ) → 0 < r → ℝ) (sg : (μ : ℝ) → 0 < μ → ℝ)

theorem pairTerm_toReals (o r a b) :
    (q.toReals sv co am sg).pairTerm o r a b = toR (q.pairTerm o r a b) := by
  simp only [Quanta.pairTerm, Quanta.toReals]; repeat first | rw [toR_sub]

theorem third_toReals (o r a b c) :
    (q.toReals sv co am sg).third o r a b c = toR (q.third o r a b c) := by
  simp only [Quanta.third, Quanta.toReals]; repeat first | rw [toR_sub] | rw [toR_add]

theorem corr_toReals (a b) : (q.toReals sv co am sg).corr a b = toR (q.corr a b) := by
  simp only [Quanta.corr, Quanta.toReals]; repeat first | rw [toR_sub] | rw [toR_add]

theorem chsh_toReals (a c b d) : (q.toReals sv co am sg).chsh a c b d = toR (q.chsh a c b d) := by
  simp only [Quanta.chsh, corr_toReals]; repeat first | rw [toR_sub] | rw [toR_add]

theorem aliceProb_toReals (a b) : (q.toReals sv co am sg).aliceProb a b = toR (q.aliceProb a b) := by
  simp only [Quanta.aliceProb, Quanta.toReals]; repeat first | rw [toR_add]

theorem bobProb_toReals (a b) : (q.toReals sv co am sg).bobProb a b = toR (q.bobProb a b) := by
  simp only [Quanta.bobProb, Quanta.toReals]; repeat first | rw [toR_add]

theorem squareOdds_toReals (row j i) :
    (q.toReals sv co am sg).squareOdds row j i = toR (q.squareOdds row j i) := by
  match i with
  | 0 =>
    simp only [Quanta.squareOdds, Quanta.toReals]; repeat first | rw [toR_add]
  | 1 =>
    simp only [Quanta.squareOdds, Quanta.toReals]; repeat first | rw [toR_add]
  | 2 =>
    simp only [Quanta.squareOdds, Quanta.toReals]; repeat first | rw [toR_add]

theorem squareSum_toReals : (q.toReals sv co am sg).squareSum = toR q.squareSum := by
  simp only [Quanta.squareSum, Quanta.squareProd, Quanta.toReals]; repeat first | rw [toR_sub] | rw [toR_add]

theorem m5_toReals (h : M5 q) : M5 (q.toReals sv co am sg) := h

theorem m7_toReals (h : M7 q) : M7 (q.toReals sv co am sg) := by
  obtain ⟨h1, h2, h3, h4, o, p, p', h5⟩ := h
  refine ⟨h1, fun o s t hk => ?_, fun s => ?_, h4, o, p, p', h5.imp toR_lt.mpr toR_lt.mpr⟩
  · exact congrArg toR (h2 o s t hk)
  · exact congrArg toR (h3 s)

theorem q1_toReals (h : Q1 q) : Q1 (q.toReals sv co am sg) := by
  obtain ⟨o, o', r, r', s, h, h', h1, h2, h3, h4⟩ := h
  refine ⟨o, o', r, r', s, apart_zero_toR.mpr h, apart_zero_toR.mpr h', ?_, ?_, ?_, ?_⟩
  · show (0 : ℝ) < toR _; rw [← toR_zero]; exact toR_lt.mpr h1
  · exact (congrArg toR h2).trans toR_one
  · show (0 : ℝ) < toR _; rw [← toR_zero]; exact toR_lt.mpr h3
  · show toR _ < 1; rw [← toR_one]; exact toR_lt.mpr h4

theorem q2_toReals (h : Q2 q) : Q2 (q.toReals sv co am sg) := by
  obtain ⟨o, r, r', s, t, h1, h2, h3, h4⟩ := h
  refine ⟨o, r, r', s, t, ?_, ?_, ?_, ?_⟩
  · show (0 : ℝ) < toR _; rw [← toR_zero]; exact toR_lt.mpr h1
  · show (0 : ℝ) < toR _; rw [← toR_zero]; exact toR_lt.mpr h2
  · exact (congrArg toR h3).trans toR_zero
  · show (0 : ℝ) < toR _; rw [← toR_zero]; exact toR_lt.mpr h4

/-- The rational size `|p|`. -/
def qabs (p : fractionScalars.S) : fractionScalars.S := if (0 : Fraction) ≤ p then p else -p

theorem qabs_nonneg (p : fractionScalars.S) : (0 : fractionScalars.S) ≤ qabs p := by
  unfold qabs; split
  · assumption
  · rename_i h
    exact (show ∀ x : Fraction, ¬ 0 ≤ x → 0 ≤ -x from fun x h => by
      have h := OrderedFieldFacts.lt_of_not_le h
      constructive_linarith) p h
theorem qabs_sq (p : fractionScalars.S) : qabs p * qabs p = p * p := by
  unfold qabs; split
  · rfl
  · exact (show ∀ x : Fraction, -x * -x = x * x from fun x => by constructive_ring) p
theorem toR_qabs (p : fractionScalars.S) : toR (qabs p) = |toR p| := by
  have h := congrArg toR (qabs_sq p)
  rw [toR_mul, toR_mul] at h
  exact (abs_eq_abs.mpr (mul_self_eq_mul_self_iff.mp h) ▸ abs_of_nonneg (by rw [← toR_zero]; exact toR_le.mpr (qabs_nonneg p))).symm

/-- A size `x ≥ 0` of a cast `P` is the cast of the rational size `|p|`. -/
theorem size_toR {x : ℝ} {p : fractionScalars.S} (hx : 0 ≤ x) (h : x * x = toR p * toR p) : x = toR (qabs p) := by
  have h2 : x ^ 2 = (toR p) ^ 2 := by rw [sq, sq]; exact h
  have := (sq_eq_sq₀ hx (abs_nonneg (toR p))).mp (by rw [h2, sq_abs])
  rw [this, toR_qabs]

theorem q3_toReals (h : Q3 q) : Q3 (q.toReals sv co am sg) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun o r a b c x y z hx ex hy ey hz ez => ?_, q2_toReals q sv co am sg h2⟩
  rw [pairTerm_toReals] at ex ey ez
  rw [third_toReals, size_toR hx ex, size_toR hy ey, size_toR hz ez]
  have hq := h1 o r a b c (qabs (q.pairTerm o r a b)) (qabs (q.pairTerm o r a c)) (qabs (q.pairTerm o r b c))
    (qabs_nonneg _) (qabs_sq _) (qabs_nonneg _) (qabs_sq _) (qabs_nonneg _) (qabs_sq _)
  have e : (36 * (toR (qabs (q.pairTerm o r a b)) + toR (qabs (q.pairTerm o r a c))
      + toR (qabs (q.pairTerm o r b c))) : ℝ)
      = toR (36 * (qabs (q.pairTerm o r a b) + qabs (q.pairTerm o r a c) + qabs (q.pairTerm o r b c))) := by
    rw [toR_mul, toR_add, toR_add, toR_ofNat]
  show NearPart (sc := realScalars) _ _ _ _
  rw [e, ← toR_zero, nearPart_toR]; exact hq

theorem q5_toReals (h : Q5 q) : Q5 (q.toReals sv co am sg) := by
  obtain ⟨h1, h2, h3, h4, a, c, b, d, h6⟩ := h
  refine ⟨fun a b x y => ?_, fun a b => ?_, fun a b b' => ?_, fun a a' b => ?_, a, c, b, d, ?_⟩
  · show (0 : ℝ) ≤ toR _; rw [← toR_zero]; exact toR_le.mpr (h1 a b x y)
  · show toR _ + toR _ + toR _ + toR _ = (1 : ℝ); rw [← toR_add, ← toR_add, ← toR_add]
    exact (congrArg toR (h2 a b)).trans toR_one
  · rw [aliceProb_toReals, aliceProb_toReals, h3 a b b']
  · rw [bobProb_toReals, bobProb_toReals, h4 a a' b]
  · rw [chsh_toReals q sv co am sg a c b d]; show (28266 : ℝ) ≤ 10000 * toR _
    rw [← toR_ofNat 28266, ← toR_ofNat 10000, ← toR_mul]; exact toR_le.mpr h6

theorem q6_toReals (h : Q6 q) : Q6 (q.toReals sv co am sg) := by
  obtain ⟨⟨o, r, s, h1, h2⟩, h3⟩ := h
  refine ⟨⟨o, r, s, ?_, ?_⟩, fun o r s hs => ?_⟩
  · show (0 : ℝ) < toR _; rw [← toR_zero]; exact toR_lt.mpr h1
  · show toR _ < 1; rw [← toR_one]; exact toR_lt.mpr h2
  · exact (congrArg toR (h3 o r s (apart_zero_toR.mp hs))).trans toR_one

theorem q7_toReals (h : Q7 q) : Q7 (q.toReals sv co am sg) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun n => ?_, fun ε hε => ?_, fun x => ?_, fun n hn1 hn5 => ?_⟩
  · obtain ⟨a, b⟩ := h1 n
    refine ⟨toR_lt.mpr a, ?_⟩
    show toR _ < 0; rw [← toR_zero]; exact toR_lt.mpr b
  · -- 1/(m + 1) is a fraction below ε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have e : toR (1 / ofInt (m + 1)) = 1 / ((m : ℝ) + 1) := by
      rw [toR_div, toR_one, toR_ofInt, ofInt_real]; push_cast; rfl
    obtain ⟨n, hn⟩ := h2 (1 / ofInt (m + 1)) (toR_lt.mp (by rw [toR_zero, e]; positivity))
    refine ⟨n, ?_⟩
    have := toR_lt.mpr hn
    rw [toR_neg, e] at this
    show -ε < toR _
    linarith
  · constructor
    · rintro ⟨E, rfl, hE⟩
      obtain ⟨n, hn⟩ := (h3 E).mp hE
      exact ⟨n, congrArg toR hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨q.hydrogenLevel n, hn.symm, (h3 _).mpr ⟨n, rfl⟩⟩
  · have := h4 n hn1 hn5
    show NearPart (sc := realScalars) 500000 ((toR _ - toR _) * ofInt _) ((toR _ - toR _) * ofInt _)
      ((toR _ - toR _) * ofInt _)
    rw [← toR_ofInt, ← toR_ofInt, ← toR_sub, ← toR_sub, ← toR_mul, ← toR_mul, nearPart_toR]
    exact this

theorem q10_toReals (h : Q10 q) : Q10 (q.toReals sv co am sg) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun row j x y z => ?_, fun row j => ?_, fun j k => ?_, ?_⟩
  · show (0 : ℝ) ≤ toR _; rw [← toR_zero]; exact toR_le.mpr (h1 row j x y z)
  · show toR _ + toR _ + toR _ + toR _ + toR _ + toR _ + toR _ + toR _ = (1 : ℝ)
    simp only [← toR_add]; rw [h2, toR_one]
  · rw [squareOdds_toReals, squareOdds_toReals, h3 j k]
  · rw [squareSum_toReals]; show (538 : ℝ) ≤ 100 * toR _
    rw [← toR_ofNat 538, ← toR_ofNat 100, ← toR_mul]; exact toR_le.mpr h4

theorem iter_toReals (t : Thermo fractionScalars) (eh : ℝ → ℝ) (n : Nat) (x : t.Micro) :
    (t.toReals eh).iter n x = t.iter n x := by
  induction n with
  | zero => rfl
  | succ n ih => show t.step ((t.toReals eh).iter n x) = t.step (t.iter n x); rw [ih]

theorem together_toReals (t : Thermo fractionScalars) (eh : ℝ → ℝ) (n : Nat) :
    (t.toReals eh).together n = t.together n := by
  unfold Thermo.together
  rw [show (t.toReals eh).iter n = t.iter n from funext (iter_toReals t eh n)]
  rfl

theorem t4_toReals (t : Thermo fractionScalars) (eh : ℝ → ℝ) (h : T4 t) : T4 (t.toReals eh) := by
  obtain ⟨h1, ⟨n, hn⟩, back, hb⟩ := h
  exact ⟨h1, ⟨n, by rw [together_toReals, together_toReals]; exact hn⟩, back, hb⟩

end Transfer

section Derived

/-- An environment of rational values, read as reals. -/
noncomputable def envToR (env : String → Option fractionScalars.S) (n : String) : Option realScalars.S := (env n).map toR

theorem npow_toR (x : fractionScalars.S) (n : Nat) :
    toR (Formula.npow x n) = Formula.npow (sc := realScalars) (toR x) n := by
  induction n with
  | zero => exact toR_one
  | succ n ih => show toR (Formula.npow x n * x) = Formula.npow (sc := realScalars) (toR x) n * toR x; rw [toR_mul, ih]

/-- A formula's rational value is its value in the reals, at the same inputs read as reals. -/
theorem eval_toR {env : String → Option fractionScalars.S} {f : Formula} {x : fractionScalars.S}
    (h : Formula.Eval env f x) : Formula.Eval (envToR env) f (toR x) := by
  induction h with
  | input he => exact .input (by simp [envToR, he])
  | nat => rw [toR_ofInt]; exact .nat
  | add _ _ ia ib => rw [toR_add]; exact .add ia ib
  | sub _ _ ia ib => rw [toR_sub]; exact .sub ia ib
  | mul _ _ ia ib => rw [toR_mul]; exact .mul ia ib
  | div _ _ hy hz ia ib => exact .div ia ib (apart_zero_toR.mpr hy) (by rw [← toR_mul, hz])
  | neg _ ia => rw [toR_neg]; exact .neg ia
  | pow _ ia => rw [npow_toR]; exact .pow ia
  | sqrt _ hy hyx ia =>
    refine .sqrt ia ?_ (by rw [← toR_mul, hyx])
    show (0 : ℝ) ≤ toR _; rw [← toR_zero]; exact toR_le.mpr hy
  | root _ hy hyx ia =>
    refine .root ia ?_ (by rw [← npow_toR, hyx])
    show (0 : ℝ) ≤ toR _; rw [← toR_zero]; exact toR_le.mpr hy

/-- A whole number over a counting number is the same number read in the reals. -/
theorem ofRatio_toR (n : Int) (d : Nat) : toR (ofRatio fractionScalars n d) = ofRatio realScalars n d := by
  cases d with
  | zero => exact toR_zero
  | succ d =>
    show toR ((ofInt n : fractionScalars.S) * ((d + 1 : Nat) : Fraction)⁻¹ : Fraction)
      = (ofInt n : realScalars.S) * ((d + 1 : Nat) : ℝ)⁻¹
    rw [toR_mul, toR_ofInt, toR_inv]
    congr 2
    exact Fraction.cast_natCast (α := ℝ) (d + 1)

theorem value_toR (i : Input) : toR (i.value fractionScalars) = i.value realScalars :=
  ofRatio_toR _ _

theorem sigma_toR (i : Input) : toR (i.sigma fractionScalars) = i.sigma realScalars :=
  ofRatio_toR _ _

theorem within_toR {inputs : List Input} {env : String → Option fractionScalars.S}
    (h : InputsWithin fractionScalars inputs env) : InputsWithin realScalars inputs (envToR env) := by
  intro n
  have hn := h n
  revert hn
  cases inputs.find? (fun i => i.name == n) with
  | none => intro hn; simp [envToR, hn]
  | some i =>
    rintro ⟨v, hv, hv'⟩
    refine ⟨toR v, by simp [envToR, hv], ?_⟩
    rcases hv' with e | e
    · left; rw [e, value_toR]
    · right
      rw [← value_toR, ← sigma_toR, show (2 : ℝ) * toR (i.sigma fractionScalars) = toR (2 * i.sigma fractionScalars) by
        rw [toR_mul, toR_ofNat], near_toR]
      exact e

theorem inRange_toR {key : String} {x : fractionScalars.S} (h : InRange key x) : InRange (sc := realScalars) key (toR x) := by
  unfold InRange at *
  revert h
  cases rangeOfKey key with
  | none => exact id
  | some r =>
    rintro ⟨lo, hi⟩
    exact ⟨by rw [← toR_ofInt]; exact toR_le.mpr lo, by rw [← toR_ofInt]; exact toR_le.mpr hi⟩

/-- A number derived from declared inputs in the rationals is derived in the reals: the same formula, the same
inputs read as reals, the same value. -/
theorem derived_toReals {inputs : List Input} {key : String} {formula : Formula}
    (h : ∃ env, InputsWithin fractionScalars inputs env ∧ ∃ x : fractionScalars.S, Formula.Eval env formula x ∧ InRange key x) :
    ∃ env, InputsWithin realScalars inputs env ∧ ∃ x : realScalars.S, Formula.Eval env formula x ∧ InRange key x := by
  obtain ⟨env, hw, x, he, hr⟩ := h
  exact ⟨envToR env, within_toR hw, toR x, eval_toR he, inRange_toR hr⟩

/-- A derived number carried to the reals: the same key, formula and note. -/
def Derived.toReals {inputs : List Input} (d : Derived fractionScalars inputs) : Derived realScalars inputs :=
  { key := d.key, formula := d.formula, note := d.note, proof := derived_toReals d.proof }

end Derived

end RealityCheck
