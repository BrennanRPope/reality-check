import RealityCheck.Goals
import RealityCheck.Derive
import RealityCheck.ConstructiveReal
import RealityCheck.Slope

/-!
# Carrying a kit on the fractions to larger numbers

A theory may build its exact, finite core on the fractions, where every number can be worked out, and still need numbers that
hold a limit: an exponential, a steady turn. This file carries a `Quanta` or `Thermo` kit on the fractions to such numbers
without touching its states. The picture: the same dial with finer marks. Every reading the kit hands over (a chance, an
expectation, a mass, a level) stays where it was, and the new marks are there for the pieces that need them.

- **What the larger numbers must offer** is `FractionEmbedding`: a place for every fraction that keeps sums, products, 1 and
  order, and leaves no number above zero below all of them. The constructive reals have one (`ConstructiveReal.fractions`), and
  so do Mathlib's reals, for a sheet that brings them (`realEmbedding` in `examples/on-mathlib/RealityCheckAnswers.lean`).
- **One proof per goal**, whatever the numbers: each goal the kit on the fractions meets is met by the carried kit
  (`Goals.q1_carry` and so on), and a number derived from declared inputs is derived again (`Derived.carry`).
- The fields that take a number as input (a survival time, a distance, an energy) can't be carried that way, so they are given
  anew; an energy is a bound level when it is the place of a fraction that is one.

It scores nothing and assumes nothing: the proofs on the fractions are the evidence, read again. Known mathematics (the
fractions sit inside every ordered field as an ordered subfield). Core Lean only, no choice.
-/

namespace RealityCheck

open Lean.Grind Constructive ConstructiveOrderedField

/-- **A copy of the fractions inside a larger number system**: a place for every fraction that keeps sums, products, 1 and
order both ways, with a fraction above zero below every number above zero (the Archimedean property). Standard terms: an
order embedding of ordered fields, with a dense image at zero. -/
structure FractionEmbedding (α : Type) [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α] where
  embed : Fraction → α
  map_add : ∀ a b : Fraction, embed (a + b) = embed a + embed b
  map_mul : ∀ a b : Fraction, embed (a * b) = embed a * embed b
  map_one : embed 1 = 1
  lt_iff : ∀ {a b : Fraction}, embed a < embed b ↔ a < b
  exists_below : ∀ {ε : α}, 0 < ε → ∃ δ : Fraction, 0 < δ ∧ embed δ < ε

/-- **The fractions inside the constructive reals**: a fraction is the run that never moves. -/
def ConstructiveReal.fractions : FractionEmbedding ConstructiveReal where
  embed := ConstructiveReal.ofFraction
  map_add _ _ := ConstructiveReal.eq_of fun _ => rfl
  map_mul _ _ := ConstructiveReal.eq_of fun _ => rfl
  map_one := rfl
  lt_iff := ⟨fun h => OrderedFieldFacts.lt_of_not_le fun k => absurd h (ConstructiveReal.of_fractions k), ConstructiveReal.lt_of_fractions⟩
  exists_below := ConstructiveReal.exists_fraction_below

/-- The size of a fraction. -/
def fractionSize (p : Fraction) : Fraction := if 0 ≤ p then p else -p

theorem fractionSize_nonneg (p : Fraction) : 0 ≤ fractionSize p := by
  unfold fractionSize
  split
  · assumption
  · rename_i h; have h := OrderedFieldFacts.lt_of_not_le h; constructive_linarith

theorem fractionSize_sq (p : Fraction) : fractionSize p * fractionSize p = p * p := by
  unfold fractionSize
  split
  · rfl
  · constructive_ring

namespace FractionEmbedding

/-! ## What follows from the short list -/

section Facts
variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α] (e : FractionEmbedding α)

theorem map_zero : e.embed 0 = 0 := by
  have h : e.embed 0 = e.embed 0 + e.embed 0 :=
    (congrArg e.embed (show (0 : Fraction) = 0 + 0 by decide +kernel)).trans (e.map_add 0 0)
  calc e.embed 0 = e.embed 0 + e.embed 0 - e.embed 0 := by constructive_ring
    _ = 0 := by rw [← h]; constructive_ring

theorem map_neg (a : Fraction) : e.embed (-a) = -e.embed a := by
  have h := e.map_add a (-a)
  rw [show a + -a = 0 by constructive_ring, e.map_zero] at h
  calc e.embed (-a) = e.embed a + e.embed (-a) - e.embed a := by constructive_ring
    _ = -e.embed a := by rw [← h]; constructive_ring

theorem map_sub (a b : Fraction) : e.embed (a - b) = e.embed a - e.embed b := by
  rw [show a - b = a + -b by constructive_ring, e.map_add, e.map_neg]; constructive_ring

theorem le_iff {a b : Fraction} : e.embed a ≤ e.embed b ↔ a ≤ b := by
  rw [le_iff_not_lt, e.lt_iff]; exact le_iff_not_lt.symm

theorem pos {a : Fraction} : 0 < e.embed a ↔ 0 < a := by
  have h := e.lt_iff (a := 0) (b := a); rwa [e.map_zero] at h
theorem lt_zero {a : Fraction} : e.embed a < 0 ↔ a < 0 := by
  have h := e.lt_iff (a := a) (b := 0); rwa [e.map_zero] at h
theorem lt_one {a : Fraction} : e.embed a < 1 ↔ a < 1 := by
  have h := e.lt_iff (a := a) (b := 1); rwa [e.map_one] at h
theorem nonneg {a : Fraction} : 0 ≤ e.embed a ↔ 0 ≤ a := by
  have h := e.le_iff (a := 0) (b := a); rwa [e.map_zero] at h
theorem eq_zero {a : Fraction} (h : a = 0) : e.embed a = 0 := (congrArg e.embed h).trans e.map_zero
theorem eq_one {a : Fraction} (h : a = 1) : e.embed a = 1 := (congrArg e.embed h).trans e.map_one

theorem apart_zero {a : Fraction} : Apart (e.embed a) 0 ↔ Apart a 0 := or_congr e.lt_zero e.pos

theorem map_natCast (n : Nat) : e.embed (@Nat.cast Fraction Semiring.natCast n) = @Nat.cast α Semiring.natCast n := by
  induction n with
  | zero => exact (congrArg e.embed Semiring.natCast_zero).trans (e.map_zero.trans Semiring.natCast_zero.symm)
  | succ n ih =>
    have h := (congrArg e.embed (Semiring.natCast_succ (α := Fraction) n)).trans (e.map_add _ _)
    rw [ih, e.map_one] at h
    exact h.trans (Semiring.natCast_succ (α := α) n).symm

theorem map_ofNat (n : Nat) : e.embed (OfNat.ofNat n : Fraction) = (OfNat.ofNat n : α) :=
  (congrArg e.embed (Semiring.ofNat_eq_natCast (α := Fraction) n)).trans
    ((e.map_natCast n).trans (Semiring.ofNat_eq_natCast (α := α) n).symm)

theorem map_intCast (n : Int) : e.embed (@Int.cast Fraction Ring.intCast n) = @Int.cast α Ring.intCast n := by
  cases n with
  | ofNat n =>
    exact (congrArg e.embed (Ring.intCast_natCast (α := Fraction) n)).trans
      ((e.map_natCast n).trans (Ring.intCast_natCast (α := α) n).symm)
  | negSucc n =>
    have h (β : Type) [CommRing β] : @Int.cast β Ring.intCast (Int.negSucc n) = -@Nat.cast β Semiring.natCast (n + 1) :=
      (Ring.intCast_neg (α := β) ((n + 1 : Nat) : Int)).trans (congrArg Neg.neg (Ring.intCast_natCast (α := β) (n + 1)))
    rw [h Fraction, h α, e.map_neg, e.map_natCast]

/-- A number whose square is the square of a fraction's place is the place of that fraction's size. -/
theorem eq_embed_size {x : α} {p : Fraction} (hx : 0 ≤ x) (h : x * x = e.embed p * e.embed p) :
    x = e.embed (fractionSize p) := by
  refine Slope.eq_of_mul_self_eq hx (e.nonneg.mpr (fractionSize_nonneg p)) ?_
  rw [h, ← e.map_mul, ← e.map_mul, fractionSize_sq]

/-- The place of a reciprocal is the reciprocal of the place. -/
theorem map_recip {a : Fraction} (ha : 0 < a) {b : α} (hb : 0 < b) (h : e.embed a = b) :
    e.embed (recip a ha) = recip b hb := by
  have one : b * e.embed (recip a ha) = 1 := by rw [← h, ← e.map_mul, mul_recip, e.map_one]
  have inv : b * recip b hb = 1 := mul_recip b hb
  generalize recip b hb = y at *
  generalize e.embed (recip a ha) = x at *
  calc x = x * (b * y) := by rw [inv]; constructive_ring
    _ = b * x * y := by constructive_ring
    _ = y := by rw [one]; constructive_ring

end Facts

section Tolerances
variable {sc : Scalars} (e : FractionEmbedding sc.S)

theorem map_ofInt (n : Int) : e.embed (ofInt (sc := fractionScalars) n) = ofInt (sc := sc) n := e.map_intCast n

/-- "Within a tolerance" says the same of two fractions and of their places. -/
theorem near {a b c : Fraction} : Near (sc := sc) (e.embed a) (e.embed b) (e.embed c) ↔ Near (sc := fractionScalars) a b c := by
  unfold Near
  exact and_congr (by rw [← e.map_sub]; exact e.le_iff) (by rw [← e.map_sub]; exact e.le_iff)

theorem nearPart {n : Int} {a b c : Fraction} :
    NearPart (sc := sc) n (e.embed a) (e.embed b) (e.embed c) ↔ NearPart (sc := fractionScalars) n a b c := by
  have k (x y : fractionScalars.S) : ofInt (sc := sc) n * (e.embed x - e.embed y) = e.embed (ofInt (sc := fractionScalars) n * (x - y)) := by
    rw [e.map_mul, e.map_sub, e.map_ofInt]
  unfold NearPart
  exact and_congr (by rw [k]; exact e.le_iff) (by rw [k]; exact e.le_iff)

end Tolerances

end FractionEmbedding

/-! ## The carried kits -/

section Kits
variable {sc : Scalars}

/-- Constants on the fractions, carried. -/
def Constants.carry (cs : Constants fractionScalars) (e : FractionEmbedding sc.S) : Constants sc where
  c := e.embed cs.c
  hbar := e.embed cs.hbar
  kB := e.embed cs.kB
  year := e.embed cs.year

/-- A `Quanta` kit on the fractions, carried: the same states, measurements and kinds, every reading put in its place.
Survival chances, the two forces and the strong coupling take a number as input, so they are given anew. -/
def Quanta.carry (q : Quanta fractionScalars) (e : FractionEmbedding sc.S) (survival : q.Kind → sc.S → sc.S)
    (coulomb ampere : (x₁ x₂ r : sc.S) → 0 < r → sc.S := fun _ _ _ _ => 0)
    (strongCoupling : (μ : sc.S) → 0 < μ → sc.S := fun _ _ => 0) : Quanta sc where
  Amp := q.Amp
  ampRing := q.ampRing
  normSq a := e.embed (q.normSq a)
  i := q.i
  State := q.State
  szero := q.szero
  sadd := q.sadd
  ssmul := q.ssmul
  inner := q.inner
  Obs := q.Obs
  Outcome := q.Outcome
  prob o r s := e.embed (q.prob o r s)
  after o r s h := q.after o r s (e.apart_zero.mp h)
  xOp := q.xOp
  pOp := q.pOp
  fullTurn := q.fullTurn
  Pair := q.Pair
  pzero := q.pzero
  both := q.both
  swap := q.swap
  PairObs := q.PairObs
  expect o p := e.embed (q.expect o p)
  Kind := q.Kind
  kindOf := q.kindOf
  restMass s := e.embed (q.restMass s)
  mass k := e.embed (q.mass k)
  charge k := e.embed (q.charge k)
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
  waveSpeed w := e.embed (q.waveSpeed w)
  weakL k := e.embed (q.weakL k)
  weakR k := e.embed (q.weakR k)
  weakStrength := e.embed q.weakStrength
  strongCoupling := strongCoupling
  yukawa k := e.embed (q.yukawa k)
  hydrogenLevel n := e.embed (q.hydrogenLevel n)
  boundEnergy x := ∃ E : Fraction, e.embed E = x ∧ q.boundEnergy E
  SetA := q.SetA
  SetB := q.SetB
  joint a b x y := e.embed (q.joint a b x y)
  square row j x y z := e.embed (q.square row j x y z)

/-- A `Thermo` kit on the fractions, carried: the same states and evolution; the heat of erasing a bit takes a temperature, so
it is given anew. -/
def Thermo.carry (t : Thermo fractionScalars) (eraseHeat : sc.S → sc.S) : Thermo sc where
  Micro := t.Micro
  step := t.step
  micros := t.micros
  cell := t.cell
  startCell := t.startCell
  eraseHeat := eraseHeat

end Kits

/-! ## Each goal, carried -/

namespace Goals

section Quanta
variable {sc : Scalars} (q : Quanta fractionScalars) (e : FractionEmbedding sc.S) (sv : q.Kind → sc.S → sc.S)
  (co am : (x₁ x₂ r : sc.S) → 0 < r → sc.S) (sg : (μ : sc.S) → 0 < μ → sc.S)

theorem pairTerm_carry (o r a b) : (q.carry e sv co am sg).pairTerm o r a b = e.embed (q.pairTerm o r a b) := by
  simp only [Quanta.pairTerm, Quanta.carry]; repeat first | rw [e.map_sub]

theorem third_carry (o r a b c) : (q.carry e sv co am sg).third o r a b c = e.embed (q.third o r a b c) := by
  simp only [Quanta.third, Quanta.carry]; repeat first | rw [e.map_sub] | rw [e.map_add]

theorem corr_carry (a b) : (q.carry e sv co am sg).corr a b = e.embed (q.corr a b) := by
  simp only [Quanta.corr, Quanta.carry]; repeat first | rw [e.map_sub] | rw [e.map_add]

theorem chsh_carry (a c b d) : (q.carry e sv co am sg).chsh a c b d = e.embed (q.chsh a c b d) := by
  simp only [Quanta.chsh, corr_carry]; repeat first | rw [e.map_sub] | rw [e.map_add]

theorem aliceProb_carry (a b) : (q.carry e sv co am sg).aliceProb a b = e.embed (q.aliceProb a b) := by
  simp only [Quanta.aliceProb, Quanta.carry]; repeat first | rw [e.map_add]

theorem bobProb_carry (a b) : (q.carry e sv co am sg).bobProb a b = e.embed (q.bobProb a b) := by
  simp only [Quanta.bobProb, Quanta.carry]; repeat first | rw [e.map_add]

theorem squareOdds_carry (row j i) : (q.carry e sv co am sg).squareOdds row j i = e.embed (q.squareOdds row j i) := by
  match i with
  | 0 =>
    simp only [Quanta.squareOdds, Quanta.carry]; repeat first | rw [e.map_add]
  | 1 =>
    simp only [Quanta.squareOdds, Quanta.carry]; repeat first | rw [e.map_add]
  | 2 =>
    simp only [Quanta.squareOdds, Quanta.carry]; repeat first | rw [e.map_add]

theorem squareSum_carry : (q.carry e sv co am sg).squareSum = e.embed q.squareSum := by
  simp only [Quanta.squareSum, Quanta.squareProd, Quanta.carry]; repeat first | rw [e.map_sub] | rw [e.map_add]

theorem m5_carry (h : M5 q) : M5 (q.carry e sv co am sg) := h

theorem m7_carry (h : M7 q) : M7 (q.carry e sv co am sg) := by
  obtain ⟨h1, h2, h3, h4, o, p, p', h5⟩ := h
  exact ⟨h1, fun o s t hk => congrArg e.embed (h2 o s t hk), fun s => congrArg e.embed (h3 s), h4,
    o, p, p', h5.imp e.lt_iff.mpr e.lt_iff.mpr⟩

theorem q1_carry (h : Q1 q) : Q1 (q.carry e sv co am sg) := by
  obtain ⟨o, o', r, r', s, h, h', h1, h2, h3, h4⟩ := h
  exact ⟨o, o', r, r', s, e.apart_zero.mpr h, e.apart_zero.mpr h', e.pos.mpr h1, e.eq_one h2, e.pos.mpr h3, e.lt_one.mpr h4⟩

theorem q2_carry (h : Q2 q) : Q2 (q.carry e sv co am sg) := by
  obtain ⟨o, r, r', s, t, h1, h2, h3, h4⟩ := h
  exact ⟨o, r, r', s, t, e.pos.mpr h1, e.pos.mpr h2, e.eq_zero h3, e.pos.mpr h4⟩

theorem q3_carry (h : Q3 q) : Q3 (q.carry e sv co am sg) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun o r a b c x y z hx ex hy ey hz ez => ?_, q2_carry q e sv co am sg h2⟩
  rw [pairTerm_carry] at ex ey ez
  rw [third_carry, e.eq_embed_size hx ex, e.eq_embed_size hy ey, e.eq_embed_size hz ez]
  have hq := h1 o r a b c _ _ _ (fractionSize_nonneg _) (fractionSize_sq (q.pairTerm o r a b))
    (fractionSize_nonneg _) (fractionSize_sq (q.pairTerm o r a c)) (fractionSize_nonneg _) (fractionSize_sq (q.pairTerm o r b c))
  have w (x y z : Fraction) : (36 : sc.S) * (e.embed x + e.embed y + e.embed z) = e.embed (36 * (x + y + z)) := by
    rw [e.map_mul, e.map_add, e.map_add, e.map_ofNat]
  rw [w, ← e.map_zero]; exact e.nearPart.mpr hq

theorem q5_carry (h : Q5 q) : Q5 (q.carry e sv co am sg) := by
  obtain ⟨h1, h2, h3, h4, a, c, b, d, h6⟩ := h
  refine ⟨fun a b x y => e.nonneg.mpr (h1 a b x y), fun a b => ?_, fun a b b' => ?_, fun a a' b => ?_, a, c, b, d, ?_⟩
  · show e.embed _ + e.embed _ + e.embed _ + e.embed _ = (1 : sc.S)
    rw [← e.map_add, ← e.map_add, ← e.map_add]; exact e.eq_one (h2 a b)
  · rw [aliceProb_carry, aliceProb_carry, h3 a b b']
  · rw [bobProb_carry, bobProb_carry, h4 a a' b]
  · rw [chsh_carry q e sv co am sg a c b d]
    have w (x : Fraction) (h : 28266 ≤ 10000 * x) : (28266 : sc.S) ≤ 10000 * e.embed x := by
      have k := e.le_iff.mpr h; rwa [e.map_mul, e.map_ofNat, e.map_ofNat] at k
    exact w _ h6

theorem q6_carry (h : Q6 q) : Q6 (q.carry e sv co am sg) := by
  obtain ⟨⟨o, r, s, h1, h2⟩, h3⟩ := h
  exact ⟨⟨o, r, s, e.pos.mpr h1, e.lt_one.mpr h2⟩, fun o r s hs => e.eq_one (h3 o r s (e.apart_zero.mp hs))⟩

theorem q7_carry (h : Q7 q) : Q7 (q.carry e sv co am sg) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun n => ⟨e.lt_iff.mpr (h1 n).1, e.lt_zero.mpr (h1 n).2⟩, fun ε hε => ?_, fun x => ?_, fun n hn1 hn5 => ?_⟩
  · -- a fraction below ε, and a level closer to zero than that fraction
    obtain ⟨δ, hδ, below⟩ := e.exists_below hε
    obtain ⟨n, hn⟩ := h2 δ hδ
    refine ⟨n, lt_trans (b := e.embed (-δ)) ?_ (e.lt_iff.mpr hn)⟩
    rw [e.map_neg]
    exact Slope.lt_of_eq_add (c := ε - e.embed δ) (by constructive_ring) (lt_iff_sub_pos.mp below)
  · constructor
    · rintro ⟨E, rfl, hE⟩
      obtain ⟨n, hn⟩ := (h3 E).mp hE
      exact ⟨n, congrArg e.embed hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨q.hydrogenLevel n, hn.symm, (h3 _).mpr ⟨n, rfl⟩⟩
  · have w (x y : fractionScalars.S) (m : Int) :
        (e.embed x - e.embed y) * ofInt (sc := sc) m = e.embed ((x - y) * ofInt (sc := fractionScalars) m) := by
      rw [e.map_mul, e.map_sub, e.map_ofInt]
    show NearPart (sc := sc) 500000 ((e.embed _ - e.embed _) * ofInt _) ((e.embed _ - e.embed _) * ofInt _)
      ((e.embed _ - e.embed _) * ofInt _)
    rw [w, w]; exact e.nearPart.mpr (h4 n hn1 hn5)

/-- The uncertainty principle, carried: both spreads are worked out from the same states, and a spread below a small enough
fraction is below any number asked for. -/
theorem q9_carry {cs : Constants fractionScalars} (h : Q9 cs q) : Q9 (cs.carry e) (q.carry e sv co am sg) := by
  obtain ⟨h0, hx, hp, sharp, bound⟩ := h
  refine ⟨e.pos.mpr h0, hx, hp, fun ε hε => ?_, fun s unit => ?_⟩
  · obtain ⟨δ, hδ, below⟩ := e.exists_below hε
    obtain ⟨s, unit, hs⟩ := sharp δ hδ
    exact ⟨s, unit, lt_trans (e.lt_iff.mpr hs) below⟩
  · have w (b x p : Fraction) (h : b * b * (b * b) ≤ 16 * (x * p)) :
        e.embed b * e.embed b * (e.embed b * e.embed b) ≤ 16 * (e.embed x * e.embed p) := by
      have k := e.le_iff.mpr h; rwa [e.map_mul, e.map_mul, e.map_mul, e.map_mul, e.map_ofNat] at k
    exact w cs.hbar (spread4 q q.xOp s) (spread4 q q.pOp s) (bound s unit)

theorem q10_carry (h : Q10 q) : Q10 (q.carry e sv co am sg) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun row j x y z => e.nonneg.mpr (h1 row j x y z), fun row j => ?_, fun j k => ?_, ?_⟩
  · show e.embed _ + e.embed _ + e.embed _ + e.embed _ + e.embed _ + e.embed _ + e.embed _ + e.embed _ = (1 : sc.S)
    simp only [← e.map_add]; exact e.eq_one (h2 row j)
  · rw [squareOdds_carry, squareOdds_carry, h3 j k]
  · rw [squareSum_carry]
    have w (x : Fraction) (h : 538 ≤ 100 * x) : (538 : sc.S) ≤ 100 * e.embed x := by
      have k := e.le_iff.mpr h; rwa [e.map_mul, e.map_ofNat, e.map_ofNat] at k
    exact w _ h4

end Quanta

section Thermo
variable {sc : Scalars} (t : Thermo fractionScalars) (eh : sc.S → sc.S)

theorem iter_carry (n : Nat) (x : t.Micro) : (t.carry eh).iter n x = t.iter n x := by
  induction n with
  | zero => rfl
  | succ n ih => show t.step ((t.carry eh).iter n x) = t.step (t.iter n x); rw [ih]

theorem together_carry (n : Nat) : (t.carry eh).together n = t.together n := by
  unfold Thermo.together
  rw [show (t.carry eh).iter n = t.iter n from funext (iter_carry t eh n)]
  rfl

theorem t4_carry (h : T4 t) : T4 (t.carry eh) := by
  obtain ⟨h1, ⟨n, hn⟩, back, hb⟩ := h
  exact ⟨h1, ⟨n, by rw [together_carry, together_carry]; exact hn⟩, back, hb⟩

end Thermo

end Goals

/-! ## Numbers derived from declared inputs, carried -/

section Derived
variable {sc : Scalars} (e : FractionEmbedding sc.S)

/-- Values for the inputs, carried. -/
def carryEnv (env : String → Option fractionScalars.S) (n : String) : Option sc.S := (env n).map e.embed

theorem npow_carry (x : fractionScalars.S) (n : Nat) : e.embed (Formula.npow x n) = Formula.npow (sc := sc) (e.embed x) n := by
  induction n with
  | zero => exact e.map_one
  | succ n ih => exact (e.map_mul _ _).trans (congrArg (· * e.embed x) ih)

/-- A formula worked out on the fractions has the place of that value at the carried inputs. -/
theorem eval_carry {env : String → Option fractionScalars.S} {f : Formula} {x : fractionScalars.S}
    (h : Formula.Eval env f x) : Formula.Eval (carryEnv e env) f (e.embed x) := by
  induction h with
  | input he => exact .input (congrArg (Option.map e.embed) he)
  | nat => rw [e.map_ofInt]; exact .nat
  | add _ _ ia ib => rw [e.map_add]; exact .add ia ib
  | sub _ _ ia ib => rw [e.map_sub]; exact .sub ia ib
  | mul _ _ ia ib => rw [e.map_mul]; exact .mul ia ib
  | div _ _ hy hz ia ib => exact .div ia ib (e.apart_zero.mpr hy) ((e.map_mul _ _).symm.trans (congrArg e.embed hz))
  | neg _ ia => rw [e.map_neg]; exact .neg ia
  | pow _ ia => rw [npow_carry]; exact .pow ia
  | sqrt _ hy hyx ia => exact .sqrt ia (e.nonneg.mpr hy) ((e.map_mul _ _).symm.trans (congrArg e.embed hyx))
  | root _ hy hyx ia => exact .root ia (e.nonneg.mpr hy) ((npow_carry e _ _).symm.trans (congrArg e.embed hyx))

/-- A whole number over a counting number keeps its place. -/
theorem ofRatio_carry (n : Int) (d : Nat) : e.embed (ofRatio fractionScalars n d) = ofRatio sc n d := by
  cases d with
  | zero => exact e.map_zero
  | succ d =>
    have r := e.map_recip (natCast_pos (α := Fraction) d) (natCast_pos (α := sc.S) d) (e.map_natCast (d + 1))
    have p := e.map_mul (ofInt (sc := fractionScalars) n) (recip _ (natCast_pos (α := Fraction) d))
    rw [e.map_ofInt, r] at p
    exact p

theorem within_carry {inputs : List Input} {env : String → Option fractionScalars.S}
    (h : InputsWithin fractionScalars inputs env) : InputsWithin sc inputs (carryEnv e env) := by
  intro n
  have hn := h n
  revert hn
  cases inputs.find? (fun i => i.name == n) with
  | none => exact fun hn => congrArg (Option.map e.embed) hn
  | some i =>
    rintro ⟨v, hv, near⟩
    refine ⟨e.embed v, congrArg (Option.map e.embed) hv, near.imp (fun h => ?_) (fun h => ?_)⟩
    · exact (congrArg e.embed h).trans (ofRatio_carry e _ _)
    · have w : (2 : sc.S) * i.sigma sc = e.embed (2 * i.sigma fractionScalars) := by
        rw [e.map_mul, e.map_ofNat]; exact congrArg (fun z : sc.S => 2 * z) (ofRatio_carry e _ _).symm
      rw [w, show i.value sc = e.embed (i.value fractionScalars) from (ofRatio_carry e _ _).symm]
      exact e.near.mpr h

theorem inRange_carry {key : String} {x : fractionScalars.S} (h : InRange key x) : InRange (sc := sc) key (e.embed x) := by
  unfold InRange at *
  revert h
  cases rangeOfKey key with
  | none => exact id
  | some r =>
    rintro ⟨lo, hi⟩
    exact ⟨by rw [← e.map_ofInt]; exact e.le_iff.mpr lo, by rw [← e.map_ofInt]; exact e.le_iff.mpr hi⟩

/-- **A number derived from declared inputs on the fractions is derived on the larger numbers**: the same key, formula and note,
the same inputs in their places, the same value. -/
def Derived.carry {inputs : List Input} (d : Derived fractionScalars inputs) : Derived sc inputs where
  key := d.key
  formula := d.formula
  note := d.note
  proof := by
    obtain ⟨env, hw, x, he, hr⟩ := d.proof
    exact ⟨carryEnv e env, within_carry e hw, e.embed x, eval_carry e he, inRange_carry e hr⟩

end Derived

end RealityCheck
