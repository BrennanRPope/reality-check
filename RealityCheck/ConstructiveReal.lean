import RealityCheck.Model

/-!
# Constructive real numbers, as a theory's numbers

A number here is a run of fractions that settles down: from some step on, any two of them differ by as little as you
like. Two runs are the same number when they settle on each other. Nothing says which step "some step" is except the
proof that comes with the run, nothing decides whether a number is zero, and no proof uses choice, so Mathlib's reals,
which also start from such runs, are a different thing from the first inverse on.

What the file shows is that the goals can be met with such numbers: `constructiveRealScalars` is a `Scalars`. Everything
is done step by step on the fractions: sums and products are taken run by run, so the ring laws are the fractions' own;
a < b means that from some step on there is a fixed gap; and a number with a gap above zero has the reciprocal run.

`ConstructiveReal.ofFamily` turns a rule on fractions into a function on these numbers, given that the rule settles down
evenly on every stretch. That is how an exponential or a root gets in.

Known mathematics: Cantor's reals (1872), read constructively as in Bishop's *Foundations of constructive analysis*
(1967) and Bridges's axioms; Mathlib's `Real` is the same quotient, made a field with choice. The case for holding the
reals to this standard, and the first such numbers a sheet was checked on, are Root Composition's (its own are nested
intervals of fractions); this file is written afresh. Core Lean only.
-/

namespace RealityCheck

open Lean.Grind Constructive OrderedFieldFacts

/-- A run of fractions that settles down: from some step on, no two of them differ by more than ε. -/
structure SettlingRun where
  at_ : Nat → Fraction
  settles : ∀ ε : Fraction, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → at_ m - at_ n ≤ ε

namespace SettlingRun

/-- Two runs settle on each other. -/
def Same (x y : SettlingRun) : Prop :=
  ∀ ε : Fraction, 0 < ε → ∃ N, ∀ n, N ≤ n → x.at_ n - y.at_ n ≤ ε ∧ y.at_ n - x.at_ n ≤ ε

/-- One run stays below another by a fixed gap, from some step on. -/
def Lt (x y : SettlingRun) : Prop := ∃ ε : Fraction, 0 < ε ∧ ∃ N, ∀ n, N ≤ n → x.at_ n + ε ≤ y.at_ n

theorem half_pos {ε : Fraction} (h : 0 < ε) : 0 < ε * (1 / 2) := mul_pos h (by decide +kernel)
theorem half_add (ε : Fraction) : ε * (1 / 2) + ε * (1 / 2) = ε := by
  have : (1 : Fraction) / 2 + 1 / 2 = 1 := by decide +kernel
  calc _ = ε * (1 / 2 + 1 / 2) := by constructive_ring
    _ = ε := by rw [this]; constructive_ring

theorem same_of_eq {x y : SettlingRun} (h : ∀ n, x.at_ n = y.at_ n) : Same x y := by
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  have := h n; constructor <;> constructive_linarith

theorem same_symm {x y : SettlingRun} (h : Same x y) : Same y x := fun ε hε =>
  let ⟨N, hN⟩ := h ε hε; ⟨N, fun n hn => ⟨(hN n hn).2, (hN n hn).1⟩⟩

theorem same_trans {x y z : SettlingRun} (h : Same x y) (k : Same y z) : Same x z := by
  intro ε hε
  obtain ⟨N, hN⟩ := h _ (half_pos hε); obtain ⟨M, hM⟩ := k _ (half_pos hε)
  refine ⟨max N M, fun n hn => ?_⟩
  have a := hN n (Nat.le_trans (Nat.le_max_left _ _) hn); have b := hM n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have e := half_add ε
  generalize ε * (1 / 2) = h at *
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  constructor <;> constructive_linarith

theorem lt_congr {x x' y y' : SettlingRun} (hx : Same x x') (hy : Same y y') (h : Lt x y) : Lt x' y' := by
  obtain ⟨ε, hε, N, hN⟩ := h
  -- a quarter of the gap for each change of run leaves half of it
  have h4 := half_pos (half_pos hε)
  obtain ⟨A, hA⟩ := hx _ h4; obtain ⟨B, hB⟩ := hy _ h4
  refine ⟨ε * (1 / 2), half_pos hε, max N (max A B), fun n hn => ?_⟩
  have a := (hA n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)).2
  have b := (hB n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)).1
  have c := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have e := half_add ε; have e' := half_add (ε * (1 / 2))
  generalize ε * (1 / 2) * (1 / 2) = q at *; generalize ε * (1 / 2) = h at *
  constructive_linarith

/-- A run never leaves some stretch around zero. -/
theorem bounded (x : SettlingRun) : ∃ B : Fraction, 0 < B ∧ ∀ n, x.at_ n ≤ B ∧ -B ≤ x.at_ n := by
  -- the first N fractions are bounded one by one, the rest by being within 1 of the N-th
  have first : ∀ N, ∃ B : Fraction, 0 < B ∧ ∀ n, n ≤ N → x.at_ n ≤ B ∧ -B ≤ x.at_ n := by
    have one : ∀ q : Fraction, ∃ B : Fraction, 0 < B ∧ q ≤ B ∧ -B ≤ q := fun q => by
      rcases le_total (a := (0 : Fraction)) (b := q) with h | h
      · exact ⟨q + 1, by constructive_linarith, by constructive_linarith, by constructive_linarith⟩
      · exact ⟨-q + 1, by constructive_linarith, by constructive_linarith, by constructive_linarith⟩
    intro N
    induction N with
    | zero =>
      obtain ⟨B, h0, h1, h2⟩ := one (x.at_ 0)
      exact ⟨B, h0, fun n hn => by rw [Nat.le_zero.mp hn]; exact ⟨h1, h2⟩⟩
    | succ N ih =>
      obtain ⟨B, h0, h1⟩ := ih; obtain ⟨C, k0, k1, k2⟩ := one (x.at_ (N + 1))
      refine ⟨B + C, by constructive_linarith, fun n hn => ?_⟩
      rcases Nat.lt_or_eq_of_le hn with h | h
      · have := h1 n (Nat.le_of_lt_succ h); obtain ⟨a, b⟩ := this; constructor <;> constructive_linarith
      · rw [h]; constructor <;> constructive_linarith
  obtain ⟨N, hN⟩ := x.settles 1 zero_lt_one
  obtain ⟨B, h0, h1⟩ := first N
  refine ⟨B + 1, by constructive_linarith, fun n => ?_⟩
  if hn : n ≤ N then
    obtain ⟨a, b⟩ := h1 n hn; constructor <;> constructive_linarith
  else
    have hn := Nat.le_of_not_le hn
    obtain ⟨a, b⟩ := h1 N (Nat.le_refl N)
    have c := hN n N hn (Nat.le_refl N); have d := hN N n (Nat.le_refl N) hn
    constructor <;> constructive_linarith

def add (x y : SettlingRun) : SettlingRun where
  at_ n := x.at_ n + y.at_ n
  settles ε hε := by
    obtain ⟨N, hN⟩ := x.settles _ (half_pos hε); obtain ⟨M, hM⟩ := y.settles _ (half_pos hε)
    refine ⟨max N M, fun m n hm hn => ?_⟩
    have a := hN m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have b := hM m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have e := half_add ε
    generalize ε * (1 / 2) = h at *; constructive_linarith

def neg (x : SettlingRun) : SettlingRun where
  at_ n := -x.at_ n
  settles ε hε := by
    obtain ⟨N, hN⟩ := x.settles ε hε
    exact ⟨N, fun m n hm hn => by have := hN n m hn hm; constructive_linarith⟩

/-- How far a product moves when each part does: |ab − cd| is at most B·(|a − c| + |b − d|) for |a|, |d| at most B. -/
theorem mul_sub_mul_le {a b c d B e : Fraction} (ha : a ≤ B ∧ -B ≤ a) (hd : d ≤ B ∧ -B ≤ d)
    (h1 : a - c ≤ e ∧ c - a ≤ e) (h2 : b - d ≤ e ∧ d - b ≤ e) : a * b - c * d ≤ B * e + B * e := by
  have p1 := mul_nonneg (sub_nonneg_of_le ha.1) (sub_nonneg_of_le h2.2)
  have p2 := mul_nonneg (show 0 ≤ a + B by constructive_linarith) (sub_nonneg_of_le h2.1)
  have q1 := mul_nonneg (sub_nonneg_of_le hd.1) (sub_nonneg_of_le h1.2)
  have q2 := mul_nonneg (show 0 ≤ d + B by constructive_linarith) (sub_nonneg_of_le h1.1)
  -- a·(b − d) ≤ B·e and (a − c)·d ≤ B·e, each twice the average of two products of nonnegative numbers
  have s : (B - a) * (e - (d - b)) + (a + B) * (e - (b - d)) = 2 * (B * e) - 2 * (a * (b - d)) := by constructive_ring
  have t : (B - d) * (e - (c - a)) + (d + B) * (e - (a - c)) = 2 * (B * e) - 2 * ((a - c) * d) := by constructive_ring
  have r : a * b - c * d = a * (b - d) + (a - c) * d := by constructive_ring
  rw [r]
  generalize (B - a) * (e - (d - b)) = P1 at *; generalize (a + B) * (e - (b - d)) = P2 at *
  generalize (B - d) * (e - (c - a)) = Q1 at *; generalize (d + B) * (e - (a - c)) = Q2 at *
  generalize a * (b - d) = X at *; generalize (a - c) * d = Y at *; generalize B * e = Z at *
  constructive_linarith

/-- For a bound B and a tolerance ε, a step e with 2·B·e = ε. -/
theorem split_tolerance {B ε : Fraction} (hB : 0 < B) (hε : 0 < ε) : ∃ e, 0 < e ∧ B * e + B * e = ε := by
  refine ⟨ε * (1 / 2) * B⁻¹, mul_pos (half_pos hε) (inv_pos_of_pos hB), ?_⟩
  have i := mul_inv_cancel B (ne_of_gt hB)
  calc _ = (ε * (1 / 2) + ε * (1 / 2)) * (B * B⁻¹) := by constructive_ring
    _ = ε := by rw [i, half_add]; constructive_ring

/-- One bound for two runs. -/
theorem bounded_two (x y : SettlingRun) : ∃ B : Fraction, 0 < B ∧ (∀ n, x.at_ n ≤ B ∧ -B ≤ x.at_ n) ∧
    ∀ n, y.at_ n ≤ B ∧ -B ≤ y.at_ n := by
  obtain ⟨B, h0, h1⟩ := x.bounded; obtain ⟨C, k0, k1⟩ := y.bounded
  refine ⟨B + C, by constructive_linarith, fun n => ?_, fun n => ?_⟩
  · obtain ⟨a, b⟩ := h1 n; constructor <;> constructive_linarith
  · obtain ⟨a, b⟩ := k1 n; constructor <;> constructive_linarith

def mul (x y : SettlingRun) : SettlingRun where
  at_ n := x.at_ n * y.at_ n
  settles ε hε := by
    obtain ⟨B, hB, bx, by_⟩ := bounded_two x y
    obtain ⟨e, he, hBe⟩ := split_tolerance hB hε
    obtain ⟨N, hN⟩ := x.settles e he; obtain ⟨M, hM⟩ := y.settles e he
    refine ⟨max N M, fun m n hm hn => ?_⟩
    have a1 := Nat.le_trans (Nat.le_max_left N M) hm; have a2 := Nat.le_trans (Nat.le_max_left N M) hn
    have b1 := Nat.le_trans (Nat.le_max_right N M) hm; have b2 := Nat.le_trans (Nat.le_max_right N M) hn
    rw [← hBe]
    exact mul_sub_mul_le (bx m) (by_ n) ⟨hN m n a1 a2, hN n m a2 a1⟩ ⟨hM m n b1 b2, hM n m b2 b1⟩

theorem add_congr {x x' y y' : SettlingRun} (hx : Same x x') (hy : Same y y') : Same (add x y) (add x' y') := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx _ (half_pos hε); obtain ⟨M, hM⟩ := hy _ (half_pos hε)
  refine ⟨max N M, fun n hn => ?_⟩
  obtain ⟨a1, a2⟩ := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  obtain ⟨b1, b2⟩ := hM n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have e := half_add ε
  show x.at_ n + y.at_ n - (x'.at_ n + y'.at_ n) ≤ ε ∧ x'.at_ n + y'.at_ n - (x.at_ n + y.at_ n) ≤ ε
  generalize ε * (1 / 2) = h at *
  constructor <;> constructive_linarith

theorem neg_congr {x x' : SettlingRun} (hx : Same x x') : Same (neg x) (neg x') := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a1, a2⟩ := hN n hn
  show -x.at_ n - -x'.at_ n ≤ ε ∧ -x'.at_ n - -x.at_ n ≤ ε
  constructor <;> constructive_linarith

theorem mul_congr {x x' y y' : SettlingRun} (hx : Same x x') (hy : Same y y') : Same (mul x y) (mul x' y') := by
  intro ε hε
  obtain ⟨B, hB, b1, b2⟩ := bounded_two x y
  obtain ⟨C, hC, c1, c2⟩ := bounded_two x' y'
  obtain ⟨e, he, hBe⟩ := split_tolerance (show 0 < B + C by constructive_linarith) hε
  obtain ⟨N, hN⟩ := hx e he; obtain ⟨M, hM⟩ := hy e he
  refine ⟨max N M, fun n hn => ?_⟩
  have a := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have b := hM n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have up : ∀ {q K L : Fraction}, 0 < L → q ≤ K ∧ -K ≤ q → q ≤ K + L ∧ -(K + L) ≤ q := fun hL h => by
    obtain ⟨h1, h2⟩ := h; constructor <;> constructive_linarith
  have up' : ∀ {q K L : Fraction}, 0 < K → q ≤ L ∧ -L ≤ q → q ≤ K + L ∧ -(K + L) ≤ q := fun hL h => by
    obtain ⟨h1, h2⟩ := h; constructor <;> constructive_linarith
  rw [← hBe]
  exact ⟨mul_sub_mul_le (up hC (b1 n)) (up' hB (c2 n)) a b,
    mul_sub_mul_le (up' hB (c1 n)) (up hC (b2 n)) ⟨a.2, a.1⟩ ⟨b.2, b.1⟩⟩

/-- A fraction, as the run that stays put. -/
def const (q : Fraction) : SettlingRun where
  at_ _ := q
  settles ε hε := ⟨0, fun _ _ _ _ => by constructive_linarith⟩

/-- How far a reciprocal moves: for a and b at least δ > 0, 1/a − 1/b is at most (b − a)/δ². -/
theorem inv_sub_inv_le {a b δ e : Fraction} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) (he : 0 ≤ e) (h : b - a ≤ δ * δ * e) :
    a⁻¹ - b⁻¹ ≤ e := by
  have pa := lt_of_lt_of_le hδ ha; have pb := lt_of_lt_of_le hδ hb
  have ia := mul_inv_cancel a (ne_of_gt pa); have ib := mul_inv_cancel b (ne_of_gt pb)
  have pab := mul_pos pa pb
  have low : δ * δ * e ≤ a * b * e :=
    mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hb (le_of_lt hδ))
      (mul_le_mul_of_nonneg_right ha (le_of_lt pb))) he
  have k : (a⁻¹ - b⁻¹) * (a * b) ≤ e * (a * b) := by
    have : (a⁻¹ - b⁻¹) * (a * b) = b * (a * a⁻¹) - a * (b * b⁻¹) := by constructive_ring
    rw [this, ia, ib, mul_one, mul_one, mul_comm e]; exact le_trans h low
  exact le_of_mul_le_mul_right k pab

theorem lt_const_zero {x : SettlingRun} (h : Lt (const 0) x) : ∃ δ : Fraction, 0 < δ ∧ ∃ N, ∀ n, N ≤ n → δ ≤ x.at_ n := by
  obtain ⟨δ, h0, N, hN⟩ := h
  exact ⟨δ, h0, N, fun n hn => by have := hN n hn; rwa [show (const 0).at_ n + δ = δ from zero_add δ] at this⟩

/-- The reciprocal of a run with a gap above zero: the reciprocals, one by one. -/
def recip (x : SettlingRun) (h : Lt (const 0) x) : SettlingRun where
  at_ n := (x.at_ n)⁻¹
  settles ε hε := by
    obtain ⟨δ, hδ, N, hN⟩ := lt_const_zero h
    obtain ⟨M, hM⟩ := x.settles (δ * δ * ε) (mul_pos (mul_pos hδ hδ) hε)
    refine ⟨max N M, fun m n hm hn => ?_⟩
    exact inv_sub_inv_le hδ (hN m (Nat.le_trans (Nat.le_max_left _ _) hm)) (hN n (Nat.le_trans (Nat.le_max_left _ _) hn))
      (le_of_lt hε) (hM n m (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hm))

theorem recip_congr {x y : SettlingRun} (hxy : Same x y) (hx : Lt (const 0) x) (hy : Lt (const 0) y) :
    Same (recip x hx) (recip y hy) := by
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := lt_const_zero hx; obtain ⟨δ', hδ', N', hN'⟩ := lt_const_zero hy
  -- the smaller of the two gaps serves both
  obtain ⟨d, hd, d1, d2⟩ : ∃ d : Fraction, 0 < d ∧ d ≤ δ ∧ d ≤ δ' := by
    rcases le_total (a := δ) (b := δ') with h | h
    · exact ⟨δ, hδ, le_refl, h⟩
    · exact ⟨δ', hδ', h, le_refl⟩
  obtain ⟨M, hM⟩ := hxy (d * d * ε) (mul_pos (mul_pos hd hd) hε)
  refine ⟨max M (max N N'), fun n hn => ?_⟩
  have a := le_trans d1 (hN n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn))
  have b := le_trans d2 (hN' n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn))
  have c := hM n (Nat.le_trans (Nat.le_max_left _ _) hn)
  exact ⟨inv_sub_inv_le hd a b (le_of_lt hε) c.2, inv_sub_inv_le hd b a (le_of_lt hε) c.1⟩

def setoid : Setoid SettlingRun := ⟨Same, fun _ => same_of_eq fun _ => rfl, same_symm, same_trans⟩

end SettlingRun

open SettlingRun

/-- **A constructive real number**: a run of fractions that settles down, up to runs that settle on each other. -/
def ConstructiveReal : Type := Quotient (SettlingRun.setoid)

namespace ConstructiveReal

/-- The number a run settles on. -/
def mk (x : SettlingRun) : ConstructiveReal := Quotient.mk _ x

theorem sound {x y : SettlingRun} (h : Same x y) : mk x = mk y := Quotient.sound h
theorem eq_of {x y : SettlingRun} (h : ∀ n, x.at_ n = y.at_ n) : mk x = mk y := sound (same_of_eq h)
theorem ind {P : ConstructiveReal → Prop} (h : ∀ x, P (mk x)) (a : ConstructiveReal) : P a := Quotient.ind h a

/-- A fraction as a constructive real. -/
def ofFraction (q : Fraction) : ConstructiveReal := mk (const q)

instance : Add ConstructiveReal := ⟨Quotient.lift₂ (fun x y => mk (add x y)) fun _ _ _ _ h k => sound (add_congr h k)⟩
instance : Neg ConstructiveReal := ⟨Quotient.lift (fun x => mk (neg x)) fun _ _ h => sound (neg_congr h)⟩
instance : Mul ConstructiveReal := ⟨Quotient.lift₂ (fun x y => mk (mul x y)) fun _ _ _ _ h k => sound (mul_congr h k)⟩
instance : Sub ConstructiveReal := ⟨fun a b => a + -b⟩
instance : NatCast ConstructiveReal := ⟨fun n => ofFraction n⟩
instance : IntCast ConstructiveReal := ⟨fun i => ofFraction i⟩
/-- High priority, for the reason `Fraction`'s has it: next to Mathlib a sheet's numerals stay these. -/
instance (priority := high) (n : Nat) : OfNat ConstructiveReal n := ⟨ofFraction (OfNat.ofNat n)⟩
def pow (a : ConstructiveReal) : Nat → ConstructiveReal
  | 0 => 1
  | n + 1 => pow a n * a
instance : HPow ConstructiveReal Nat ConstructiveReal := ⟨pow⟩
instance : SMul Nat ConstructiveReal := ⟨fun n a => (n : ConstructiveReal) * a⟩
instance : SMul Int ConstructiveReal := ⟨fun i a => (i : ConstructiveReal) * a⟩

/-- a < b: from some step on, a's fractions stay below b's by a fixed gap. -/
instance : LT ConstructiveReal := ⟨Quotient.lift₂ Lt fun _ _ _ _ h k =>
  propext ⟨lt_congr h k, lt_congr (same_symm h) (same_symm k)⟩⟩
/-- a ≤ b: b is not below a. -/
instance : LE ConstructiveReal := ⟨fun a b => ¬ b < a⟩

/-- **The ring laws are the fractions' own**, step by step. -/
instance commRing : CommRing ConstructiveReal where
  add_zero a := by induction a using ind; exact eq_of fun _ => OrderedFieldFacts.add_zero _
  add_comm a b := by induction a using ind; induction b using ind; exact eq_of fun _ => OrderedFieldFacts.add_comm _ _
  add_assoc a b c := by
    induction a using ind; induction b using ind; induction c using ind; exact eq_of fun _ => Semiring.add_assoc _ _ _
  mul_assoc a b c := by
    induction a using ind; induction b using ind; induction c using ind; exact eq_of fun _ => OrderedFieldFacts.mul_assoc _ _ _
  mul_one a := by induction a using ind; exact eq_of fun _ => OrderedFieldFacts.mul_one _
  one_mul a := by induction a using ind; exact eq_of fun _ => OrderedFieldFacts.one_mul _
  right_distrib a b c := by
    induction a using ind; induction b using ind; induction c using ind; exact eq_of fun _ => OrderedFieldFacts.add_mul _ _ _
  mul_zero a := by induction a using ind; exact eq_of fun _ => OrderedFieldFacts.mul_zero _
  mul_comm a b := by induction a using ind; induction b using ind; exact eq_of fun _ => OrderedFieldFacts.mul_comm _ _
  left_distrib a b c := by
    induction a using ind; induction b using ind; induction c using ind; exact eq_of fun _ => OrderedFieldFacts.mul_add _ _ _
  zero_mul a := by induction a using ind; exact eq_of fun _ => OrderedFieldFacts.zero_mul _
  neg_add_cancel a := by induction a using ind; exact eq_of fun _ => Ring.neg_add_cancel _
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  sub_eq_add_neg _ _ := rfl
  ofNat_succ n := eq_of fun _ => Semiring.ofNat_succ n
  ofNat_eq_natCast _ := rfl
  neg_zsmul i a := by
    induction a using ind with | h x =>
    refine eq_of fun n => ?_
    show ((-i : Int) : Fraction) * x.at_ n = -((i : Fraction) * x.at_ n)
    rw [Fraction.intCast_neg]; constructive_ring
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg i := eq_of fun _ => Ring.intCast_neg i

/-! ## Order -/

/-- Fractions that stay at or below another run's from some step on give a number at most the other. -/
theorem mk_le_mk {x y : SettlingRun} (h : ∃ N, ∀ n, N ≤ n → x.at_ n ≤ y.at_ n) : mk x ≤ mk y := by
  rintro ⟨ε, hε, M, hM⟩
  obtain ⟨N, hN⟩ := h
  have a := hN _ (Nat.le_max_left N M); have b := hM _ (Nat.le_max_right N M)
  exact lt_irrefl (0 : Fraction) (by constructive_linarith)

/-- Fractions keep their order as constructive reals. -/
theorem of_fractions {p q : Fraction} (h : p ≤ q) : ofFraction p ≤ ofFraction q := mk_le_mk ⟨0, fun _ _ => h⟩
theorem lt_of_fractions {p q : Fraction} (h : p < q) : ofFraction p < ofFraction q := ⟨q - p, sub_pos_of_lt h,
  0, fun _ _ => by show p + (q - p) ≤ q; constructive_linarith⟩

/-- Below every constructive real above zero there is a fraction above zero: half of the gap that shows it. -/
theorem exists_fraction_below {a : ConstructiveReal} (h : 0 < a) : ∃ δ : Fraction, 0 < δ ∧ ofFraction δ < a := by
  induction a using ind with | h x =>
  obtain ⟨δ, hδ, N, hN⟩ := lt_const_zero (x := x) h
  refine ⟨δ * (1 / 2), half_pos hδ, δ * (1 / 2), half_pos hδ, N, fun n hn => ?_⟩
  show δ * (1 / 2) + δ * (1 / 2) ≤ x.at_ n
  rw [half_add]; exact hN n hn

/-- Above every constructive real there is a whole number: its fractions stay below some fraction. -/
theorem exists_whole_above (a : ConstructiveReal) : ∃ N : Nat, a ≤ @Nat.cast ConstructiveReal Semiring.natCast N := by
  induction a using ind with | h x =>
  obtain ⟨B, _, hB⟩ := bounded x
  obtain ⟨N, hN⟩ := WholeNumbersUnbounded.exists_nat_ge B
  exact ⟨N, mk_le_mk (x := x) (y := const N) ⟨0, fun n _ => le_trans (hB n).1 hN⟩⟩

/-- Carrying a function of "0 < a" along an equation only moves its input. -/
theorem carry_apply {a b : ConstructiveReal} (e : a = b) (f : 0 < a → ConstructiveReal) (k : 0 < b) :
    @Eq.ndrec ConstructiveReal a (fun c => 0 < c → ConstructiveReal) f b e k = f (e ▸ k) := by
  subst e; rfl

/-- The reciprocal of a number above zero: it takes the gap, not a decision. -/
def reciprocal (a : ConstructiveReal) : 0 < a → ConstructiveReal :=
  @Quotient.rec SettlingRun SettlingRun.setoid (fun a => @LT.lt ConstructiveReal _ 0 a → ConstructiveReal)
    (fun x h => mk (recip x h))
    (fun _ _ h => funext fun k => (carry_apply (sound h) _ k).trans (sound (recip_congr h _ k))) a

theorem reciprocal_mk (x : SettlingRun) (h : 0 < mk x) : reciprocal (mk x) h = mk (recip x h) := rfl

/-- **The constructive reals are a constructive ordered field**, so any goal can be asked of them. -/
instance order : ConstructiveOrderedField ConstructiveReal where
  lt_asymm {a b} := by
    induction a using ind; induction b using ind
    rintro ⟨ε, hε, N, hN⟩ ⟨δ, hδ, M, hM⟩
    have a := hN _ (Nat.le_max_left N M); have b := hM _ (Nat.le_max_right N M)
    exact lt_irrefl (0 : Fraction) (by constructive_linarith)
  lt_or_lt {a b} h c := by
    -- far enough along, c is pinned to a seventh of the gap; compare it there with the middle
    induction a using ind with | h x => induction b using ind with | h y => induction c using ind with | h z =>
    obtain ⟨ε, hε, N, hN⟩ := h
    obtain ⟨δ, hδ, e⟩ : ∃ δ : Fraction, 0 < δ ∧ 7 * δ = ε :=
      ⟨ε * (1 / 7), mul_pos hε (by decide +kernel), by
        calc 7 * (ε * (1 / 7)) = ε * (7 * (1 / 7)) := by constructive_ring
          _ = ε := by rw [show (7 : Fraction) * (1 / 7) = 1 by decide +kernel]; constructive_ring⟩
    obtain ⟨X, hX⟩ := x.settles δ hδ; obtain ⟨Y, hY⟩ := y.settles δ hδ; obtain ⟨Z, hZ⟩ := z.settles δ hδ
    let K := max (max N X) (max Y Z)
    have kN : N ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have kX : X ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have kY : Y ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have kZ : Z ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have gap := hN K kN
    if q : x.at_ K + 3 * δ ≤ z.at_ K then
      refine .inl ⟨δ, hδ, K, fun n hn => ?_⟩
      have a := hX n K (Nat.le_trans kX hn) kX; have b := hZ K n kZ (Nat.le_trans kZ hn)
      constructive_linarith
    else
      have q := lt_of_not_le q
      -- now z is below x + 3δ at step K, and y at least x + 7δ there
      refine .inr ⟨δ, hδ, K, fun n hn => ?_⟩
      have a := hY K n kY (Nat.le_trans kY hn); have b := hZ n K (Nat.le_trans kZ hn) kZ
      constructive_linarith
  le_iff_not_lt := Iff.rfl
  le_antisymm {a b} := by
    induction a using ind with | h x => induction b using ind with | h y =>
    intro h k; refine sound fun ε hε => ?_
    -- far enough along neither run can be ε/2 above the other, or there would be a gap
    have side : ∀ x y : SettlingRun, ¬ Lt y x → ∃ N, ∀ n, N ≤ n → x.at_ n - y.at_ n ≤ ε := by
      intro x y h
      have h4 := half_pos (half_pos hε)
      obtain ⟨X, hX⟩ := x.settles _ h4; obtain ⟨Y, hY⟩ := y.settles _ h4
      refine ⟨max X Y, fun n hn => ?_⟩
      have nX := Nat.le_trans (Nat.le_max_left X Y) hn; have nY := Nat.le_trans (Nat.le_max_right X Y) hn
      if q : x.at_ n - y.at_ n ≤ ε then exact q
      else
        refine absurd ⟨ε * (1 / 2), half_pos hε, n, fun m hm => ?_⟩ h
        have q := lt_of_not_le q
        have a := hX n m nX (Nat.le_trans nX hm); have b := hY m n (Nat.le_trans nY hm) nY
        have e := half_add ε; have e' := half_add (ε * (1 / 2))
        generalize ε * (1 / 2) * (1 / 2) = q' at *; generalize ε * (1 / 2) = h' at *
        constructive_linarith
    obtain ⟨N, hN⟩ := side x y h; obtain ⟨M, hM⟩ := side y x k
    exact ⟨max N M, fun n hn => ⟨hN n (Nat.le_trans (Nat.le_max_left _ _) hn), hM n (Nat.le_trans (Nat.le_max_right _ _) hn)⟩⟩
  add_lt_add_right {a b} h c := by
    induction a using ind with | h x => induction b using ind with | h y => induction c using ind with | h z =>
    obtain ⟨ε, hε, N, hN⟩ := h
    refine ⟨ε, hε, N, fun n hn => ?_⟩
    have := hN n hn
    show x.at_ n + z.at_ n + ε ≤ y.at_ n + z.at_ n
    constructive_linarith
  mul_pos {a b} := by
    induction a using ind with | h x => induction b using ind with | h y =>
    intro h k
    obtain ⟨δ, hδ, N, hN⟩ := lt_const_zero h; obtain ⟨δ', hδ', M, hM⟩ := lt_const_zero k
    refine ⟨δ * δ', OrderedFieldFacts.mul_pos hδ hδ', max N M, fun n hn => ?_⟩
    have a := hN n (Nat.le_trans (Nat.le_max_left _ _) hn); have b := hM n (Nat.le_trans (Nat.le_max_right _ _) hn)
    show 0 + δ * δ' ≤ x.at_ n * y.at_ n
    rw [OrderedFieldFacts.zero_add]
    exact OrderedFieldFacts.le_trans (mul_le_mul_of_nonneg_left b (OrderedFieldFacts.le_of_lt hδ))
      (mul_le_mul_of_nonneg_right a (OrderedFieldFacts.le_trans (OrderedFieldFacts.le_of_lt hδ') b))
  zero_lt_one := ⟨1, OrderedFieldFacts.zero_lt_one, 0, fun _ _ => by
    show (0 : Fraction) + 1 ≤ 1; decide +kernel⟩
  recip a := reciprocal a
  mul_recip a := by
    induction a using ind with | h x =>
    intro h
    rw [reciprocal_mk]
    obtain ⟨δ, hδ, N, hN⟩ := lt_const_zero h
    refine sound fun ε hε => ⟨N, fun n hn => ?_⟩
    have e : x.at_ n * (x.at_ n)⁻¹ = 1 := mul_inv_cancel _ (ne_of_gt (lt_of_lt_of_le hδ (hN n hn)))
    show x.at_ n * (x.at_ n)⁻¹ - 1 ≤ ε ∧ 1 - x.at_ n * (x.at_ n)⁻¹ ≤ ε
    rw [e]; constructor <;> constructive_linarith
  recip_pos a := by
    induction a using ind with | h x =>
    intro h
    rw [reciprocal_mk]
    obtain ⟨δ, hδ, N, hN⟩ := lt_const_zero h
    obtain ⟨B, hB, bx⟩ := x.bounded
    refine ⟨B⁻¹, inv_pos_of_pos hB, N, fun n hn => ?_⟩
    show 0 + B⁻¹ ≤ (x.at_ n)⁻¹
    rw [OrderedFieldFacts.zero_add]
    exact inv_le_inv_of_le (lt_of_lt_of_le hδ (hN n hn)) (bx n).1

end ConstructiveReal

/-- The constructive reals as a theory's numbers. -/
abbrev constructiveRealScalars : Scalars := { S := ConstructiveReal }

end RealityCheck
