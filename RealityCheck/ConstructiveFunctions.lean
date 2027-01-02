import RealityCheck.ConstructiveReal
import RealityCheck.WholeRoot

/-!
# Functions on the constructive reals: from a rule on fractions, the exponential, and roots

The picture: a number is a run of fractions, so a function on numbers can be a run of rules on fractions, the n-th rule
used on the n-th fraction. That gives a number again when the rules settle down evenly, meaning that from some rule on,
inputs that are close give outputs that are close, over any stretch of inputs (`EvenlySettles`, `ofFamily`).

- `ofSeries`: the n-th rule is the first n terms of σ₀ + σ₁x + σ₂x²/2 + σ₃x³/6 + …, for weights σ between −1 and 1. Past
  twice the size of x every xᵏ/k! is at most half the one before, so what is left out is at most twice the next one,
  whatever the weights. Close to zero it is σ₀ + σ₁x, to within x² (`ofSeries_near_zero`).
- `exp`: the series with every weight 1. (Cosine and sine are two more, in `RealityCheck/Turning.lean`.)
- `root d`: the n-th rule is the largest number of n-ths whose d-th power is no more than x. For x ≥ 0 its d-th power
  is x (`root_pow`).

Known mathematics (the power series of the exponential; roots by bracketing), done without choice. Core Lean only.
-/

namespace RealityCheck

open Lean.Grind Constructive OrderedFieldFacts SettlingRun

/-- Rules on fractions that settle down evenly: for inputs in any stretch [−B, B] and any ε there are a step and a
closeness δ from which outputs of δ-close inputs differ by at most ε, whichever two rules are used. -/
def EvenlySettles (f : Nat → Fraction → Fraction) : Prop :=
  ∀ B ε : Fraction, 0 < B → 0 < ε → ∃ δ : Fraction, 0 < δ ∧ ∃ N, ∀ m n, N ≤ m → N ≤ n → ∀ p q : Fraction,
    p ≤ B → -B ≤ p → q ≤ B → -B ≤ q → p - q ≤ δ → q - p ≤ δ → f m p - f n q ≤ ε

namespace ConstructiveReal

/-- a ≤ b read on the runs: from some step on a's fractions are above b's by no more than ε, for every ε. -/
theorem mk_le_mk_iff {x y : SettlingRun} :
    mk x ≤ mk y ↔ ∀ ε : Fraction, 0 < ε → ∃ N, ∀ n, N ≤ n → x.at_ n ≤ y.at_ n + ε := by
  constructor
  · intro h ε hε
    have h4 := half_pos (half_pos hε)
    obtain ⟨X, hX⟩ := x.settles _ h4; obtain ⟨Y, hY⟩ := y.settles _ h4
    refine ⟨max X Y, fun n hn => ?_⟩
    have nX := Nat.le_trans (Nat.le_max_left X Y) hn; have nY := Nat.le_trans (Nat.le_max_right X Y) hn
    if q : x.at_ n ≤ y.at_ n + ε then exact q
    else
      refine absurd (show mk y < mk x from ⟨ε * (1 / 2), half_pos hε, n, fun m hm => ?_⟩) h
      have q := lt_of_not_le q
      have a := hX n m nX (Nat.le_trans nX hm); have b := hY m n (Nat.le_trans nY hm) nY
      have e := half_add ε; have e' := half_add (ε * (1 / 2))
      generalize ε * (1 / 2) * (1 / 2) = q' at *; generalize ε * (1 / 2) = h' at *
      constructive_linarith
  · rintro h ⟨ε, hε, M, hM⟩
    obtain ⟨N, hN⟩ := h _ (half_pos hε)
    have a := hN _ (Nat.le_max_left N M); have b := hM _ (Nat.le_max_right N M)
    have e := half_add ε; have p := half_pos hε
    generalize ε * (1 / 2) = h' at *
    exact lt_irrefl (0 : Fraction) (by constructive_linarith)

/-- The run of a rule's values along a run. -/
def runOf (f : Nat → Fraction → Fraction) (hf : EvenlySettles f) (x : SettlingRun) : SettlingRun where
  at_ n := f n (x.at_ n)
  settles ε hε := by
    obtain ⟨B, hB, bx⟩ := x.bounded
    obtain ⟨δ, hδ, N, hN⟩ := hf B ε hB hε
    obtain ⟨M, hM⟩ := x.settles δ hδ
    refine ⟨max N M, fun m n hm hn => ?_⟩
    have m2 := Nat.le_trans (Nat.le_max_right N M) hm; have n2 := Nat.le_trans (Nat.le_max_right N M) hn
    exact hN m n (Nat.le_trans (Nat.le_max_left N M) hm) (Nat.le_trans (Nat.le_max_left N M) hn) _ _
      (bx m).1 (bx m).2 (bx n).1 (bx n).2 (hM m n m2 n2) (hM n m n2 m2)

theorem runOf_congr (f : Nat → Fraction → Fraction) (hf : EvenlySettles f) {x y : SettlingRun} (h : Same x y) :
    Same (runOf f hf x) (runOf f hf y) := by
  intro ε hε
  obtain ⟨B, hB, bx, by_⟩ := bounded_two x y
  obtain ⟨δ, hδ, N, hN⟩ := hf B ε hB hε
  obtain ⟨M, hM⟩ := h δ hδ
  refine ⟨max N M, fun n hn => ?_⟩
  have n1 := Nat.le_trans (Nat.le_max_left N M) hn
  obtain ⟨a, b⟩ := hM n (Nat.le_trans (Nat.le_max_right N M) hn)
  exact ⟨hN n n n1 n1 _ _ (bx n).1 (bx n).2 (by_ n).1 (by_ n).2 a b,
    hN n n n1 n1 _ _ (by_ n).1 (by_ n).2 (bx n).1 (bx n).2 b a⟩

/-- **A function from a rule on fractions** that settles down evenly. -/
def ofFamily (f : Nat → Fraction → Fraction) (hf : EvenlySettles f) : ConstructiveReal → ConstructiveReal :=
  Quotient.lift (fun x => mk (runOf f hf x)) fun _ _ h => sound (runOf_congr f hf h)

theorem ofFamily_congr {f g : Nat → Fraction → Fraction} {hf : EvenlySettles f} {hg : EvenlySettles g} (h : f = g) :
    ofFamily f hf = ofFamily g hg := by subst h; rfl

theorem ofFamily_mk (f : Nat → Fraction → Fraction) (hf : EvenlySettles f) (x : SettlingRun) :
    ofFamily f hf (mk x) = mk (runOf f hf x) := rfl

end ConstructiveReal

/-! ## Series like the exponential's -/

namespace ExpSeries
open WholeRoot

/-- The k-th term, qᵏ/k!. -/
def term (q : Fraction) : Nat → Fraction
  | 0 => 1
  | k + 1 => term q k * q * ((k + 1 : Nat) : Fraction)⁻¹

/-- The first n terms added up. -/
def sum (q : Fraction) : Nat → Fraction
  | 0 => 0
  | n + 1 => sum q n + term q n

/-- The first n terms added up, the k-th with a weight σ k. -/
def weighted (σ : Nat → Fraction) (q : Fraction) : Nat → Fraction
  | 0 => 0
  | n + 1 => weighted σ q n + σ n * term q n

/-- Weights no larger than 1 in size. -/
def WithinOne (σ : Nat → Fraction) : Prop := ∀ k, σ k ≤ 1 ∧ -1 ≤ σ k

theorem within_one : WithinOne fun _ => 1 := fun _ =>
  ⟨show (1 : Fraction) ≤ 1 by decide +kernel, show -(1 : Fraction) ≤ 1 by decide +kernel⟩

theorem weighted_one (q : Fraction) : ∀ n, weighted (fun _ => 1) q n = sum q n
  | 0 => rfl
  | n + 1 => by
    show weighted (fun _ => 1) q n + 1 * term q n = sum q n + term q n
    rw [weighted_one q n, one_mul]

theorem term_nonneg {B : Fraction} (hB : 0 ≤ B) : ∀ k, 0 ≤ term B k
  | 0 => le_of_lt zero_lt_one
  | k + 1 => mul_nonneg (mul_nonneg (term_nonneg hB k) hB) (le_of_lt (part_pos k))

/-- |a·b| ≤ A·B when |a| ≤ A and |b| ≤ B. -/
theorem abs_mul_le {a b A B : Fraction} (ha : a ≤ A ∧ -A ≤ a) (hb : b ≤ B ∧ -B ≤ b) : a * b ≤ A * B ∧ -(A * B) ≤ a * b := by
  have p1 := mul_nonneg (sub_nonneg_of_le ha.1) (sub_nonneg_of_le hb.2)
  have p2 := mul_nonneg (show 0 ≤ A + a by constructive_linarith) (sub_nonneg_of_le hb.1)
  have p3 := mul_nonneg (sub_nonneg_of_le ha.1) (sub_nonneg_of_le hb.1)
  have p4 := mul_nonneg (show 0 ≤ A + a by constructive_linarith) (sub_nonneg_of_le hb.2)
  rw [show (A - a) * (b - -B) = A * b + A * B - a * b - a * B by constructive_ring] at p1
  rw [show (A + a) * (B - b) = A * B - A * b + a * B - a * b by constructive_ring] at p2
  rw [show (A - a) * (B - b) = A * B - A * b - a * B + a * b by constructive_ring] at p3
  rw [show (A + a) * (b - -B) = A * b + A * B + a * b + a * B by constructive_ring] at p4
  generalize a * b = X at *; generalize A * B = Y at *; generalize A * b = Z at *; generalize a * B = W at *
  constructor <;> constructive_linarith

theorem mul_step {a A : Fraction} (h : a ≤ A ∧ -A ≤ a) (k : Nat) :
    a * ((k + 1 : Nat) : Fraction)⁻¹ ≤ A * ((k + 1 : Nat) : Fraction)⁻¹ ∧
      -(A * ((k + 1 : Nat) : Fraction)⁻¹) ≤ a * ((k + 1 : Nat) : Fraction)⁻¹ := by
  have hk := le_of_lt (part_pos k)
  refine ⟨mul_le_mul_of_nonneg_right h.1 hk, ?_⟩
  rw [← neg_mul]; exact mul_le_mul_of_nonneg_right h.2 hk

/-- Terms are at most those of the largest input. -/
theorem term_le {q B : Fraction} (h : q ≤ B ∧ -B ≤ q) : ∀ k, term q k ≤ term B k ∧ -term B k ≤ term q k
  | 0 => by show (1 : Fraction) ≤ 1 ∧ -(1 : Fraction) ≤ 1; decide +kernel
  | k + 1 => mul_step (abs_mul_le (term_le h k) h) k

theorem weighted_term_le {σ : Nat → Fraction} (hσ : WithinOne σ) {q B : Fraction} (h : q ≤ B ∧ -B ≤ q) (k : Nat) :
    σ k * term q k ≤ term B k ∧ -term B k ≤ σ k * term q k := by
  have := abs_mul_le (hσ k) (term_le h k)
  rwa [one_mul] at this

/-- What later terms add is at most what they add for the largest input and weights 1. -/
theorem weighted_sub_le {σ : Nat → Fraction} (hσ : WithinOne σ) {q B : Fraction} (h : q ≤ B ∧ -B ≤ q) (M : Nat) : ∀ j,
    weighted σ q (M + j) - weighted σ q M ≤ sum B (M + j) - sum B M ∧
      weighted σ q M - weighted σ q (M + j) ≤ sum B (M + j) - sum B M
  | 0 => by
    show weighted σ q M - weighted σ q M ≤ sum B M - sum B M ∧ weighted σ q M - weighted σ q M ≤ sum B M - sum B M
    constructor <;> constructive_linarith
  | j + 1 => by
    have ih := weighted_sub_le hσ h M j; have t := weighted_term_le hσ h (M + j)
    show weighted σ q (M + j) + σ (M + j) * term q (M + j) - weighted σ q M ≤ sum B (M + j) + term B (M + j) - sum B M ∧
      weighted σ q M - (weighted σ q (M + j) + σ (M + j) * term q (M + j)) ≤ sum B (M + j) + term B (M + j) - sum B M
    generalize σ (M + j) * term q (M + j) = x at *
    obtain ⟨a, b⟩ := ih; obtain ⟨c, d⟩ := t
    constructor <;> constructive_linarith

/-- Past twice the input, each term is at most half the one before. -/
theorem term_halves {B : Fraction} (hB : 0 ≤ B) {k : Nat} (hk : 2 * B ≤ ((k + 1 : Nat) : Fraction)) :
    2 * term B (k + 1) ≤ term B k := by
  have i := part_inv k; have p := le_of_lt (part_pos k); have t := term_nonneg hB k
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk p) t
  rw [i] at this
  calc 2 * term B (k + 1) = term B k * (2 * B * ((k + 1 : Nat) : Fraction)⁻¹) := by
        show 2 * (term B k * B * _) = _; constructive_ring
    _ ≤ term B k * 1 := this
    _ = term B k := by constructive_ring

/-- So everything after the M-th term adds at most twice it. -/
theorem tail_le {B : Fraction} (hB : 0 ≤ B) {M : Nat} (hM : 2 * B ≤ ((M + 1 : Nat) : Fraction)) (j : Nat) :
    sum B (M + j) - sum B M ≤ 2 * term B M := by
  have key : ∀ j, sum B (M + j) + 2 * term B (M + j) ≤ sum B M + 2 * term B M := by
    intro j
    induction j with
    | zero => exact le_refl
    | succ j ih =>
      have h : 2 * B ≤ ((M + j + 1 : Nat) : Fraction) :=
        le_trans hM (natCast_le_natCast_of_le (Nat.succ_le_succ (Nat.le_add_right M j)))
      have t := term_halves hB h
      show sum B (M + j) + term B (M + j) + 2 * term B (M + j + 1) ≤ _
      constructive_linarith
  have a := key j; have b := term_nonneg hB (M + j)
  constructive_linarith

/-- So past the start the weighted sums move by at most twice the next term. -/
theorem weighted_tail {σ : Nat → Fraction} (hσ : WithinOne σ) {q B : Fraction} (hB : 0 ≤ B) (h : q ≤ B ∧ -B ≤ q) {M : Nat}
    (hM : 2 * B ≤ ((M + 1 : Nat) : Fraction)) (j : Nat) :
    weighted σ q (M + j) - weighted σ q M ≤ 2 * term B M ∧ weighted σ q M - weighted σ q (M + j) ≤ 2 * term B M := by
  have a := weighted_sub_le hσ h M j; have t := tail_le hB hM j
  exact ⟨le_trans a.1 t, le_trans a.2 t⟩

/-- The terms get as small as you like. -/
theorem term_small {B : Fraction} (hB : 0 ≤ B) {ε : Fraction} (hε : 0 < ε) :
    ∃ M : Nat, 2 * B ≤ ((M + 1 : Nat) : Fraction) ∧ term B M ≤ ε := by
  obtain ⟨K, hK⟩ := WholeNumbersUnbounded.exists_nat_ge (2 * B)
  have hK' : ∀ j, 2 * B ≤ ((K + j + 1 : Nat) : Fraction) := fun j =>
    le_trans hK (natCast_le_natCast_of_le (Nat.le_succ_of_le (Nat.le_add_right K j)))
  -- j halvings leave at most one part in j + 1
  have h : ∀ j : Nat, term B (K + j) * ((j + 1 : Nat) : Fraction) ≤ term B K := by
    intro j
    induction j with
    | zero => show term B K * ((1 : Nat) : Fraction) ≤ _; rw [cast_one, mul_one]; exact le_refl
    | succ j ih =>
      have t := term_halves hB (hK' j); have p := term_nonneg hB (K + j + 1)
      have c : ((j + 1 + 1 : Nat) : Fraction) ≤ 2 * ((j + 1 : Nat) : Fraction) := by
        have : (0 : Fraction) ≤ (j : Nat) := natCast_nonneg
        rw [cast_succ (j + 1), cast_succ j]
        generalize ((j : Nat) : Fraction) = y at *; constructive_linarith
      have a := mul_le_mul_of_nonneg_left c p
      have b := mul_le_mul_of_nonneg_right t (natCast_nonneg (a := j + 1) (α := Fraction))
      show term B (K + j + 1) * ((j + 1 + 1 : Nat) : Fraction) ≤ _
      refine le_trans a (le_trans ?_ ih)
      rw [show term B (K + j + 1) * (2 * ((j + 1 : Nat) : Fraction)) = 2 * term B (K + j + 1) * ((j + 1 : Nat) : Fraction) by
        constructive_ring]
      exact b
  obtain ⟨J, hJ⟩ := WholeNumbersUnbounded.exists_nat_ge (term B K * ε⁻¹)
  refine ⟨K + J, hK' J, ?_⟩
  have i := mul_inv_cancel ε (ne_of_gt hε)
  have big : term B K ≤ ε * ((J + 1 : Nat) : Fraction) := by
    have := mul_le_mul_of_nonneg_left (le_trans hJ (natCast_le_natCast_of_le (Nat.le_succ J))) (le_of_lt hε)
    rwa [show ε * (term B K * ε⁻¹) = term B K * (ε * ε⁻¹) by constructive_ring, i, mul_one] at this
  exact le_of_mul_le_mul_right (le_trans (h J) big) (natCast_pos.mpr (Nat.succ_pos J))

/-- Close inputs have close terms: |pᵏ⁺¹ − qᵏ⁺¹|/(k+1)! is at most |p − q|·Bᵏ/k!. -/
theorem term_close {p q B d : Fraction} (hp : p ≤ B ∧ -B ≤ p) (hq : q ≤ B ∧ -B ≤ q) (hd : p - q ≤ d ∧ -d ≤ p - q) :
    ∀ k, term p (k + 1) - term q (k + 1) ≤ term B k * d ∧ -(term B k * d) ≤ term p (k + 1) - term q (k + 1) := by
  have split : ∀ k, term p (k + 1) - term q (k + 1)
      = (term p k * (p - q) + (term p k - term q k) * q) * ((k + 1 : Nat) : Fraction)⁻¹ := fun k => by
    show term p k * p * _ - term q k * q * _ = _; constructive_ring
  intro k
  induction k with
  | zero =>
    have e : term p (0 + 1) - term q (0 + 1) = p - q := by
      show 1 * p * ((1 : Nat) : Fraction)⁻¹ - 1 * q * ((1 : Nat) : Fraction)⁻¹ = _
      rw [cast_one, inv_one]; constructive_ring
    rw [e, show term B 0 * d = d from one_mul d]; exact hd
  | succ k ih =>
    rw [split (k + 1)]
    have a := abs_mul_le (term_le hp (k + 1)) hd
    have b := abs_mul_le ih hq
    -- T(k+1)·d + T(k)·d·B is (k + 2)·T(k+1)·d
    have e : term B (k + 1) * d + term B k * d * B = term B (k + 1) * d * ((k + 1 + 1 : Nat) : Fraction) := by
      have i := part_inv k
      have : term B (k + 1) * ((k + 1 : Nat) : Fraction) = term B k * B := by
        show term B k * B * _ * _ = _
        calc _ = term B k * B * (((k + 1 : Nat) : Fraction) * ((k + 1 : Nat) : Fraction)⁻¹) := by constructive_ring
          _ = _ := by rw [i, mul_one]
      rw [cast_succ (k + 1)]
      calc _ = term B (k + 1) * d + term B k * B * d := by constructive_ring
        _ = _ := by rw [← this]; constructive_ring
    have s := mul_step (a := term p (k + 1) * (p - q) + (term p (k + 1) - term q (k + 1)) * q)
      (A := term B (k + 1) * d + term B k * d * B)
      (by obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; constructor <;> constructive_linarith) (k + 1)
    rw [e, show term B (k + 1) * d * ((k + 1 + 1 : Nat) : Fraction) * ((k + 1 + 1 : Nat) : Fraction)⁻¹
      = term B (k + 1) * d * (((k + 1 + 1 : Nat) : Fraction) * ((k + 1 + 1 : Nat) : Fraction)⁻¹) by constructive_ring,
      part_inv (k + 1), mul_one] at s
    exact s

theorem weighted_close {σ : Nat → Fraction} (hσ : WithinOne σ) {p q B d : Fraction} (hB : 0 ≤ B) (hd0 : 0 ≤ d)
    (hp : p ≤ B ∧ -B ≤ p) (hq : q ≤ B ∧ -B ≤ q) (hd : p - q ≤ d ∧ -d ≤ p - q) :
    ∀ n, weighted σ p n - weighted σ q n ≤ sum B n * d
  | 0 => by show (0 : Fraction) - 0 ≤ 0 * d; rw [zero_mul]; decide +kernel
  | n + 1 => by
    -- the first terms agree; each later one is close
    have h : ∀ n, weighted σ p (n + 1) - weighted σ q (n + 1) ≤ sum B n * d := by
      intro n
      induction n with
      | zero =>
        show (0 : Fraction) + σ 0 * 1 - (0 + σ 0 * 1) ≤ 0 * d
        rw [show (0 : Fraction) + σ 0 * 1 - (0 + σ 0 * 1) = 0 by constructive_ring, zero_mul]; exact le_refl
      | succ n ih =>
        have t := (abs_mul_le (hσ (n + 1)) (term_close hp hq hd n)).1
        rw [one_mul, show σ (n + 1) * (term p (n + 1) - term q (n + 1)) = σ (n + 1) * term p (n + 1) - σ (n + 1) * term q (n + 1)
          by constructive_ring] at t
        show weighted σ p (n + 1) + σ (n + 1) * term p (n + 1) - (weighted σ q (n + 1) + σ (n + 1) * term q (n + 1))
          ≤ (sum B n + term B n) * d
        rw [add_mul]
        generalize σ (n + 1) * term p (n + 1) = x at *; generalize σ (n + 1) * term q (n + 1) = y at *
        generalize sum B n * d = X at *; generalize term B n * d = Y at *
        constructive_linarith
    have a := h n; have b := mul_nonneg (term_nonneg hB n) hd0
    show _ ≤ (sum B n + term B n) * d
    rw [add_mul]
    generalize sum B n * d = X at *; generalize term B n * d = Y at *
    constructive_linarith

theorem sum_nonneg {B : Fraction} (hB : 0 ≤ B) : ∀ n, 0 ≤ sum B n
  | 0 => le_refl
  | n + 1 => add_nonneg (sum_nonneg hB n) (term_nonneg hB n)

/-- **The weighted sums settle down evenly.** -/
theorem evenly_weighted {σ : Nat → Fraction} (hσ : WithinOne σ) : EvenlySettles fun n q => weighted σ q n := by
  intro B ε hB hε
  have hB' := le_of_lt hB
  have h8 := half_pos (half_pos (half_pos hε))
  obtain ⟨M, hM, small⟩ := term_small hB' h8
  have hS : 0 < sum B M + 1 := by have := sum_nonneg hB' M; constructive_linarith
  refine ⟨ε * (1 / 2) * (sum B M + 1)⁻¹, mul_pos (half_pos hε) (inv_pos_of_pos hS), M, ?_⟩
  intro m n hm hn p q p1 p2 q1 q2 d1 d2
  have hd0 : 0 ≤ ε * (1 / 2) * (sum B M + 1)⁻¹ := le_of_lt (mul_pos (half_pos hε) (inv_pos_of_pos hS))
  have c := weighted_close hσ hB' hd0 ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨d1, by constructive_linarith⟩ M
  have c' : sum B M * (ε * (1 / 2) * (sum B M + 1)⁻¹) ≤ ε * (1 / 2) := by
    have i := mul_inv_cancel _ (ne_of_gt hS)
    calc _ ≤ sum B M * (ε * (1 / 2) * (sum B M + 1)⁻¹) + ε * (1 / 2) * (sum B M + 1)⁻¹ := by
          generalize sum B M * (ε * (1 / 2) * (sum B M + 1)⁻¹) = X; constructive_linarith
      _ = ε * (1 / 2) * ((sum B M + 1) * (sum B M + 1)⁻¹) := by constructive_ring
      _ = _ := by rw [i, mul_one]
  have rest : ∀ r : Fraction, r ≤ B ∧ -B ≤ r → ∀ k, M ≤ k →
      weighted σ r k - weighted σ r M ≤ 2 * term B M ∧ weighted σ r M - weighted σ r k ≤ 2 * term B M := by
    intro r hr k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact weighted_tail hσ hB' hr hM j
  have a := (rest p ⟨p1, p2⟩ m hm).1; have b := (rest q ⟨q1, q2⟩ n hn).2
  have e1 := half_add ε; have e2 := half_add (ε * (1 / 2)); have e3 := half_add (ε * (1 / 2) * (1 / 2))
  show weighted σ p m - weighted σ q n ≤ ε
  generalize sum B M * (ε * (1 / 2) * (sum B M + 1)⁻¹) = X at *
  generalize ε * (1 / 2) * (1 / 2) * (1 / 2) = w at *
  generalize ε * (1 / 2) * (1 / 2) = v at *; generalize ε * (1 / 2) = u at *
  constructive_linarith

/-- The exponential's own sums, weights 1, settle down evenly. -/
theorem evenly : EvenlySettles fun n q => sum q n := by
  rw [show (fun n q => sum q n) = fun n q => weighted (fun _ => 1) q n from
    funext fun n => funext fun q => (weighted_one q n).symm]
  exact evenly_weighted within_one

/-- **Near zero a series is its first two terms, to within t²**: at every step from the second on, for |t| up to one and a
half. -/
theorem weighted_near_zero {σ : Nat → Fraction} (hσ : WithinOne σ) {t e : Fraction} (he : 0 ≤ e) (he1 : 2 * e ≤ 3)
    (ht : t ≤ e ∧ -e ≤ t) (n : Nat) (hn : 2 ≤ n) :
    weighted σ t n ≤ σ 0 + σ 1 * t + e * e ∧ σ 0 + σ 1 * t - e * e ≤ weighted σ t n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have two : 2 * e ≤ ((2 + 1 : Nat) : Fraction) := le_trans he1 (by decide +kernel)
  have a := weighted_tail hσ he ht two j
  have s : weighted σ t 2 = σ 0 + σ 1 * t := by
    show 0 + σ 0 * 1 + σ 1 * (1 * t * ((1 : Nat) : Fraction)⁻¹) = _
    rw [cast_one, inv_one]; constructive_ring
  have w : 2 * term e 2 = e * e := by
    show 2 * (1 * e * ((1 : Nat) : Fraction)⁻¹ * e * ((2 : Nat) : Fraction)⁻¹) = _
    rw [cast_one, inv_one]
    calc _ = e * e * (2 * ((2 : Nat) : Fraction)⁻¹) := by constructive_ring
      _ = _ := by rw [show (2 : Fraction) * ((2 : Nat) : Fraction)⁻¹ = 1 by decide +kernel, mul_one]
  rw [s, w] at a
  generalize e * e = E at *; generalize σ 1 * t = y at *
  obtain ⟨a1, a2⟩ := a
  constructor <;> constructive_linarith

/-- The exponential's sums near zero: 1 + t, to within t². -/
theorem sum_near_zero {t e : Fraction} (he : 0 ≤ e) (he1 : 2 * e ≤ 3) (ht : t ≤ e ∧ -e ≤ t) (n : Nat) (hn : 2 ≤ n) :
    sum t n ≤ 1 + t + e * e ∧ 1 + t - e * e ≤ sum t n := by
  have h := weighted_near_zero within_one he he1 ht n hn
  change weighted (fun _ => 1) t n ≤ 1 + 1 * t + e * e ∧ 1 + 1 * t - e * e ≤ weighted (fun _ => 1) t n at h
  rwa [weighted_one, one_mul] at h

end ExpSeries

namespace ConstructiveReal

/-- **A function from a series** σ₀ + σ₁x + σ₂x²/2 + σ₃x³/6 + … with weights between −1 and 1. -/
def ofSeries {σ : Nat → Fraction} (hσ : ExpSeries.WithinOne σ) : ConstructiveReal → ConstructiveReal :=
  ofFamily _ (ExpSeries.evenly_weighted hσ)

/-- At 0 a series is its first weight. -/
theorem ofSeries_zero {σ : Nat → Fraction} (hσ : ExpSeries.WithinOne σ) : ofSeries hσ 0 = ofFraction (σ 0) := by
  refine sound (x := runOf _ (ExpSeries.evenly_weighted hσ) (const 0)) (y := const (σ 0)) fun ε hε => ⟨2, fun n hn => ?_⟩
  have h := ExpSeries.weighted_near_zero hσ (t := 0) (e := 0) le_refl (by decide +kernel) (by decide +kernel) n hn
  rw [show (0 : Fraction) * 0 = 0 from zero_mul 0, show σ 1 * 0 = 0 from Semiring.mul_zero _] at h
  show ExpSeries.weighted σ 0 n - σ 0 ≤ ε ∧ σ 0 - ExpSeries.weighted σ 0 n ≤ ε
  obtain ⟨a, b⟩ := h
  constructor <;> constructive_linarith

/-- **Near zero a series is its first two terms, to within e²**, for |t| ≤ e ≤ 1. -/
theorem ofSeries_near_zero {σ : Nat → Fraction} (hσ : ExpSeries.WithinOne σ) {t e : ConstructiveReal} (he : 0 ≤ e) (he1 : e ≤ 1)
    (ht : t ≤ e) (ht' : -e ≤ t) :
    ofSeries hσ t ≤ ofFraction (σ 0) + ofFraction (σ 1) * t + e * e ∧
      ofFraction (σ 0) + ofFraction (σ 1) * t + -(e * e) ≤ ofSeries hσ t := by
  induction t using ind with | h t =>
  induction e using ind with | h e =>
  -- at a late enough step the fractions meet the bounds to within κ, and a slack of κ in e costs at most 5κ in e²
  have step : ∀ ε : Fraction, 0 < ε → ∃ N, ∀ n, N ≤ n →
      ExpSeries.weighted σ (t.at_ n) n ≤ σ 0 + σ 1 * t.at_ n + e.at_ n * e.at_ n + ε ∧
        σ 0 + σ 1 * t.at_ n + -(e.at_ n * e.at_ n) ≤ ExpSeries.weighted σ (t.at_ n) n + ε := by
    intro ε hε
    obtain ⟨κ, hκ, k5, k1⟩ : ∃ κ : Fraction, 0 < κ ∧ 5 * κ ≤ ε ∧ 8 * κ ≤ 1 := by
      if h : ε ≤ 5 / 8 then
        refine ⟨ε * (1 / 5), mul_pos hε (by decide +kernel), ?_, ?_⟩
        · rw [show 5 * (ε * (1 / 5)) = ε * (5 * (1 / 5)) by constructive_ring,
            show (5 : Fraction) * (1 / 5) = 1 by decide +kernel, mul_one]; exact le_refl
        · have := mul_le_mul_of_nonneg_right h (show (0 : Fraction) ≤ 8 * (1 / 5) by decide +kernel)
          rw [show (5 : Fraction) / 8 * (8 * (1 / 5)) = 1 by decide +kernel] at this
          rwa [show 8 * (ε * (1 / 5)) = ε * (8 * (1 / 5)) by constructive_ring]
      else
        exact ⟨1 / 8, by decide +kernel, le_trans (by decide +kernel) (le_of_lt (lt_of_not_le h)), by decide +kernel⟩
    obtain ⟨N1, h1⟩ := (mk_le_mk_iff (x := const 0)).mp he κ hκ
    obtain ⟨N2, h2⟩ := (mk_le_mk_iff (y := const 1)).mp he1 κ hκ
    obtain ⟨N3, h3⟩ := mk_le_mk_iff.mp ht κ hκ
    obtain ⟨N4, h4⟩ := (mk_le_mk_iff (x := neg e)).mp ht' κ hκ
    refine ⟨2 + N1 + N2 + N3 + N4, fun n hn => ?_⟩
    have n3 := Nat.le_trans (Nat.le_add_right _ N4) hn
    have n2 := Nat.le_trans (Nat.le_add_right _ N3) n3
    have n1 := Nat.le_trans (Nat.le_add_right _ N2) n2
    have h1 : (0 : Fraction) ≤ e.at_ n + κ := h1 n (Nat.le_trans (Nat.le_add_left N1 2) n1)
    have h2 : e.at_ n ≤ (1 : Fraction) + κ := h2 n (Nat.le_trans (Nat.le_add_left N2 _) n2)
    have h3 := h3 n (Nat.le_trans (Nat.le_add_left N3 _) n3); have h4 : -e.at_ n ≤ t.at_ n + κ := h4 n (Nat.le_trans (Nat.le_add_left N4 _) hn)
    generalize e.at_ n = q at *; generalize t.at_ n = p at *
    have s := ExpSeries.weighted_near_zero hσ (t := p) (e := q + κ) h1 (by constructive_linarith)
      ⟨h3, by constructive_linarith⟩ n (Nat.le_trans (Nat.le_add_right 2 N1) n1)
    -- (q + κ)² ≤ q² + 5κ
    have b : (q + κ) * (q + κ) ≤ q * q + 5 * κ := by
      have c := mul_nonneg (le_of_lt hκ) (show 0 ≤ 5 - 2 * q - κ by constructive_linarith)
      rw [show κ * (5 - 2 * q - κ) = q * q + 5 * κ - (q + κ) * (q + κ) by constructive_ring] at c
      generalize (q + κ) * (q + κ) = Q at *; generalize q * q = Q' at *; constructive_linarith
    generalize (q + κ) * (q + κ) = Q at *; generalize q * q = Q' at *; generalize σ 1 * p = y at *
    obtain ⟨s1, s2⟩ := s
    constructor <;> constructive_linarith
  constructor
  · refine (mk_le_mk_iff (x := runOf _ (ExpSeries.evenly_weighted hσ) t)
      (y := add (add (const (σ 0)) (mul (const (σ 1)) t)) (mul e e))).mpr fun ε hε => ?_
    obtain ⟨N, h⟩ := step ε hε; exact ⟨N, fun n hn => (h n hn).1⟩
  · refine (mk_le_mk_iff (x := add (add (const (σ 0)) (mul (const (σ 1)) t)) (neg (mul e e)))
      (y := runOf _ (ExpSeries.evenly_weighted hσ) t)).mpr fun ε hε => ?_
    obtain ⟨N, h⟩ := step ε hε; exact ⟨N, fun n hn => (h n hn).2⟩

/-- **The exponential on the constructive reals.** -/
def exp : ConstructiveReal → ConstructiveReal := ofFamily _ ExpSeries.evenly

/-- The exponential is the series with every weight 1. -/
theorem exp_eq_ofSeries : exp = ofSeries ExpSeries.within_one :=
  ofFamily_congr (funext fun n => funext fun q => (ExpSeries.weighted_one q n).symm)

/-- **The exponential at a fraction, between two fractions**: the first 16 terms, give or take twice the term that 2's own
series has next. So for a fraction from −2 to 2, e^q is within a hundred-millionth of that sum. -/
theorem exp_between {q lo hi : Fraction} (near : q ≤ 2 ∧ -2 ≤ q)
    (below : lo + 2 * ExpSeries.term 2 16 ≤ ExpSeries.sum q 16) (above : ExpSeries.sum q 16 + 2 * ExpSeries.term 2 16 ≤ hi) :
    ofFraction lo ≤ exp (ofFraction q) ∧ exp (ofFraction q) ≤ ofFraction hi := by
  have run : ∀ n, 16 ≤ n → lo ≤ ExpSeries.sum q n ∧ ExpSeries.sum q n ≤ hi := fun n hn => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨a, b⟩ := ExpSeries.weighted_tail ExpSeries.within_one (q := q) (B := 2) (by decide +kernel) near (M := 16)
      (by decide +kernel) j
    rw [ExpSeries.weighted_one, ExpSeries.weighted_one] at a b
    generalize ExpSeries.sum q 16 = u at *; generalize ExpSeries.sum q (16 + j) = v at *
    generalize 2 * ExpSeries.term 2 16 = w at *
    constructor <;> constructive_linarith
  exact ⟨mk_le_mk (x := const lo) (y := runOf _ ExpSeries.evenly (const q)) ⟨16, fun n hn => (run n hn).1⟩,
    mk_le_mk (x := runOf _ ExpSeries.evenly (const q)) (y := const hi) ⟨16, fun n hn => (run n hn).2⟩⟩

/-- e⁰ = 1. -/
theorem exp_zero : exp 0 = 1 := by rw [exp_eq_ofSeries]; exact ofSeries_zero _

/-- **Near zero the exponential is 1 + t, to within e²**, for |t| ≤ e ≤ 1. -/
theorem exp_near_zero {t e : ConstructiveReal} (he : 0 ≤ e) (he1 : e ≤ 1) (ht : t ≤ e) (ht' : -e ≤ t) :
    exp t ≤ 1 + t + e * e ∧ 1 + t + -(e * e) ≤ exp t := by
  have h := ofSeries_near_zero ExpSeries.within_one he he1 ht ht'
  rw [← exp_eq_ofSeries] at h
  change exp t ≤ 1 + 1 * t + e * e ∧ 1 + 1 * t + -(e * e) ≤ exp t at h
  rwa [Semiring.one_mul] at h

end ConstructiveReal

/-! ## Roots -/

namespace WholeRoot

/-- **The rules for a root settle down evenly**: a change of (ε/2)^(d+1) in the input moves a root by at most ε/2. -/
theorem evenly (d : Nat) : EvenlySettles (rule d) := by
  intro B ε _ hε
  have h2 := half_pos hε
  obtain ⟨N, hN⟩ := step_small h2
  refine ⟨(ε * (1 / 2)) ^ (d + 1), pow_pos h2, N, fun m n _ hn p q _ _ _ _ h _ => ?_⟩
  have a := (rule_spec d m p).1; have b := (rule_spec d n q).2
  have r0 := rule_nonneg d n q
  have s0 := le_of_lt (part_pos n)
  if k : rule d m p - rule d n q ≤ ε then exact k
  else
    have k := lt_of_not_le k
    have e := half_add ε
    have c := above_sub_le (le_of_lt (pow_pos (n := d + 1) h2)) h
    have t := pow_add_pow_le (add_nonneg r0 s0) (le_of_lt h2) d
    have u := pow_lt_pow_left (a := rule d n q + ((n + 1 : Nat) : Fraction)⁻¹ + ε * (1 / 2)) (b := rule d m p)
      (add_nonneg (add_nonneg r0 s0) (le_of_lt h2)) (by have := hN n hn; constructive_linarith) d
    exact absurd (lt_of_le_of_lt (le_trans (le_trans a c) (le_trans (add_le_add_right b _) t)) u) (lt_irrefl _)

end WholeRoot

namespace ConstructiveReal
open WholeRoot

/-- **The (d+1)-th root** of a number (0 for a number below 0). -/
def root (d : Nat) : ConstructiveReal → ConstructiveReal := ofFamily _ (WholeRoot.evenly d)

/-- The powers of a run's fractions. -/
def powRun (x : SettlingRun) : Nat → SettlingRun
  | 0 => const 1
  | n + 1 => mul (powRun x n) x

theorem powRun_at (x : SettlingRun) (i : Nat) : ∀ n, (powRun x n).at_ i = x.at_ i ^ n
  | 0 => (pow_zero _).symm
  | n + 1 => by show (powRun x n).at_ i * x.at_ i = _; rw [powRun_at x i n, pow_succ]

theorem mk_pow (x : SettlingRun) : ∀ n, mk x ^ n = mk (powRun x n)
  | 0 => rfl
  | n + 1 => by show mk x ^ n * mk x = _; rw [mk_pow x n]; rfl

theorem powRun_congr {x y : SettlingRun} (h : Same x y) : ∀ n, Same (powRun x n) (powRun y n)
  | 0 => same_of_eq fun _ => rfl
  | n + 1 => mul_congr (powRun_congr h n) h

/-- The run 1, 1/2, 1/3, …, which settles on 0. -/
def steps : SettlingRun where
  at_ n := ((n + 1 : Nat) : Fraction)⁻¹
  settles ε hε := by
    obtain ⟨N, hN⟩ := step_small hε
    exact ⟨N, fun m n hm _ => by have := hN m hm; have := part_pos n; constructive_linarith⟩

theorem steps_zero : Same steps (const 0) := fun ε hε => by
  obtain ⟨N, hN⟩ := step_small hε
  refine ⟨N, fun n hn => ?_⟩
  have a := hN n hn; have b := part_pos n
  show ((n + 1 : Nat) : Fraction)⁻¹ - 0 ≤ ε ∧ 0 - ((n + 1 : Nat) : Fraction)⁻¹ ≤ ε
  constructor <;> constructive_linarith

/-- **A root's power is the number**, for a number not below 0: at each step the number lies between two powers that
settle on each other. -/
theorem root_pow (d : Nat) {a : ConstructiveReal} (h : 0 ≤ a) : root d a ^ (d + 1) = a := by
  induction a using ind with | h x =>
  show mk (runOf (rule d) (WholeRoot.evenly d) x) ^ (d + 1) = mk x
  rw [mk_pow]
  let r := runOf (rule d) (WholeRoot.evenly d) x
  have near : Same (powRun r (d + 1)) (powRun (add r steps) (d + 1)) :=
    powRun_congr (same_symm (same_trans (add_congr (same_of_eq fun _ => rfl) steps_zero)
      (same_of_eq (x := add r (const 0)) fun _ => OrderedFieldFacts.add_zero _))) _
  refine sound fun ε hε => ?_
  obtain ⟨N, hN⟩ := near _ (half_pos hε)
  obtain ⟨M, hM⟩ := (mk_le_mk_iff (x := const 0)).mp h _ (half_pos hε)
  refine ⟨max N M, fun n hn => ?_⟩
  have a := (hN n (Nat.le_trans (Nat.le_max_left _ _) hn)).2
  have b : (0 : Fraction) ≤ x.at_ n + ε * (1 / 2) := hM n (Nat.le_trans (Nat.le_max_right _ _) hn)
  obtain ⟨s1, s2⟩ := rule_spec d n (x.at_ n)
  rw [powRun_at, powRun_at] at a
  rw [powRun_at]
  change (rule d n (x.at_ n) + ((n + 1 : Nat) : Fraction)⁻¹) ^ (d + 1) - rule d n (x.at_ n) ^ (d + 1) ≤ _ at a
  show rule d n (x.at_ n) ^ (d + 1) - x.at_ n ≤ ε ∧ x.at_ n - rule d n (x.at_ n) ^ (d + 1) ≤ ε
  have e := half_add ε; have hp := half_pos hε
  have up : x.at_ n ≤ above (x.at_ n) ∧ above (x.at_ n) ≤ x.at_ n + ε * (1 / 2) := by
    unfold above; split <;> rename_i k
    · exact ⟨OrderedFieldFacts.le_refl, by constructive_linarith⟩
    · exact ⟨OrderedFieldFacts.le_of_lt (lt_of_not_le k), b⟩
  generalize (rule d n (x.at_ n) + ((n + 1 : Nat) : Fraction)⁻¹) ^ (d + 1) = P at *
  generalize rule d n (x.at_ n) ^ (d + 1) = Q at *; generalize above (x.at_ n) = A at *
  generalize ε * (1 / 2) = u at *
  constructor <;> constructive_linarith

/-- The square root's square. -/
theorem root_mul_self {a : ConstructiveReal} (h : 0 ≤ a) : root 1 a * root 1 a = a := by
  have r := root_pow 1 h
  rwa [show root 1 a ^ (1 + 1) = root 1 a * root 1 a by show 1 * root 1 a * root 1 a = _; constructive_ring] at r

theorem root_nonneg (d : Nat) (a : ConstructiveReal) : 0 ≤ root d a := by
  induction a using ind
  exact mk_le_mk ⟨0, fun n _ => rule_nonneg d n _⟩

end ConstructiveReal

end RealityCheck
