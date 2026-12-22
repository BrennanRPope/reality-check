import RealityCheck.Uncertainty
import RealityCheck.Fraction

/-!
# A spin ½ on a line, on exact fractions: waves as finite mixes of oscillator levels

Quantum mechanics needs a space of waves where position and momentum act. Every wave can be built from the energy levels
of a mass on a spring, |0⟩, |1⟩, |2⟩, …, and on those levels position and momentum only step up and down
(Dirac, Principles of Quantum Mechanics, 1930, §34; Heisenberg's matrices, 1925):

  down|n⟩ = n·|n−1⟩,  up|n⟩ = |n+1⟩,  x = down + up,  p = (i/2)(up − down),  with ⟨n|n⟩ = n!.

Keeping n! as the length of a level, instead of dividing by its root, leaves only whole numbers in the steps, so a finite
mix of levels with fraction weights stays one when x or p acts. Here a state (`Levels`) is such a mix for each of the two
spin values. Units: ħ = 1, and x is measured in lengths in which the ground state has squared spread 1.

What follows, with no real numbers and no choice:

- the inner product has its four rules (`product`), x and p are symmetric (`x_symm`, `p_symm`), and
  ⟨xs|ps⟩ − ⟨ps|xs⟩ = i·⟨s|s⟩ (`gap`), because down after up is up after down plus one (`down_up`);
- so the uncertainty bound holds in every unit state (`uncertainty`, from `Uncertainty.lean`).

`SharpPosition.lean` shows that position alone can be made as sharp as you like. Known mathematics. Core Lean only.
-/

namespace RealityCheck.Oscillator

open Lean.Grind Constructive Cx

local notation "C" => Cx Fraction

/-! ## Finite sums -/

/-- f 0 + f 1 + … + f (n − 1). -/
def sum (f : Nat → C) : Nat → C
  | 0 => 0
  | n + 1 => sum f n + f n

theorem sum_congr {f g : Nat → C} : ∀ {n}, (∀ k, k < n → f k = g k) → sum f n = sum g n
  | 0, _ => rfl
  | n + 1, h => by
    show sum f n + f n = sum g n + g n
    rw [sum_congr fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)]

theorem sum_add (f g : Nat → C) : ∀ n, sum (fun k => f k + g k) n = sum f n + sum g n
  | 0 => by show (0 : C) = 0 + 0; constructive_ring
  | n + 1 => by
    show sum (fun k => f k + g k) n + (f n + g n) = sum f n + f n + (sum g n + g n)
    rw [sum_add f g n]; constructive_ring

theorem sum_mul (a : C) (f : Nat → C) : ∀ n, sum (fun k => a * f k) n = a * sum f n
  | 0 => by show (0 : C) = a * 0; constructive_ring
  | n + 1 => by
    show sum (fun k => a * f k) n + a * f n = a * (sum f n + f n)
    rw [sum_mul a f n]; constructive_ring

theorem sum_conj (f : Nat → C) : ∀ n, sum (fun k => conj (f k)) n = conj (sum f n)
  | 0 => rfl
  | n + 1 => by
    show sum (fun k => conj (f k)) n + conj (f n) = conj (sum f n + f n)
    rw [sum_conj f n, InnerProduct.conj_add]

/-- Terms that are zero past M add nothing. -/
theorem sum_stop {f : Nat → C} {M : Nat} (h : ∀ n, M ≤ n → f n = 0) : ∀ {N}, M ≤ N → sum f N = sum f M := by
  intro N hN
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction j with
  | zero => rfl
  | succ j ih =>
    show sum f (M + j) + f (M + j) = _
    rw [ih, h _ (Nat.le_add_right M j)]; constructive_ring

/-- The first term taken out. -/
theorem sum_shift (f : Nat → C) : ∀ n, sum f (n + 1) = f 0 + sum (fun k => f (k + 1)) n
  | 0 => by show (0 : C) + f 0 = f 0 + 0; constructive_ring
  | n + 1 => by
    show sum f (n + 1) + f (n + 1) = f 0 + (sum (fun k => f (k + 1)) n + f (n + 1))
    rw [sum_shift f n]; constructive_ring

theorem sum_nonneg {f : Nat → C} (h : ∀ k, 0 ≤ (f k).re) : ∀ n, 0 ≤ (sum f n).re
  | 0 => OrderedFieldFacts.le_refl
  | n + 1 => OrderedFieldFacts.add_nonneg (sum_nonneg h n) (h n)

/-! ## The states -/

/-- An amplitude for each spin value (`true` is up) on each level, zero from some level on. -/
structure Mix where
  amp : Bool → Nat → C
  top : Nat
  ends : ∀ b n, top ≤ n → amp b n = 0

namespace Mix

/-- Two mixes are one state when their amplitudes agree (wherever each says it ends). -/
def Same (s t : Mix) : Prop := ∀ b n, s.amp b n = t.amp b n
def setoid : Setoid Mix := ⟨Same, fun _ _ _ => rfl, fun h b n => (h b n).symm, fun h k b n => (h b n).trans (k b n)⟩

/-- A level's length, n!. -/
def weight : Nat → Fraction
  | 0 => 1
  | n + 1 => weight n * ((n : Fraction) + 1)

theorem step_pos (n : Nat) : (0 : Fraction) < (n : Fraction) + 1 := by
  have : (0 : Fraction) ≤ (n : Fraction) := OrderedFieldFacts.natCast_nonneg
  constructive_linarith

theorem weight_pos : ∀ n, 0 < weight n
  | 0 => OrderedFieldFacts.zero_lt_one
  | n + 1 => OrderedFieldFacts.mul_pos (weight_pos n) (step_pos n)

/-- What one level adds to the inner product. -/
def term (s t : Mix) (n : Nat) : C :=
  ofScalar (weight n) * (conj (s.amp true n) * t.amp true n + conj (s.amp false n) * t.amp false n)

theorem term_left {s t : Mix} {n : Nat} (h : s.top ≤ n) : term s t n = 0 := by
  unfold term; rw [s.ends _ _ h, s.ends _ _ h, show conj (0 : C) = 0 from rfl]; constructive_ring
theorem term_right {s t : Mix} {n : Nat} (h : t.top ≤ n) : term s t n = 0 := by
  unfold term; rw [t.ends _ _ h, t.ends _ _ h]; constructive_ring

def inner (s t : Mix) : C := sum (term s t) s.top

/-- The inner product may be summed as far as you like past the end of either state. -/
theorem inner_left (s t : Mix) {N : Nat} (h : s.top ≤ N) : inner s t = sum (term s t) N :=
  (sum_stop (fun _ hn => term_left hn) h).symm
theorem inner_right (s t : Mix) {N : Nat} (h : t.top ≤ N) : inner s t = sum (term s t) N := by
  rw [inner_left s t (Nat.le_add_right s.top N)]
  exact sum_stop (fun n hn => term_right (Nat.le_trans h hn)) (Nat.le_add_left N s.top)

theorem inner_congr {s s' t t' : Mix} (hs : Same s s') (ht : Same t t') : inner s t = inner s' t' := by
  rw [inner_left s t (Nat.le_add_right s.top s'.top), inner_left s' t' (Nat.le_add_left s'.top s.top)]
  exact sum_congr fun n _ => by unfold term; rw [hs, hs, ht, ht]

def zero : Mix := ⟨fun _ _ => 0, 0, fun _ _ _ => rfl⟩
def add (s t : Mix) : Mix where
  amp b n := s.amp b n + t.amp b n
  top := s.top + t.top
  ends b n h := by
    rw [s.ends b n (Nat.le_trans (Nat.le_add_right _ _) h), t.ends b n (Nat.le_trans (Nat.le_add_left _ _) h)]
    constructive_ring
def smul (a : C) (s : Mix) : Mix where
  amp b n := a * s.amp b n
  top := s.top
  ends b n h := by rw [s.ends b n h]; constructive_ring
/-- One level down: the amplitude on |n⟩ comes from |n+1⟩, times n + 1. -/
def down (s : Mix) : Mix where
  amp b n := ofScalar ((n : Fraction) + 1) * s.amp b (n + 1)
  top := s.top
  ends b n h := by rw [s.ends b (n + 1) (Nat.le_succ_of_le h)]; constructive_ring
/-- The amplitude one level below, and none below the ground. -/
def below (f : Nat → C) : Nat → C
  | 0 => 0
  | n + 1 => f n
/-- One level up. -/
def up (s : Mix) : Mix where
  amp b := below (s.amp b)
  top := s.top + 1
  ends b n h := by
    cases n with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ n => exact s.ends b n (Nat.le_of_succ_le_succ h)
/-- A spin measured along a direction, or turned: a two-by-two table acting on every level alike. -/
def onSpin (m : Bool → Bool → C) (s : Mix) : Mix where
  amp b n := m b true * s.amp true n + m b false * s.amp false n
  top := s.top
  ends b n h := by rw [s.ends _ _ h, s.ends _ _ h]; constructive_ring

/-- **Stepping down is the mirror of stepping up**: ⟨s|down t⟩ = ⟨up s|t⟩. -/
theorem down_symm (s t : Mix) : inner s (down t) = inner (up s) t := by
  rw [inner_left (up s) t (Nat.le_refl _)]
  show _ = sum (term (up s) t) (s.top + 1)
  rw [sum_shift]
  have z : term (up s) t 0 = 0 := by
    show ofScalar (weight 0) * (conj 0 * t.amp true 0 + conj 0 * t.amp false 0) = 0
    rw [show conj (0 : C) = 0 from rfl]; constructive_ring
  rw [z]
  have e : sum (term s (down t)) s.top = sum (fun k => term (up s) t (k + 1)) s.top := sum_congr fun n _ => by
    show ofScalar (weight n) * (conj (s.amp true n) * (ofScalar ((n : Fraction) + 1) * t.amp true (n + 1))
        + conj (s.amp false n) * (ofScalar ((n : Fraction) + 1) * t.amp false (n + 1)))
      = ofScalar (weight n * ((n : Fraction) + 1)) * (conj (s.amp true n) * t.amp true (n + 1)
        + conj (s.amp false n) * t.amp false (n + 1))
    rw [show ofScalar (weight n * ((n : Fraction) + 1)) = ofScalar (weight n) * ofScalar ((n : Fraction) + 1) from
      ext' (by simp; constructive_ring) (by simp; constructive_ring)]
    constructive_ring
  show sum _ s.top = _
  rw [e]; constructive_ring

end Mix

/-- **The states**: finite mixes of a spin's levels. -/
def Levels : Type := Quotient Mix.setoid

namespace Levels
open Mix

def mk (s : Mix) : Levels := Quotient.mk _ s
theorem ind {P : Levels → Prop} (h : ∀ s, P (mk s)) (s : Levels) : P s := Quotient.ind h s
theorem sound {s t : Mix} (h : Same s t) : mk s = mk t := Quotient.sound h

/-- The amplitude for spin b on level n. -/
def amp (s : Levels) (b : Bool) (n : Nat) : C := Quotient.lift (fun s : Mix => s.amp b n) (fun _ _ (h : Same _ _) => h b n) s
theorem ext {s t : Levels} (h : ∀ b n, s.amp b n = t.amp b n) : s = t := by
  induction s using ind; induction t using ind; exact sound h

def zero : Levels := mk Mix.zero
def add : Levels → Levels → Levels :=
  Quotient.lift₂ (fun s t => mk (s.add t)) fun _ _ _ _ h k => sound fun b n => by
    show _ + _ = _ + _; rw [h b n, k b n]
def smul (a : C) : Levels → Levels :=
  Quotient.lift (fun s => mk (s.smul a)) fun _ _ h => sound fun b n => congrArg (a * ·) (h b n)
def inner : Levels → Levels → C := Quotient.lift₂ Mix.inner fun _ _ _ _ h k => inner_congr h k
def down : Levels → Levels :=
  Quotient.lift (fun s => mk s.down) fun _ _ h => sound fun b n => congrArg (_ * ·) (h b (n + 1))
def up : Levels → Levels :=
  Quotient.lift (fun s => mk s.up) fun _ _ h => sound fun b n => by
    cases n with
    | zero => rfl
    | succ n => exact h b n
def onSpin (m : Bool → Bool → C) : Levels → Levels :=
  Quotient.lift (fun s => mk (s.onSpin m)) fun _ _ h => sound fun b n => by
    show _ * _ + _ * _ = _ * _ + _ * _; rw [h true n, h false n]

/-- The inner product, with its four rules. -/
def product : InnerProduct Fraction Levels where
  add := add
  smul := smul
  inner := inner
  inner_add s t u := by
    induction s using ind with | h s => induction t using ind with | h t => induction u using ind with | h u =>
    show sum (term s (t.add u)) s.top = sum (term s t) s.top + sum (term s u) s.top
    rw [← sum_add]; refine sum_congr fun n _ => ?_
    show ofScalar _ * (_ * (_ + _) + _ * (_ + _)) = ofScalar _ * _ + ofScalar _ * _; constructive_ring
  inner_smul s a t := by
    induction s using ind with | h s => induction t using ind with | h t =>
    show sum (term s (t.smul a)) s.top = a * sum (term s t) s.top
    rw [← sum_mul]; refine sum_congr fun n _ => ?_
    show ofScalar _ * (_ * (_ * _) + _ * (_ * _)) = _ * (ofScalar _ * _); constructive_ring
  inner_conj s t := by
    induction s using ind with | h s => induction t using ind with | h t =>
    show Mix.inner t s = conj (sum (term s t) s.top)
    rw [Mix.inner_right t s (Nat.le_refl _), ← sum_conj]; refine sum_congr fun n _ => ?_
    unfold term
    rw [InnerProduct.conj_mul, InnerProduct.conj_add, InnerProduct.conj_mul, InnerProduct.conj_mul,
      InnerProduct.conj_conj, InnerProduct.conj_conj, show conj (ofScalar (weight n)) = ofScalar (weight n) from
        ext' (by simp) (by simp; constructive_ring)]
    constructive_ring
  inner_nonneg s := by
    induction s using ind with | h s =>
    refine sum_nonneg (fun n => ?_) s.top
    have a := normSq_nonneg (s.amp true n); have b := normSq_nonneg (s.amp false n)
    have e : (term s s n).re = weight n * (normSq (s.amp true n) + normSq (s.amp false n)) := by
      unfold term normSq; simp; constructive_ring
    rw [e]
    exact OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt (weight_pos n)) (OrderedFieldFacts.add_nonneg a b)

theorem down_symm (s t : Levels) : inner s (down t) = inner (up s) t := by
  induction s using ind; induction t using ind; exact Mix.down_symm _ _
theorem up_symm (s t : Levels) : inner s (up t) = inner (down s) t :=
  (product.inner_conj (up t) s).trans ((congrArg conj (down_symm t s).symm).trans (product.inner_conj t (down s)).symm)

/-- **Down after up is up after down, plus the state itself.** -/
theorem down_up (s : Levels) : down (up s) = add (up (down s)) s := by
  induction s using ind with | h s =>
  refine sound fun b n => ?_
  cases n with
  | zero => show ofScalar (((0 : Nat) : Fraction) + 1) * s.amp b 0 = 0 + s.amp b 0
            rw [show ofScalar (((0 : Nat) : Fraction) + 1) = (1 : C) from ext' (by decide +kernel) rfl]; constructive_ring
  | succ n =>
    show ofScalar (((n + 1 : Nat) : Fraction) + 1) * s.amp b (n + 1)
      = ofScalar ((n : Fraction) + 1) * s.amp b (n + 1) + s.amp b (n + 1)
    rw [show ((n + 1 : Nat) : Fraction) = (n : Fraction) + 1 from Fraction.natCast_succ n,
      show ofScalar ((n : Fraction) + 1 + 1) = ofScalar ((n : Fraction) + 1) + 1 from
        ext' (by simp [one_re]) (by simp [one_im]; constructive_ring)]
    constructive_ring

/-! ## Position and momentum -/

def halfI : C := ⟨0, 1 / 2⟩

/-- Position: down + up. -/
def x (s : Levels) : Levels := add (down s) (up s)
/-- Momentum: (i/2)(up − down), with ħ = 1. -/
def p (s : Levels) : Levels := smul halfI (add (up s) (smul (-1) (down s)))

theorem inner_add (s t u : Levels) : inner s (add t u) = inner s t + inner s u := product.inner_add s t u
theorem inner_smul (s : Levels) (a : C) (t : Levels) : inner s (smul a t) = a * inner s t := product.inner_smul s a t
theorem add_inner (s t u : Levels) : inner (add s t) u = inner s u + inner t u := product.add_inner s t u
theorem smul_inner (a : C) (s u : Levels) : inner (smul a s) u = conj a * inner s u := product.smul_inner a s u

theorem x_symm (s t : Levels) : inner s (x t) = inner (x s) t := by
  unfold x; rw [inner_add, add_inner, down_symm, up_symm]; constructive_ring
theorem p_symm (s t : Levels) : inner s (p t) = inner (p s) t := by
  unfold p
  rw [inner_smul, inner_add, inner_smul, smul_inner, add_inner, smul_inner, down_symm, up_symm,
    show conj halfI = -halfI from ext' (by decide +kernel) (by decide +kernel), show conj (-1 : C) = -1 from
      ext' (by decide +kernel) (by decide +kernel)]
  constructive_ring

/-- An observable's mean is a plain number. -/
theorem mean_im {f : Levels → Levels} (h : ∀ s t, inner s (f t) = inner (f s) t) (s : Levels) : (inner s (f s)).im = 0 := by
  have e := congrArg Cx.im ((h s s).trans (product.inner_conj s (f s)))
  have e : (inner s (f s)).im = -(inner s (f s)).im := e
  constructive_linarith

/-- **⟨xs|ps⟩ − ⟨ps|xs⟩ = i·⟨s|s⟩.** -/
theorem gap (s : Levels) : inner (x s) (p s) - inner (p s) (x s) = I * inner s s := by
  have c : inner (up s) (up s) = inner (down s) (down s) + inner s s := by
    rw [← down_symm, down_up, inner_add, up_symm]
  unfold x p
  simp only [inner_add, inner_smul, add_inner, smul_inner]
  rw [c, show conj halfI = -halfI from ext' (by decide +kernel) (by decide +kernel), show conj (-1 : C) = -1 from
      ext' (by decide +kernel) (by decide +kernel), show (I : C) = halfI + halfI from ext' (by decide +kernel) (by decide +kernel)]
  constructive_ring

/-- **The uncertainty bound** in every unit state: 1 ≤ 4·(spread of x)²·(spread of p)², with ħ = 1. -/
theorem uncertainty (s : Levels) (unit : inner s s = 1) :
    1 ≤ 4 * ((inner (product.off (x s) s) (product.off (x s) s)).re * (inner (product.off (p s) s) (product.off (p s) s)).re) := by
  have h := product.robertson s (x s) (p s) 1 unit (mean_im x_symm s) (mean_im p_symm s) ((gap s).trans (by rw [unit]; rfl))
  rw [show (1 : Fraction) * 1 = 1 by decide +kernel] at h
  exact h

end Levels
end RealityCheck.Oscillator
