import RealityCheck.Oscillator
import RealityCheck.WholeRoot

/-!
# Position alone can be made as sharp as you like, on exact fractions

A wave is sharp in position when multiplying by x barely lengthens it. The picture: the narrowest wave would be a spike at
x = 0, and x sends a spike to nothing. In oscillator levels that means a mix of |0⟩, |2⟩, |4⟩, … on which every step up is
cancelled by the step down from the next even level. Cut the mix off after K terms (`squeeze K`) and only the last step up
is left over, a single level (`x_squeeze`). Then average the cut-offs for K = 0 … M − 1 (`spike M`): the leftovers sit on
M different levels, at right angles to each other, so the leftover length grows like M^(3/2) while the average itself
grows like M. For M = L² the squared ratio is at most 1/L (`spike_sharp`).

A state must have length exactly 1, and the average's length is a fraction whose root usually isn't. So a little of the
ground level with the *other* spin is mixed in: with r close to one over the length N^(1/2) and q = r²N, the weights
2r/(1 + q) and (1 − q)/(1 + q) make the length exactly 1, by the identity 4q + (1 − q)² = (1 + q)² that also gives the
whole-number right triangles (`sharp`).

Known mathematics (truncated squeezed states; the rational points of a circle). Core Lean only, no choice.
-/

namespace RealityCheck.Oscillator

open Lean.Grind Constructive Cx

local notation "C" => Cx Fraction

namespace Levels
open Mix

/-! ## Single levels -/

/-- 1 on level m, 0 elsewhere. -/
def spot (m n : Nat) : C := if n = m then 1 else 0

theorem spot_self (m : Nat) : spot m m = 1 := ite_eq_left rfl
theorem spot_off {m n : Nat} (h : n ≠ m) : spot m n = 0 := ite_eq_right h
theorem spot_succ (m n : Nat) : spot (m + 1) (n + 1) = spot m n := by
  unfold spot
  if h : n = m then rw [ite_eq_left h, ite_eq_left (congrArg (· + 1) h)]
  else rw [ite_eq_right h, ite_eq_right fun e => h (Nat.succ.inj e)]
theorem spot_num (m n : Nat) : ofScalar ((n : Fraction) + 1) * spot m n = ofScalar ((m : Fraction) + 1) * spot m n := by
  if h : n = m then rw [h] else rw [spot_off h]; constructive_ring

def levelMix (b : Bool) (m : Nat) : Mix where
  amp b' n := if b' = b then spot m n else 0
  top := m + 1
  ends b' n h := by
    split
    · exact spot_off fun e => Nat.lt_irrefl m (e ▸ h)
    · rfl

/-- Level m with spin b. -/
def level (b : Bool) (m : Nat) : Levels := mk (levelMix b m)

theorem level_amp (b : Bool) (m : Nat) (b' : Bool) (n : Nat) : (level b m).amp b' n = if b' = b then spot m n else 0 := rfl
theorem add_amp (s t : Levels) (b : Bool) (n : Nat) : (add s t).amp b n = s.amp b n + t.amp b n := by
  induction s using ind; induction t using ind; rfl
theorem smul_amp (a : C) (s : Levels) (b : Bool) (n : Nat) : (smul a s).amp b n = a * s.amp b n := by
  induction s using ind; rfl
theorem x_amp (s : Levels) (b : Bool) (n : Nat) :
    (x s).amp b n = ofScalar ((n : Fraction) + 1) * s.amp b (n + 1) + below (s.amp b) n := by
  induction s using ind; rfl

theorem x_add (s t : Levels) : x (add s t) = add (x s) (x t) := ext fun b n => by
  rw [add_amp, x_amp, x_amp, x_amp, add_amp]
  cases n with
  | zero => show _ + 0 = _ + 0 + (_ + 0); constructive_ring
  | succ n => show _ + (add s t).amp b n = _ + s.amp b n + (_ + t.amp b n); rw [add_amp]; constructive_ring
theorem x_smul (a : C) (s : Levels) : x (smul a s) = smul a (x s) := ext fun b n => by
  rw [smul_amp, x_amp, x_amp, smul_amp]
  cases n with
  | zero => show _ + 0 = _ * (_ + 0); constructive_ring
  | succ n => show _ + (smul a s).amp b n = _ * (_ + s.amp b n); rw [smul_amp]; constructive_ring

/-- x on the ground level only steps up. -/
theorem x_ground (b : Bool) : x (level b 0) = level b 1 := ext fun b' n => by
  rw [x_amp, level_amp, level_amp]
  if h : b' = b then
    rw [ite_eq_left h, ite_eq_left h, spot_off (Nat.succ_ne_zero n)]
    cases n with
    | zero => show _ * 0 + 0 = _; rw [spot_off (show 0 ≠ 1 from fun e => Nat.noConfusion e)]; constructive_ring
    | succ n =>
      show _ * 0 + (level b 0).amp b' n = _; rw [level_amp, ite_eq_left h, spot_succ]; constructive_ring
  else
    rw [ite_eq_right h, ite_eq_right h]
    cases n with
    | zero => show _ * 0 + 0 = (0 : C); constructive_ring
    | succ n => show _ * 0 + (level b 0).amp b' n = (0 : C); rw [level_amp, ite_eq_right h]; constructive_ring

/-- x on a level steps down, times the level's number, and up. -/
theorem x_level (b : Bool) (m : Nat) :
    x (level b (m + 1)) = add (smul (ofScalar ((m : Fraction) + 1)) (level b m)) (level b (m + 2)) := ext fun b' n => by
  rw [x_amp, add_amp, smul_amp, level_amp, level_amp, level_amp]
  if h : b' = b then
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, spot_succ, spot_num]
    cases n with
    | zero => show _ + 0 = _; rw [spot_off (show 0 ≠ m + 2 from fun e => Nat.noConfusion e)]
    | succ n => show _ + (level b (m + 1)).amp b' n = _; rw [level_amp, ite_eq_left h, spot_succ (m + 1) n]
  else
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    cases n with
    | zero => show _ * 0 + 0 = _ * (0 : C) + 0; constructive_ring
    | succ n => show _ * 0 + (level b (m + 1)).amp b' n = _ * (0 : C) + 0; rw [level_amp, ite_eq_right h]; constructive_ring

/-- The inner product with a level reads off that amplitude, times the level's length. -/
theorem level_inner (b : Bool) (m : Nat) (s : Levels) : inner (level b m) s = ofScalar (weight m) * s.amp b m := by
  induction s using ind with | h s =>
  show sum _ m + _ = _ * s.amp b m
  have zero : ∀ (F : Nat → C), (∀ k, k < m → F k = 0) → sum F m = 0 := fun F h =>
    (sum_congr h).trans (sum_stop (f := fun _ => 0) (M := 0) (fun _ _ => rfl) (Nat.zero_le m))
  have t : ∀ n, term (levelMix b m) s n = ofScalar (weight n) * (conj (spot m n) * s.amp b n) := by
    intro n
    show ofScalar (weight n) * (conj (if true = b then spot m n else 0) * s.amp true n
      + conj (if false = b then spot m n else 0) * s.amp false n) = _
    have z : conj (0 : C) = 0 := rfl
    cases b
    · rw [ite_eq_right (show ¬ true = false from fun e => Bool.noConfusion e), ite_eq_left rfl, z]; constructive_ring
    · rw [ite_eq_right (show ¬ false = true from fun e => Bool.noConfusion e), ite_eq_left rfl, z]; constructive_ring
  rw [zero, t, spot_self, show conj (1 : C) = 1 from ext' rfl (by decide +kernel)]
  · constructive_ring
  · intro k hk
    rw [t, spot_off (Nat.ne_of_lt hk), show conj (0 : C) = 0 from rfl]; constructive_ring

theorem inner_zero (s : Levels) : inner s zero = 0 := by
  induction s using ind with | h s => exact (Mix.inner_right s Mix.zero (Nat.zero_le 0))

/-- The squared length of a state. -/
def len (s : Levels) : Fraction := (inner s s).re

theorem len_nonneg (s : Levels) : 0 ≤ len s := product.inner_nonneg s

theorem len_level (b : Bool) (m : Nat) : len (level b m) = weight m := by
  unfold len
  rw [level_inner, level_amp, ite_eq_left rfl, spot_self]
  show weight m * 1 - 0 * 0 = _; constructive_ring

theorem len_mix (a c : C) (s t : Levels) :
    len (add (smul a s) (smul c t)) = normSq a * len s + normSq c * len t + 2 * (conj a * c * inner s t).re :=
  product.combo a c s t

/-- A mix's squared length is at most twice the two parts' added up. -/
theorem len_mix_le (a c : C) (s t : Levels) :
    len (add (smul a s) (smul c t)) ≤ 2 * (normSq a * len s) + 2 * (normSq c * len t) := by
  have h := len_nonneg (add (smul a s) (smul (-c) t))
  rw [len_mix, normSq_neg] at h
  rw [len_mix]
  have e : (conj a * -c * inner s t).re = -(conj a * c * inner s t).re := by
    rw [show conj a * -c * inner s t = -(conj a * c * inner s t) by constructive_ring]; rfl
  rw [e] at h
  constructive_linarith

theorem smul_one (s : Levels) : smul 1 s = s := ext fun b n => by rw [smul_amp]; constructive_ring

/-- Adding a level that a state has none of adds its length. -/
theorem len_add_level (s : Levels) (a : Fraction) (b : Bool) (m : Nat) (h : s.amp b m = 0) :
    len (add s (smul (ofScalar a) (level b m))) = len s + a * a * weight m := by
  have z : inner s (level b m) = 0 := by
    rw [show inner s (level b m) = conj (inner (level b m) s) from product.inner_conj _ _, level_inner, h,
      show ofScalar (weight m) * (0 : C) = 0 by constructive_ring]; rfl
  have k := len_mix 1 (ofScalar a) s (level b m)
  rw [smul_one, z, normSq_one, normSq_ofScalar, len_level] at k
  rw [k, show conj 1 * ofScalar a * (0 : C) = 0 by constructive_ring, zero_re]; constructive_ring

/-! ## The squeezed mixes -/

/-- The weight on |2k⟩: (−1)ᵏ/(2ᵏ k!), so that one step's down cancels the last one's up. -/
def step : Nat → Fraction
  | 0 => 1
  | k + 1 => -(step k) * (((2 * k + 1 : Nat) : Fraction) + 1)⁻¹

theorem step_cancel (k : Nat) : step (k + 1) * (((2 * k + 1 : Nat) : Fraction) + 1) = -(step k) := by
  show -(step k) * _⁻¹ * _ = _
  rw [OrderedFieldFacts.mul_assoc, OrderedFieldFacts.mul_comm _⁻¹,
    OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (step_pos _)), OrderedFieldFacts.mul_one]

/-- The squeezed mix cut off after |2k⟩, spin up. -/
def squeeze : Nat → Levels
  | 0 => level true 0
  | k + 1 => add (squeeze k) (smul (ofScalar (step (k + 1))) (level true (2 * k + 2)))

/-- **Only the last step up is left over**: x·squeeze k = step k·|2k + 1⟩. -/
theorem x_squeeze : ∀ k, x (squeeze k) = smul (ofScalar (step k)) (level true (2 * k + 1))
  | 0 => (x_ground true).trans (smul_one _).symm
  | k + 1 => by
    show x (add (squeeze k) (smul _ (level true (2 * k + 2)))) = smul _ (level true (2 * k + 3))
    rw [x_add, x_smul, x_level, x_squeeze k]
    refine ext fun b n => ?_
    simp only [add_amp, smul_amp]
    rw [show ofScalar (step k) = -(ofScalar (step (k + 1)) * ofScalar (((2 * k + 1 : Nat) : Fraction) + 1)) from
      ext' (by have := step_cancel k; simp; constructive_linarith) (by simp; constructive_ring)]
    constructive_ring

/-- The leftover's squared length, (2k + 1)!/(2ᵏ k!)². -/
def left (k : Nat) : Fraction := step k * step k * weight (2 * k + 1)

theorem left_nonneg (k : Nat) : 0 ≤ left k :=
  OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_self_nonneg _) (OrderedFieldFacts.le_of_lt (weight_pos _))

/-- It grows no faster than the root of 2k + 1. -/
theorem left_sq : ∀ k : Nat, left k * left k ≤ 2 * (k : Fraction) + 1
  | 0 => by decide +kernel
  | k + 1 => by
    have ih := left_sq k
    have c := step_cancel k
    have e1 : ((2 * k + 1 : Nat) : Fraction) = 2 * (k : Fraction) + 1 := by
      rw [Fraction.natCast_succ, show ((2 * k : Nat) : Fraction) = (2 : Nat) * (k : Fraction) from OrderedFieldFacts.natCast_mul 2 k]
      rfl
    have e2 : ((k + 1 : Nat) : Fraction) = (k : Fraction) + 1 := Fraction.natCast_succ k
    have e3 : left (k + 1) * (2 * (k : Fraction) + 2) = left k * (2 * (k : Fraction) + 3) := by
      show step (k + 1) * step (k + 1) * (weight (2 * k + 1) * (((2 * k + 1 : Nat) : Fraction) + 1)
        * (((2 * k + 2 : Nat) : Fraction) + 1)) * _ = step k * step k * weight (2 * k + 1) * _
      rw [show ((2 * k + 2 : Nat) : Fraction) = ((2 * k + 1 : Nat) : Fraction) + 1 from Fraction.natCast_succ _]
      have d : step k = -(step (k + 1) * (((2 * k + 1 : Nat) : Fraction) + 1)) := by rw [c]; constructive_ring
      rw [d, e1]; constructive_ring
    have k0 : (0 : Fraction) ≤ (k : Fraction) := OrderedFieldFacts.natCast_nonneg
    rw [e2]
    generalize left (k + 1) = b at *; generalize left k = a at *; generalize (k : Fraction) = t at *
    -- b²(2t + 2)² = a²(2t + 3)² ≤ (2t + 1)(2t + 3)² ≤ (2t + 3)(2t + 2)²
    have p2 : 0 < (2 * t + 2) * (2 * t + 2) := OrderedFieldFacts.mul_pos (by constructive_linarith) (by constructive_linarith)
    have p3 : 0 ≤ 2 * t + 3 := by constructive_linarith
    have h1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right ih (OrderedFieldFacts.mul_nonneg p3 p3)
    refine OrderedFieldFacts.le_of_mul_le_mul_right ?_ p2
    calc b * b * ((2 * t + 2) * (2 * t + 2)) = (b * (2 * t + 2)) * (b * (2 * t + 2)) := by constructive_ring
      _ = a * a * ((2 * t + 3) * (2 * t + 3)) := by rw [e3]; constructive_ring
      _ ≤ (2 * t + 1) * ((2 * t + 3) * (2 * t + 3)) := h1
      _ ≤ (2 * (t + 1) + 1) * ((2 * t + 2) * (2 * t + 2)) := by
        rw [show (2 * (t + 1) + 1) * ((2 * t + 2) * (2 * t + 2))
          = (2 * t + 1) * ((2 * t + 3) * (2 * t + 3)) + (2 * t + 3) by constructive_ring]
        generalize (2 * t + 1) * ((2 * t + 3) * (2 * t + 3)) = X; constructive_linarith

/-- The cut-offs k = 0 … M − 1 added up. -/
def spike : Nat → Levels
  | 0 => zero
  | M + 1 => add (spike M) (squeeze M)

/-- Each cut-off has weight 1 on the ground level and none on spin down. -/
theorem squeeze_ground : ∀ k, (squeeze k).amp true 0 = 1
  | 0 => rfl
  | k + 1 => by
    show (add (squeeze k) _).amp true 0 = 1
    rw [add_amp, smul_amp, level_amp, ite_eq_left rfl, squeeze_ground k, spot_off (fun e => Nat.noConfusion e)]; constructive_ring
theorem squeeze_down : ∀ k n, (squeeze k).amp false n = 0
  | 0, n => by show (level true 0).amp false n = 0; rw [level_amp, ite_eq_right (show ¬ false = true from fun e => Bool.noConfusion e)]
  | k + 1, n => by
    show (add (squeeze k) _).amp false n = 0
    rw [add_amp, smul_amp, level_amp, ite_eq_right (show ¬ false = true from fun e => Bool.noConfusion e), squeeze_down k]; constructive_ring

theorem spike_ground : ∀ M : Nat, (spike M).amp true 0 = ofScalar (M : Fraction)
  | 0 => rfl
  | M + 1 => by
    show (add (spike M) (squeeze M)).amp true 0 = _
    rw [add_amp, spike_ground M, squeeze_ground, Fraction.natCast_succ]
    exact ext' rfl (show (0 : Fraction) + 0 = 0 by decide +kernel)
theorem spike_down : ∀ M n, (spike M).amp false n = 0
  | 0, _ => rfl
  | M + 1, n => by
    show (add (spike M) (squeeze M)).amp false n = 0
    rw [add_amp, spike_down M, squeeze_down]; constructive_ring

/-- x on the sum has nothing on levels past the last leftover. -/
theorem x_spike_ends : ∀ M n, 2 * M + 1 ≤ n → (x (spike M)).amp true n = 0
  | 0, n, _ => by
    rw [x_amp]; show ofScalar _ * (0 : C) + below (fun _ => 0) n = 0
    cases n <;> (show _ * (0 : C) + 0 = 0; constructive_ring)
  | M + 1, n, h => by
    show (x (add (spike M) (squeeze M))).amp true n = 0
    have h : 2 * M + 1 + 2 ≤ n := h
    rw [x_add, add_amp, x_squeeze, smul_amp, level_amp, ite_eq_left rfl,
      x_spike_ends M n (Nat.le_trans (Nat.le_add_right _ 2) h),
      spot_off (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h))]
    constructive_ring

/-- The leftovers are at right angles, so their squared lengths add. -/
theorem len_x_spike (M : Nat) : len (x (spike (M + 1))) = len (x (spike M)) + left M := by
  show len (x (add (spike M) (squeeze M))) = _
  rw [x_add, x_squeeze, len_add_level _ _ _ _ (x_spike_ends M _ (Nat.le_refl _))]; rfl

/-- 2L times the leftover's squared length is at most M·L² + M², for every L. -/
theorem len_x_spike_le (L : Fraction) : ∀ M : Nat,
    2 * L * len (x (spike M)) ≤ (M : Fraction) * (L * L) + (M : Fraction) * (M : Fraction)
  | 0 => by
    have e : x zero = zero := ext fun b n => by
      rw [x_amp]; show ofScalar _ * (0 : C) + below (fun _ => 0) n = 0
      cases n <;> (show _ * (0 : C) + 0 = 0; constructive_ring)
    show 2 * L * len (x zero) ≤ 0 * (L * L) + 0 * 0
    rw [e, show len zero = 0 from rfl]; constructive_linarith
  | M + 1 => by
    have ih := len_x_spike_le L M
    have h := left_sq M
    have s := OrderedFieldFacts.mul_self_nonneg (L - left M)
    rw [len_x_spike, Fraction.natCast_succ]
    generalize len (x (spike M)) = T at *; generalize left M = t at *; generalize (M : Fraction) = m at *
    rw [show (L - t) * (L - t) = L * L - 2 * L * t + t * t by constructive_ring] at s
    rw [show 2 * L * (T + t) = 2 * L * T + 2 * L * t by constructive_ring,
      show (m + 1) * (L * L) + (m + 1) * (m + 1) = m * (L * L) + m * m + (L * L + (2 * m + 1)) by constructive_ring]
    generalize 2 * L * T = X at *; generalize 2 * L * t = Y at *; generalize m * (L * L) = Z at *
    generalize m * m = W at *; generalize L * L = V at *; generalize t * t = U at *
    constructive_linarith

/-- The sum itself has squared length at least M². -/
theorem len_spike (M : Nat) : (M : Fraction) * (M : Fraction) ≤ len (spike M) := by
  have h := product.cauchy_schwarz (level true 0) (spike M)
  have e : inner (level true 0) (spike M) = ofScalar (M : Fraction) := by
    rw [level_inner, spike_ground, show ofScalar (weight 0) = (1 : C) from rfl]; constructive_ring
  have h : normSq (inner (level true 0) (spike M)) ≤ len (level true 0) * len (spike M) := h
  rw [e, normSq_ofScalar, len_level, show weight 0 = 1 from rfl, OrderedFieldFacts.one_mul] at h
  exact h

/-- **The squeeze**: with M = L² cut-offs, L times ‖x v‖² is at most ‖v‖². -/
theorem spike_sharp (L : Nat) : (L : Fraction) * len (x (spike (L * L))) ≤ len (spike (L * L)) := by
  have a := len_x_spike_le (L : Fraction) (L * L)
  have b := len_spike (L * L)
  have e : ((L * L : Nat) : Fraction) = (L : Fraction) * (L : Fraction) := OrderedFieldFacts.natCast_mul L L
  rw [e] at a b
  generalize (L : Fraction) = l at *
  generalize len (x (spike (L * L))) = T at *; generalize len (spike (L * L)) = N at *
  generalize l * l * (l * l) = W at *
  rw [show 2 * l * T = 2 * (l * T) by constructive_ring] at a
  generalize l * T = Y at *; constructive_linarith

/-! ## A state of length exactly 1 -/

/-- **Position can be made as sharp as you like**: for every η > 0 a state of length exactly 1 with ‖x s‖² ≤ η. -/
theorem sharp (η : Fraction) (hη : 0 < η) : ∃ s, inner s s = 1 ∧ len (x s) ≤ η := by
  -- L cut-offs with 4 ≤ η·L
  obtain ⟨L, hL⟩ := OrderedFieldFacts.WholeNumbersUnbounded.exists_nat_ge (4 * η⁻¹)
  have hL4 : 4 ≤ η * (L : Fraction) := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hL (OrderedFieldFacts.le_of_lt hη)
    rwa [show η * (4 * η⁻¹) = 4 * (η * η⁻¹) by constructive_ring,
      OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hη), OrderedFieldFacts.mul_one] at this
  have hL1 : (1 : Fraction) ≤ (L : Fraction) := by
    cases L with
    | zero =>
      rw [show ((0 : Nat) : Fraction) = 0 from rfl, OrderedFieldFacts.mul_zero] at hL4
      exact absurd hL4 (by decide +kernel)
    | succ L =>
      rw [Fraction.natCast_succ]; have : (0 : Fraction) ≤ (L : Fraction) := OrderedFieldFacts.natCast_nonneg
      constructive_linarith
  have hS := spike_sharp L
  have hN : 1 ≤ len (spike (L * L)) := by
    have h := len_spike (L * L)
    rw [show ((L * L : Nat) : Fraction) = (L : Fraction) * (L : Fraction) from OrderedFieldFacts.natCast_mul L L] at h
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_right hL1 (show (0 : Fraction) ≤ (L : Fraction) by constructive_linarith)
    have a : 1 ≤ (L : Fraction) * (L : Fraction) := by rw [OrderedFieldFacts.one_mul] at a; exact OrderedFieldFacts.le_trans hL1 a
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_right a (show (0 : Fraction) ≤ (L : Fraction) * (L : Fraction) by constructive_linarith)
    rw [OrderedFieldFacts.one_mul] at b
    exact OrderedFieldFacts.le_trans a (OrderedFieldFacts.le_trans b h)
  have hX := len_nonneg (x (spike (L * L)))
  have ho : inner (level false 0) (spike (L * L)) = 0 := by rw [level_inner, spike_down]; constructive_ring
  have hu := product.self_eq
  generalize spike (L * L) = v at *
  -- r close to 1/√N
  have Np : 0 < len v := by constructive_linarith
  have hy := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt Np)
  have yp := OrderedFieldFacts.inv_pos_of_pos Np
  have y1 : (len v)⁻¹ ≤ 1 := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right hN (OrderedFieldFacts.le_of_lt yp)
    rwa [OrderedFieldFacts.one_mul, hy] at this
  obtain ⟨K, hK⟩ := WholeRoot.step_small (OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos hη yp)
    (show (0 : Fraction) < 1 / 12 by decide +kernel))
  have hK := hK K (Nat.le_refl _)
  have r0 := WholeRoot.rule_nonneg 1 K (len v)⁻¹
  obtain ⟨r1, r2⟩ := WholeRoot.rule_spec 1 K (len v)⁻¹
  have hp := WholeRoot.part_pos K
  have hp1 : ((K + 1 : Nat) : Fraction)⁻¹ ≤ 1 := by
    have h : (1 : Fraction) ≤ ((K + 1 : Nat) : Fraction) := by
      rw [Fraction.natCast_succ]; have : (0 : Fraction) ≤ (K : Fraction) := OrderedFieldFacts.natCast_nonneg
      constructive_linarith
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h (OrderedFieldFacts.le_of_lt hp)
    rwa [OrderedFieldFacts.one_mul, WholeRoot.part_inv] at this
  rw [show WholeRoot.above (len v)⁻¹ = (len v)⁻¹ from ite_eq_left (OrderedFieldFacts.le_of_lt yp)] at r1 r2
  have sq : ∀ z : Fraction, z ^ (1 + 1) = z * z := fun z => by
    show 1 * z * z = z * z; rw [OrderedFieldFacts.one_mul]
  rw [sq] at r1 r2
  generalize WholeRoot.rule 1 K (len v)⁻¹ = r at *
  generalize ((K + 1 : Nat) : Fraction)⁻¹ = h at *
  have e12 : 12 * (η * (len v)⁻¹ * (1 / 12)) = η * (len v)⁻¹ := by
    rw [show 12 * (η * (len v)⁻¹ * (1 / 12)) = 12 * (1 / 12) * (η * (len v)⁻¹) by constructive_ring,
      show (12 : Fraction) * (1 / 12) = 1 by decide +kernel, OrderedFieldFacts.one_mul]
  have hs := len_mix
  have hle := len_mix_le
  -- q = r²N, between 1 − η/4 and 1
  have q0 : 0 ≤ r * r * len v := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_self_nonneg r) (OrderedFieldFacts.le_of_lt Np)
  have q1 : r * r * len v ≤ 1 := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right r1 (OrderedFieldFacts.le_of_lt Np)
    rwa [OrderedFieldFacts.mul_comm (len v)⁻¹, hy] at this
  have rle : r ≤ 1 := by
    if k : r ≤ 1 then exact k
    else
      have k := OrderedFieldFacts.lt_of_not_le k
      have a := OrderedFieldFacts.mul_lt_mul_of_pos_right k (OrderedFieldFacts.lt_of_lt_of_le OrderedFieldFacts.zero_lt_one (OrderedFieldFacts.le_of_lt k))
      rw [OrderedFieldFacts.one_mul] at a
      generalize r * r = R at *
      exact absurd (OrderedFieldFacts.lt_irrefl r) (fun c => c (by constructive_linarith))
  have q2 : 4 * (1 - r * r * len v) ≤ η := by
    have a := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hp) (OrderedFieldFacts.sub_nonneg_of_le rle)
    have b := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hp) (OrderedFieldFacts.sub_nonneg_of_le hp1)
    have c : (len v)⁻¹ - r * r ≤ 3 * h := by
      rw [show (r + h) * (r + h) = r * r + 3 * h - 2 * (h * (1 - r)) - h * (1 - h) by constructive_ring] at r2
      generalize h * (1 - r) = A at *; generalize h * (1 - h) = B at *; generalize r * r = R at *
      constructive_linarith
    have d := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 4 * ((len v)⁻¹ - r * r) ≤ η * (len v)⁻¹ by
      rw [← e12]; generalize η * (len v)⁻¹ * (1 / 12) = Z at *; constructive_linarith) (OrderedFieldFacts.le_of_lt Np)
    rwa [show len v * (4 * ((len v)⁻¹ - r * r)) = 4 * (len v * (len v)⁻¹ - r * r * len v) by constructive_ring,
      show len v * (η * (len v)⁻¹) = η * (len v * (len v)⁻¹) by constructive_ring, hy, OrderedFieldFacts.mul_one] at d
  -- the weights
  have g1 := OrderedFieldFacts.mul_inv_cancel (1 + r * r * len v) (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have gp := OrderedFieldFacts.inv_pos_of_pos (show 0 < 1 + r * r * len v by constructive_linarith)
  generalize (1 + r * r * len v)⁻¹ = g at *
  -- the squared weights: 1 = α² + β²N
  have unit : (1 - r * r * len v) * g * ((1 - r * r * len v) * g) + 2 * r * g * (2 * r * g) * len v = 1 := by
    calc _ = (1 + r * r * len v) * g * ((1 + r * r * len v) * g) := by constructive_ring
      _ = 1 := by rw [g1, OrderedFieldFacts.one_mul]
  refine ⟨add (smul (ofScalar ((1 - r * r * len v) * g)) (level false 0)) (smul (ofScalar (2 * r * g)) v), ?_, ?_⟩
  · refine (hu _).trans ?_
    show ofScalar (len _) = 1
    rw [hs, ho, normSq_ofScalar, normSq_ofScalar, len_level,
      show conj (ofScalar ((1 - r * r * len v) * g)) * ofScalar (2 * r * g) * (0 : C) = 0 by constructive_ring, zero_re,
      show weight 0 = 1 from rfl]
    refine ext' ?_ rfl
    show _ * 1 + _ + 2 * 0 = (1 : Fraction)
    exact Eq.trans (by constructive_ring) unit
  · rw [x_add, x_smul, x_smul, x_ground]
    refine OrderedFieldFacts.le_trans (hle _ _ _ _) ?_
    rw [normSq_ofScalar, normSq_ofScalar, len_level, show weight 1 = 1 by decide +kernel, OrderedFieldFacts.mul_one]
    -- α² ≤ α ≤ 1 − q ≤ η/4
    have a0 : 0 ≤ (1 - r * r * len v) * g :=
      OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.sub_nonneg_of_le q1) (OrderedFieldFacts.le_of_lt gp)
    have a1 : (1 - r * r * len v) * g + (1 - r * r * len v) * g * (r * r * len v) = 1 - r * r * len v := by
      calc _ = (1 - r * r * len v) * ((1 + r * r * len v) * g) := by constructive_ring
        _ = _ := by rw [g1, OrderedFieldFacts.mul_one]
    have a2 := OrderedFieldFacts.mul_nonneg a0 q0
    have b0 := OrderedFieldFacts.mul_self_nonneg (2 * r * g)
    -- L·β²X ≤ β²N ≤ 1 and 4 ≤ ηL
    have b1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left hS b0
    have b2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right hL4 (OrderedFieldFacts.mul_nonneg b0 hX)
    have asq := OrderedFieldFacts.mul_self_nonneg ((1 - r * r * len v) * g)
    generalize r * r * len v = q at *
    generalize (1 - q) * g = α at *
    generalize 2 * r * g * (2 * r * g) = β at *
    generalize len (x v) = X at *; generalize len v = N at *; generalize (L : Fraction) = l at *
    have a3 : α * α ≤ α := by
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show α ≤ 1 by generalize α * q = A at *; constructive_linarith) a0
      rwa [OrderedFieldFacts.mul_one] at this
    have b3 : η * (β * (l * X)) ≤ η * 1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left
      (by generalize β * (l * X) = Y at *; generalize β * N = Z at *; generalize α * α = A at *; constructive_linarith)
      (OrderedFieldFacts.le_of_lt hη)
    rw [OrderedFieldFacts.mul_one] at b3
    rw [show η * l * (β * X) = η * (β * (l * X)) by constructive_ring] at b2
    generalize η * (β * (l * X)) = Y at *; generalize β * X = Z at *; generalize α * α = A at *; generalize α * q = B at *
    constructive_linarith

end Levels
end RealityCheck.Oscillator
