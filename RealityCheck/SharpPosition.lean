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

/-- Level m with spin b. -/
def level (b : Bool) (m : Nat) : Levels := mk
  { amp := fun b' n => if b' = b then spot m n else 0
    top := m + 1
    ends := fun b' n h => by
      show (if b' = b then spot m n else 0) = 0
      split
      · exact spot_off fun e => Nat.lt_irrefl m (e ▸ h)
      · rfl }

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
  have t : ∀ n, term { amp := fun b' n => if b' = b then spot m n else 0, top := m + 1, ends := fun b' n h => by
      show (if b' = b then spot m n else 0) = 0
      split
      · exact spot_off fun e => Nat.lt_irrefl m (e ▸ h)
      · rfl } s n = ofScalar (weight n) * (conj (spot m n) * s.amp b n) := by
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

end Levels
end RealityCheck.Oscillator
