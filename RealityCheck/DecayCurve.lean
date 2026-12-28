import RealityCheck.TameCurve
import RealityCheck.SmoothCurves
import RealityCheck.ExponentialDecay

/-!
# The rate alone fixes the decay curve, without choice

Any curve that is 1 at time 0 and changes, evenly over a stretch around it, at the rate −Γ times itself is e^(−Γt) there
(`decay_only`), whatever the sign of Γ and on both sides of time 0: decay and growth, later and earlier, by one argument. The picture:
undo the decay as it goes, by stretching the curve by e^(Γt). What the curve loses in each short time the stretching gives back, so
the product is level (`undone_is_level`), and it is 1 at time 0.

The slope is asked evenly over the stretch (`Area.EvenSlope`): one bound for all of it. The exponential has it (`tame_exp`).
`ExponentialDecay.survival_only` starts from no memory and one tick instead; here only the slope is asked.

Known mathematics. On the constructive reals; core Lean only, no choice.
-/

namespace RealityCheck.DecayCurve

open Lean.Grind Constructive ConstructiveOrderedField ConstructiveReal Slope Area TameCurve ExponentialDecay
local notation "R" => ConstructiveReal

/-- **A step of any length up to C**: e^x is within a fixed multiple of x² of 1 + x, for every x between −C and C. For a short step by
the first terms of the series, for a long one because x² is already past a half. -/
theorem exp_step {x C : R} (hC : 0 ≤ C) (up : x ≤ C) (down : -C ≤ x) :
    Within (exp x) (1 + x) (2 * (exp C + 1 + C) * (x * x)) := by
  have o : (0 : R) ≤ 1 := le_of_lt zero_lt_one
  have two0 : (0 : R) ≤ 2 := le_of_lt two_pos
  have sq := mul_self_nonneg x
  have eC := le_of_lt (exp_pos C)
  have K0 : 0 ≤ exp C + 1 + C := add_nonneg (add_nonneg eC o) hC
  rcases lt_or_lt (lt_of_eq_add (a := (1 : R)) (b := 2) (c := 1) (by constructive_ring) zero_lt_one) (2 * (x * x)) with long | short
  · -- a long step: both sides are within e^C + 1 + C of each other
    have high := exp_le_exp up
    have low := le_of_lt (exp_pos x)
    have more := mul_nonneg K0 (le_iff_sub_nonneg.mp (le_of_lt long))
    have u := le_iff_sub_nonneg.mp up; have d := le_iff_sub_nonneg.mp down; have h := le_iff_sub_nonneg.mp high
    generalize exp x = v at *; generalize exp C = w at *
    exact ⟨le_of_eq_add (c := (w - v) + (x - -C) + 1 + 1 + ((w + 1 + C) * (2 * (x * x) - 1))) (by constructive_ring)
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg h d) o) o) more),
      le_of_eq_add (c := v + w + (C - x) + ((w + 1 + C) * (2 * (x * x) - 1))) (by constructive_ring)
        (add_nonneg (add_nonneg (add_nonneg low eC) u) more)⟩
  · -- a short step: the series' own bound
    have x1 : x * x ≤ 1 := (mul_le_mul_left two_pos).mp (by
      rw [show (2 : R) * 1 = 2 by constructive_ring]; exact le_of_lt short)
    obtain ⟨a, b⟩ := within_of_mul_self_le sq (SmoothCurves.exp_miss x1)
    have room : x * x ≤ 2 * (exp C + 1 + C) * (x * x) :=
      le_of_eq_add (c := (2 * exp C + 1 + 2 * C) * (x * x)) (by constructive_ring)
        (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg two0 eC) o) (mul_nonneg two0 hC)) sq)
    have near : Within (exp x) (1 + x) (x * x) :=
      ⟨le_of_eq_add (c := x * x - (exp x - (1 + x))) (by constructive_ring) (le_iff_sub_nonneg.mp a),
        le_of_eq_add (c := exp x - (1 + x) - -(x * x)) (by constructive_ring) (le_iff_sub_nonneg.mp b)⟩
    exact near.wider room

/-- **The exponential e^(kt) is tame, with slope k·e^(kt)**, for any k. -/
theorem tame_exp (k : R) : Tame (fun t => exp (k * t)) (fun t => k * exp (k * t)) := by
  intro L L0
  have k0 : 0 ≤ k * k + 1 := add_nonneg (mul_self_nonneg k) (le_of_lt zero_lt_one)
  obtain ⟨C, eC⟩ : ∃ C, C = (k * k + 1) * (L + L) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [eC]; exact mul_nonneg k0 (add_nonneg L0 L0)
  have e0 := le_of_lt (exp_pos C)
  -- k times a place or a step on the stretch is between −C and C
  have fits : ∀ z, z ≤ L + L → -(L + L) ≤ z → k * z ≤ C ∧ -C ≤ k * z := fun z hi lo => by
    have w := (within_zero_iff.mpr (y := z) (M := L + L) ⟨hi, lo⟩).scaled k
    rw [show k * (0 : R) = 0 by constructive_ring, ← eC] at w
    exact within_zero_iff.mp w
  have K0 : 0 ≤ 2 * (exp C + 1 + C) := mul_nonneg (le_of_lt two_pos) (add_nonneg (add_nonneg e0 (le_of_lt zero_lt_one)) C0)
  refine tame_of_rate (M := exp C * (2 * (exp C + 1 + C) * (k * k))) (stretch L0) (mul_nonneg e0 (mul_nonneg K0 (mul_self_nonneg k)))
    fun x y lx xy yl => ?_
  have h0 := le_iff_sub_nonneg.mp xy
  have xl := le_trans xy yl
  have step := fits (y - x)
    (le_of_eq_add (c := (L - y) + (x - -L)) (by constructive_ring) (add_nonneg (le_iff_sub_nonneg.mp yl) (le_iff_sub_nonneg.mp lx)))
    (le_of_eq_add (c := (y - x) + (L + L)) (by constructive_ring) (add_nonneg h0 (add_nonneg L0 L0)))
  have place := fits x (le_trans xl (le_of_eq_add rfl L0))
    (le_trans (le_of_eq_add (c := L) (by constructive_ring) L0) lx)
  have high := exp_le_exp place.1
  have low : -exp C ≤ exp (k * x) :=
    le_trans (le_of_eq_add (c := exp C) (by constructive_ring) e0) (le_of_lt (exp_pos _))
  have s := (exp_step C0 step.1 step.2).times high low
  rw [← exp_add, show k * x + k * (y - x) = k * y by constructive_ring] at s
  show Within (exp (k * y)) (exp (k * x) + (y - x) * (k * exp (k * x))) _
  generalize exp (k * x) = p at *; generalize exp (k * y) = q at *; generalize exp C = w at *
  rw [show p * (1 + k * (y - x)) = p + (y - x) * (k * p) by constructive_ring,
    show w * (2 * (w + 1 + C) * (k * (y - x) * (k * (y - x)))) = w * (2 * (w + 1 + C) * (k * k)) * ((y - x) * (y - x)) by
      constructive_ring] at s
  exact s

/-- **Undone as it goes, the curve is level**: S(t)·e^(Γt) is the same at the two ends of any stretch over which S has the even slope
−Γ·S. -/
theorem undone_is_level {S : R → R} {Γ a b M : R} (hab : a ≤ b) (hM : 0 ≤ M) (even : EvenSlope S (fun t => -Γ * S t) a b M) :
    S b * exp (Γ * b) = S a * exp (Γ * a) := by
  obtain ⟨N, N0, flat, _⟩ := (tame_of_rate hab hM even).mul hab ((tame_exp Γ).on a b)
  have none : (fun t => -Γ * S t * exp (Γ * t) + S t * (Γ * exp (Γ * t))) = fun _ => (0 : R) := funext fun t => by
    show -Γ * S t * exp (Γ * t) + S t * (Γ * exp (Γ * t)) = 0; constructive_ring
  exact level_of_no_slope exists_whole_above (F := fun t => S t * exp (Γ * t)) hab N0 (by rw [← none]; exact flat)

/-- **The rate alone fixes the curve**: a curve that is 1 at time 0 and has the even slope −Γ·S over a stretch from a to b with 0 in it is
e^(−Γt) everywhere on the stretch. Γ above 0 is decay and below 0 growth. Familiar form: S′ = −Γ·S with S(0) = 1 has one solution. -/
theorem decay_only {S : R → R} {Γ a b M : R} (ha : a ≤ 0) (hb : 0 ≤ b) (hM : 0 ≤ M) (start : S 0 = 1)
    (even : EvenSlope S (fun t => -Γ * S t) a b M) {t : R} (at_ : a ≤ t) (tb : t ≤ b) : S t = survival Γ t := by
  have go : ∀ c, a ≤ c → c ≤ b → S c * exp (Γ * c) = S a * exp (Γ * a) := fun c ac cb =>
    undone_is_level ac hM fun x y ax xy yc => even x y ax xy (le_trans yc cb)
  have one : S t * exp (Γ * t) = 1 := by
    rw [go t at_ tb, ← go 0 ha hb, start, show Γ * 0 = 0 by constructive_ring, exp_zero]; constructive_ring
  calc S t = S t * (exp (Γ * t) * exp (-(Γ * t))) := by rw [exp_mul_exp_neg]; constructive_ring
    _ = S t * exp (Γ * t) * exp (-(Γ * t)) := by constructive_ring
    _ = survival Γ t := by rw [one]; show 1 * exp (-(Γ * t)) = exp (-(Γ * t)); constructive_ring

end RealityCheck.DecayCurve
