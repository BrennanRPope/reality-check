import RealityCheck.ExponentialDecay
import RealityCheck.Slope
import RealityCheck.Turning

/-!
# The slopes of growth and of turning, without choice

The exponential is as steep as it is high, and a turning hand moves at right angles to where it points. The picture for both:
take a short step h. Growing for a time r + h is growing for r and then for h, so near r the curve is its own copy near 0, stretched
by its height at r; and near 0 it is 1 + h, to within h². Turning is the same with the hand's place in place of the height.

- `hasSlope_exp`: the slope of eʳ is eʳ.
- `hasSlope_cos`, `hasSlope_sin`: the slopes of cosine and sine are −sin and cos. The two misses are the parts of one short miss,
  turned; turning keeps lengths, so one bound serves both.
- `survival_slope`: a decaying sample falls at the rate Γ times what is left, S′ = −Γ·S.
- `wave_momentum`: a plane wave e^(ikx) has slope i·k times itself, so −i times its slope is k times the wave. That is what
  carrying momentum k (times ħ) means; round a ring, with x the angle, it is angular momentum about the axis.

Everything rests on `ConstructiveReal.exp_add` and `turn_add`, with the first-order bounds at 0 (`exp_near_zero`, `turn_tick`).
Known mathematics. On the constructive reals; core Lean only, no choice.
-/

namespace RealityCheck.SmoothCurves

open Lean.Grind Constructive ConstructiveOrderedField ConstructiveReal Slope

local notation "R" => ConstructiveReal

/-! ## The size of a number -/

/-- **How big a number is**, whichever its sign: the root of its square. Nothing asks which side of 0 the number is on. -/
theorem exists_size (x : R) : ∃ e, 0 ≤ e ∧ e * e = x * x ∧ x ≤ e ∧ -e ≤ x := by
  have n := root_nonneg 1 (x * x)
  have r := root_pow 1 (mul_self_nonneg x)
  rw [show root 1 (x * x) ^ (1 + 1) = root 1 (x * x) * root 1 (x * x) by
    show 1 * root 1 (x * x) * root 1 (x * x) = _; constructive_ring] at r
  obtain ⟨up, down⟩ := within_of_mul_self_le n (le_of_eq r.symm)
  exact ⟨_, n, r, up, down⟩

/-- The same for a number whose square is at most 1: its size is at most 1 too. -/
theorem exists_short_size {x : R} (h : x * x ≤ 1) : ∃ e, 0 ≤ e ∧ e ≤ 1 ∧ e * e = x * x ∧ x ≤ e ∧ -e ≤ x := by
  obtain ⟨e, e0, ee, up, down⟩ := exists_size x
  refine ⟨e, e0, le_of_mul_self_le (le_of_lt zero_lt_one) ?_, ee, up, down⟩
  rw [ee, show (1 : R) * 1 = 1 by constructive_ring]; exact h

/-- u within w of v, said with a square. -/
theorem miss_of_bounds {u v w : R} (up : u ≤ v + w) (down : v + -w ≤ u) : (u - v) * (u - v) ≤ w * w := by
  refine mul_self_le_of_within (le_iff_sub_nonneg.mpr ?_) (le_iff_sub_nonneg.mpr ?_)
  · have := le_iff_sub_nonneg.mp up
    rwa [show v + w - u = w - (u - v) by constructive_ring] at this
  · have := le_iff_sub_nonneg.mp down
    rwa [show u - (v + -w) = u - v - -w by constructive_ring] at this

/-! ## The exponential -/

/-- Near 0 the exponential is 1 + x, to within x². -/
theorem exp_miss {x : R} (h : x * x ≤ 1) : (exp x - (1 + x)) * (exp x - (1 + x)) ≤ x * x * (x * x) := by
  obtain ⟨e, e0, e1, ee, up, down⟩ := exists_short_size h
  obtain ⟨a, b⟩ := exp_near_zero e0 e1 up down
  rw [← ee]; exact miss_of_bounds a b

/-- **The exponential is as steep as it is high.** In plain words: what grows at a rate equal to its size keeps doing so. Formally,
the slope of e^y at r is eʳ. -/
theorem hasSlope_exp (r : R) : HasSlope exp r (exp r) := by
  refine hasSlope_of_close (M := exp r * exp r) (mul_self_nonneg _) (D := 1) zero_lt_one fun y hy => ?_
  have e : exp y = exp r * exp (y - r) := by rw [← exp_add]; exact congrArg exp (by constructive_ring)
  have c := exp_miss (le_of_lt hy)
  rw [e]
  generalize exp (y - r) = u at c ⊢; generalize exp r = A; generalize y - r = h at c ⊢
  exact le_of_eq_add (c := A * A * (h * h * (h * h) - (u - (1 + h)) * (u - (1 + h)))) (by constructive_ring)
    (mul_nonneg (mul_self_nonneg A) (le_iff_sub_nonneg.mp c))

/-- **A decaying sample falls at the rate Γ times what is left**: the slope of S(t) = e^(−Γt) is −Γ·S(t), for any rate and at any
time. -/
theorem survival_slope (Γ t : R) :
    HasSlope (ExponentialDecay.survival Γ) t (-(Γ * ExponentialDecay.survival Γ t)) := by
  have h := (hasSlope_exp (-Γ * t + 0)).along_line
  have e : ∀ y, exp (-Γ * y + 0) = ExponentialDecay.survival Γ y := fun y => by
    show exp (-Γ * y + 0) = exp (-(Γ * y))
    exact congrArg exp (by constructive_ring)
  rw [show (fun y => exp (-Γ * y + 0)) = ExponentialDecay.survival Γ from funext e, e t,
    show ExponentialDecay.survival Γ t * -Γ = -(Γ * ExponentialDecay.survival Γ t) by constructive_ring] at h
  exact h

/-! ## Cosine and sine -/

/-- Near 0 the hand is at 1 + ix, to within x² each way. -/
theorem turn_miss {x : R} (h : x * x ≤ 1) :
    (cos x - 1) * (cos x - 1) ≤ x * x * (x * x) ∧ (sin x - x) * (sin x - x) ≤ x * x * (x * x) := by
  obtain ⟨e, e0, e1, ee, up, down⟩ := exists_short_size h
  obtain ⟨⟨a, b⟩, c, d⟩ := turn_tick e0 e1 up down
  rw [← ee]; exact ⟨miss_of_bounds a b, miss_of_bounds c d⟩

/-- Turning keeps lengths: two misses, each with a square at most H, turned by a hand (c, s) of length 1, have squares at most
2H. -/
theorem turned_miss {c s a b H : R} (one : c * c + s * s = 1) (ha : a * a ≤ H) (hb : b * b ≤ H) :
    (c * a - s * b) * (c * a - s * b) ≤ 2 * H ∧ (c * b + s * a) * (c * b + s * a) ≤ 2 * H := by
  have ha := le_iff_sub_nonneg.mp ha; have hb := le_iff_sub_nonneg.mp hb
  have both : 2 * H = (H - a * a) + (H - b * b) + (c * c + s * s) * (a * a + b * b) := by rw [one]; constructive_ring
  constructor
  · exact le_of_eq_add (c := (H - a * a) + (H - b * b) + (c * b + s * a) * (c * b + s * a))
      (by rw [both]; constructive_ring) (add_nonneg (add_nonneg ha hb) (mul_self_nonneg _))
  · exact le_of_eq_add (c := (H - a * a) + (H - b * b) + (c * a - s * b) * (c * a - s * b))
      (by rw [both]; constructive_ring) (add_nonneg (add_nonneg ha hb) (mul_self_nonneg _))

/-- What the hand misses its straight line by, after a step from r to y: the short miss at 0, turned by r. -/
theorem turn_step {r y : R} (hy : (y - r) * (y - r) < 1) :
    (cos y - cos r - -sin r * (y - r)) * (cos y - cos r - -sin r * (y - r))
        ≤ 2 * ((y - r) * (y - r) * ((y - r) * (y - r))) ∧
      (sin y - sin r - cos r * (y - r)) * (sin y - sin r - cos r * (y - r))
        ≤ 2 * ((y - r) * (y - r) * ((y - r) * (y - r))) := by
  have ec : cos y = cos r * cos (y - r) - sin r * sin (y - r) := by
    rw [← cos_add]; exact congrArg cos (by constructive_ring)
  have es : sin y = cos r * sin (y - r) + sin r * cos (y - r) := by
    rw [← sin_add]; exact congrArg sin (by constructive_ring)
  have one : cos r * cos r + sin r * sin r = 1 := normSq_turn r
  obtain ⟨a, b⟩ := turn_miss (le_of_lt hy)
  obtain ⟨p, q⟩ := turned_miss one a b
  rw [ec, es]
  generalize cos (y - r) = u at *; generalize sin (y - r) = v at *
  generalize cos r = c at *; generalize sin r = s at *; generalize y - r = h at *
  constructor
  · rwa [show c * u - s * v - c - -s * h = c * (u - 1) - s * (v - h) by constructive_ring]
  · rwa [show c * v + s * u - s - c * h = c * (v - h) + s * (u - 1) by constructive_ring]

/-- The slope of cosine is −sin. -/
theorem hasSlope_cos (r : R) : HasSlope cos r (-sin r) :=
  hasSlope_of_close (M := 2) (le_of_lt two_pos) (D := 1) zero_lt_one fun _ hy => (turn_step hy).1

/-- The slope of sine is cos. -/
theorem hasSlope_sin (r : R) : HasSlope sin r (cos r) :=
  hasSlope_of_close (M := 2) (le_of_lt two_pos) (D := 1) zero_lt_one fun _ hy => (turn_step hy).2

/-! ## A plane wave carries its wave number as momentum -/

/-- **The slope of a wave with two parts**: each part has the matching part of s as its slope. Familiar name: the derivative of a
complex-valued function of a real variable. -/
def WaveSlope (w : R → Cx R) (x : R) (s : Cx R) : Prop :=
  HasSlope (fun y => (w y).re) x s.re ∧ HasSlope (fun y => (w y).im) x s.im

/-- A wave has only one slope at a point. -/
theorem WaveSlope.unique {w : R → Cx R} {x : R} {s s' : Cx R} (h : WaveSlope w x s) (h' : WaveSlope w x s') : s = s' :=
  Cx.ext' (h.1.unique h'.1) (h.2.unique h'.2)

/-- A plane wave e^(ikx): the hand that turns k times as fast as x grows. -/
def wave (k x : R) : Cx R := turn (k * x)

/-- **A plane wave's slope is i·k times the wave.** -/
theorem wave_slope (k x : R) : WaveSlope (wave k) x (Cx.I * Cx.ofScalar k * wave k x) := by
  have line : ∀ y : R, k * y + 0 = k * y := fun y => by constructive_ring
  have c := (hasSlope_cos (k * x + 0)).along_line
  have s := (hasSlope_sin (k * x + 0)).along_line
  rw [show (fun y => cos (k * y + 0)) = fun y => cos (k * y) from funext fun y => congrArg cos (line y), line x] at c
  rw [show (fun y => sin (k * y + 0)) = fun y => sin (k * y) from funext fun y => congrArg sin (line y), line x] at s
  constructor
  · show HasSlope (fun y => cos (k * y)) x ((0 * k - 1 * 0) * cos (k * x) - (0 * 0 + 1 * k) * sin (k * x))
    rwa [show (0 * k - 1 * 0) * cos (k * x) - (0 * 0 + 1 * k) * sin (k * x) = -sin (k * x) * k by constructive_ring]
  · show HasSlope (fun y => sin (k * y)) x ((0 * k - 1 * 0) * sin (k * x) + (0 * 0 + 1 * k) * cos (k * x))
    rwa [show (0 * k - 1 * 0) * sin (k * x) + (0 * 0 + 1 * k) * cos (k * x) = cos (k * x) * k by constructive_ring]

/-- **A plane wave carries momentum k**: −i times its slope is k times the wave, at every place. -/
theorem wave_momentum (k x : R) :
    ∃ s, WaveSlope (wave k) x s ∧ -Cx.I * s = Cx.ofScalar k * wave k x := by
  refine ⟨_, wave_slope k x, ?_⟩
  rw [show -Cx.I * (Cx.I * Cx.ofScalar k * wave k x) = -(Cx.I * Cx.I) * (Cx.ofScalar k * wave k x) by constructive_ring,
    Cx.I_mul_I]
  constructive_ring

end RealityCheck.SmoothCurves
