import RealityCheck.TameCurve
import RealityCheck.SmoothCurves
import RealityCheck.ExponentialDecay

/-!
# The rate alone fixes the decay curve, without choice

Any curve that changes, evenly over a stretch around time 0, at the rate −Γ times itself is its value at time 0 times e^(−Γt) there
(`decay_only`), whatever the sign of Γ and on both sides of time 0: decay and growth, later and earlier, by one argument. The picture:
run the curve forwards and e^(−Γt) backwards at once. What one loses the other gains, so their product is level, and its two ends
compare the two curves (`TameCurve.ratio_of_same_rate`).

On any numbers that have a whole number above each, two curves that start together and fall at the same rate, not below 0, stay together
(`same_fall`), wherever they start. The picture there: run them side by side in short ticks; each tick keeps the same share of both, so
only the ticks' tiny misses can part them.

The slope is measured evenly over the stretch (`Area.EvenSlope`): one bound for all of it, as Bishop asks, and a little more, a miss of
at most M times the step's square. The exponential has it for any rate (`tame_exp`). For Γ not below 0 the survival curve
has it from time 0 on with the bound 2Γ², however long the stretch (`survival_even`). `ExponentialDecay.survival_only` starts from no
memory and one tick instead; here only the slope is asked.

Known mathematics. On the constructive reals, but for `same_fall`; core Lean only, no choice.
-/

namespace RealityCheck.DecayCurve

open Lean.Grind Constructive ConstructiveOrderedField Slope Area

section Any
variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

/-- **Two curves that start together and fall at the same rate stay together.** In plain words: each short tick keeps the same share
of both, so only the ticks' tiny misses can part them, and those add up to nothing. Formally, on numbers with a whole number above
each, S and T with S(0) = T(0) and the even slopes −Γ·S and −Γ·T over the stretch from 0 to b, Γ not below 0, agree at b. On the
constructive reals `decay_only` gives this for a rate of either sign. -/
theorem same_fall (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {S T : α → α} {Γ b M M' : α} (hΓ : 0 ≤ Γ) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hM' : 0 ≤ M') (start : S 0 = T 0) (hS : EvenSlope S (fun t => -(Γ * S t)) 0 b M)
    (hT : EvenSlope T (fun t => -(Γ * T t)) 0 b M') : S b = T b := by
  refine eq_of_within fun ε hε => ?_
  have C0 : 0 ≤ (M + M') * b := mul_nonneg (add_nonneg hM hM') hb
  obtain ⟨g, g0, g1, gε⟩ := exists_below_both zero_lt_one hε
  obtain ⟨η, η0, fits⟩ := exists_share g0 (add_nonneg C0 hΓ)
  obtain ⟨n, h, h0, hh, fill⟩ := ExponentialDecay.SteadyDecay.exists_ticks above hb η0
  have fill : (n : α) * h = b - 0 := fill.trans (show b = b - 0 by constructive_ring)
  -- the ticks are short: both Γh and all the misses together stay under g
  have short : ((M + M') * b + Γ) * h ≤ g :=
    le_trans (le_of_eq_add (c := ((M + M') * b + Γ) * (η - h)) (by constructive_ring)
      (mul_nonneg (add_nonneg C0 hΓ) (le_of_lt (lt_iff_sub_pos.mp hh)))) fits
  have share : 0 ≤ 1 - Γ * h := le_iff_sub_nonneg.mp
    (le_trans (le_of_eq_add (c := (M + M') * b * h) (by constructive_ring) (mul_nonneg C0 h0)) (le_trans short (le_of_lt g1)))
  have up : 1 - Γ * h ≤ 1 := le_of_eq_add (c := Γ * h) (by constructive_ring) (mul_nonneg hΓ h0)
  have down : -1 ≤ 1 - Γ * h := le_of_eq_add (c := 1 + (1 - Γ * h)) (by constructive_ring) (add_nonneg (le_of_lt zero_lt_one) share)
  have gap : ∀ k : Nat, k ≤ n → Within (S (stop 0 h k)) (T (stop 0 h k)) ((k : α) * ((M + M') * (h * h))) := fun k => by
    induction k with
    | zero =>
      intro _
      rw [stop_zero]
      refine Within.of_eq start (le_of_eq ?_)
      rw [Semiring.natCast_zero]; constructive_ring
    | succ k ih =>
      intro hk
      have here := (stop_inside h0 fill (Nat.le_of_lt hk)).1
      have next := (stop_inside h0 fill hk).2
      have go : stop 0 h k ≤ stop 0 h (k + 1) := by rw [stop_succ]; exact le_of_eq_add rfl h0
      have wide : stop 0 h (k + 1) - stop 0 h k = h := by rw [stop_succ]; constructive_ring
      have s : Within (S (stop 0 h (k + 1))) (S (stop 0 h k) + (stop 0 h (k + 1) - stop 0 h k) * -(Γ * S (stop 0 h k)))
        (M * ((stop 0 h (k + 1) - stop 0 h k) * (stop 0 h (k + 1) - stop 0 h k))) := hS _ _ here go next
      have t : Within (T (stop 0 h (k + 1))) (T (stop 0 h k) + (stop 0 h (k + 1) - stop 0 h k) * -(Γ * T (stop 0 h k)))
        (M' * ((stop 0 h (k + 1) - stop 0 h k) * (stop 0 h (k + 1) - stop 0 h k))) := hT _ _ here go next
      have both := (ih (Nat.le_of_lt hk)).times up down
      rw [wide] at s t
      rw [Semiring.natCast_succ]
      generalize S (stop 0 h (k + 1)) = v at *; generalize T (stop 0 h (k + 1)) = w at *
      generalize S (stop 0 h k) = p at *; generalize T (stop 0 h k) = q at *
      rw [show p + h * -(Γ * p) = (1 - Γ * h) * p by constructive_ring] at s
      rw [show q + h * -(Γ * q) = (1 - Γ * h) * q by constructive_ring] at t
      exact ((s.trans both).trans t.symm).wider (le_of_eq (by constructive_ring))
  have last : stop 0 h n = b := by
    show 0 + (n : α) * h = b
    rw [fill]; constructive_ring
  have all := gap n (Nat.le_refl n)
  rw [last] at all
  refine all.wider (le_trans ?_ (le_trans short (le_of_lt gε)))
  refine le_of_eq_add (c := Γ * h) ?_ (mul_nonneg hΓ h0)
  calc ((M + M') * b + Γ) * h = (M + M') * h * (b - 0) + Γ * h := by constructive_ring
    _ = (n : α) * ((M + M') * (h * h)) + Γ * h := by rw [← fill]; constructive_ring

end Any

section Decay
open ConstructiveReal ExponentialDecay TameCurve
local notation "R" => ConstructiveReal

/-- What survives a time h is 1 − Γh to within 2(Γh)², however long h is: for a short one by the first-order step, and for a long one
because the margin already holds everything from 0 to 1. -/
theorem survival_step {Γ h : R} (hΓ : 0 ≤ Γ) (h0 : 0 ≤ h) :
    Within (survival Γ h) (1 - Γ * h) (2 * (Γ * h * (Γ * h))) := by
  have x0 := mul_nonneg hΓ h0
  have sq := mul_self_nonneg (Γ * h)
  rcases lt_or_lt (lt_of_eq_add (a := (1 : R)) (b := 2) (c := 1) (by constructive_ring) zero_lt_one) (2 * (Γ * h)) with long | short
  · have high : survival Γ h ≤ 1 := by
      have := survival_falls hΓ h0; rwa [survival_zero] at this
    have low := le_of_lt (survival_pos Γ h)
    have more := mul_nonneg x0 (le_iff_sub_nonneg.mp (le_of_lt long))
    have past := mul_nonneg (add_nonneg (le_of_lt zero_lt_one) x0) (le_iff_sub_nonneg.mp (le_of_lt long))
    generalize survival Γ h = s at *; generalize Γ * h = x at *
    exact ⟨le_trans high (le_of_eq_add (c := x * (2 * x - 1)) (by constructive_ring) more),
      le_of_eq_add (c := s + (1 + x) * (2 * x - 1)) (by constructive_ring) (add_nonneg low past)⟩
  · have x1 : Γ * h ≤ 1 := (mul_le_mul_left two_pos).mp (by
      rw [show (2 : R) * 1 = 2 by constructive_ring]; exact le_of_lt short)
    obtain ⟨a, b⟩ := survival_tick x0 x1
    generalize survival Γ h = s at *; generalize Γ * h = x at *
    exact ⟨le_trans a (le_of_eq_add (c := x * x) (by constructive_ring) sq),
      le_of_eq_add (c := s - (1 - x - x * x) + x * x) (by constructive_ring) (add_nonneg (le_iff_sub_nonneg.mp b) sq)⟩

/-- **The survival curve falls evenly at its rate**: slope −Γ·S over any stretch from 0, with 2Γ² for the bound. -/
theorem survival_even {Γ : R} (hΓ : 0 ≤ Γ) (b : R) : EvenSlope (survival Γ) (fun t => -(Γ * survival Γ t)) 0 b (2 * (Γ * Γ)) := by
  intro x y x0 xy _
  have h0 := le_iff_sub_nonneg.mp xy
  have high : survival Γ x ≤ 1 := by
    have := survival_falls hΓ x0; rwa [survival_zero] at this
  have low : -1 ≤ survival Γ x :=
    le_trans (le_of_eq_add (c := 1) (by constructive_ring) (le_of_lt zero_lt_one)) (le_of_lt (survival_pos Γ x))
  have split : survival Γ y = survival Γ x * survival Γ (y - x) :=
    (congrArg (survival Γ) (show y = x + (y - x) by constructive_ring)).trans (survival_add Γ x (y - x))
  have s := (survival_step hΓ h0).times high low
  show Within (survival Γ y) (survival Γ x + (y - x) * -(Γ * survival Γ x)) _
  rw [split]
  rw [show survival Γ x * (1 - Γ * (y - x)) = survival Γ x + (y - x) * -(Γ * survival Γ x) by constructive_ring] at s
  exact s.wider (le_of_eq (by constructive_ring))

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
    have w := ((within_zero_iff (y := z) (M := L + L)).mpr ⟨hi, lo⟩).scaled k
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

/-- The survival curve e^(−Γt) is tame, with slope −Γ times itself. -/
theorem tame_survival (Γ : R) : Tame (survival Γ) (fun t => -Γ * survival Γ t) := by
  have e : ∀ t : R, exp (-Γ * t) = survival Γ t := fun t => by
    rw [show -Γ * t = -(Γ * t) by constructive_ring]; rfl
  exact (tame_exp (-Γ)).congr e fun t => by rw [e t]

/-- **The rate alone fixes the curve**: a curve with the even slope −Γ·S over a stretch from a to b with 0 in it is S(0)·e^(−Γt)
everywhere on the stretch. Γ above 0 is decay and below 0 growth. Familiar form: S′ = −Γ·S has one solution for each start. -/
theorem decay_only {S : R → R} {Γ a b M : R} (ha : a ≤ 0) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (even : EvenSlope S (fun t => -Γ * S t) a b M) {t : R} (at_ : a ≤ t) (tb : t ≤ b) : S t = S 0 * survival Γ t := by
  obtain ⟨M', M0', even', _⟩ := (tame_survival Γ).on a b
  have go : ∀ c, a ≤ c → c ≤ b → S c * survival Γ a = S a * survival Γ c := fun c ac cb =>
    ratio_of_same_rate exists_whole_above ac hM M0' (fun x y ax xy yc => even x y ax xy (le_trans yc cb))
      (fun x y ax xy yc => even' x y ax xy (le_trans yc cb))
  have now := go 0 ha hb
  rw [survival_zero] at now
  have undo : survival Γ a * exp (Γ * a) = 1 := by
    rw [← exp_mul_exp_neg (Γ * a)]; show exp (-(Γ * a)) * exp (Γ * a) = _; constructive_ring
  calc S t = S t * (survival Γ a * exp (Γ * a)) := by rw [undo]; constructive_ring
    _ = S t * survival Γ a * exp (Γ * a) := by constructive_ring
    _ = S a * 1 * exp (Γ * a) * survival Γ t := by rw [go t at_ tb]; constructive_ring
    _ = S 0 * (survival Γ a * exp (Γ * a)) * survival Γ t := by rw [← now]; constructive_ring
    _ = S 0 * survival Γ t := by rw [undo]; constructive_ring

end Decay

end RealityCheck.DecayCurve
