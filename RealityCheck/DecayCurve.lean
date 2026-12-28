import RealityCheck.Area

/-!
# The rate alone fixes the decay curve, without choice

A sample falls at the rate Γ times what is left, Γ not below 0. Any curve that starts at 1 and does that, evenly over a stretch from time
0, is e^(−Γt) (`decay_only`). The picture: run two such curves side by side in short ticks h. In one tick each keeps the share 1 − Γh of what it
had, to within a miss of the size of h², and keeping a share never widens a gap. So the gap grows by the misses alone, n of size h²,
which is as small as you like once the ticks are (`same_fall`).

The slope is measured evenly over the stretch (`Area.EvenSlope`): one bound for all of it, as Bishop asks, and a little more, a miss of at
most M times the step's square. The survival curve itself
has it (`survival_even`). `ExponentialDecay.survival_only` starts from no memory and one tick instead; here only the slope is asked.

Known mathematics. `same_fall` holds on any numbers a theory can bring that have a whole number above each; core Lean only, no choice.
-/

namespace RealityCheck.DecayCurve

open Lean.Grind Constructive ConstructiveOrderedField Slope Area

section Any
variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

/-- **Two curves that start together and fall at the same rate stay together.** In plain words: each short tick keeps the same share
of both, so only the ticks' tiny misses can part them, and those add up to nothing. Formally, on numbers with a whole number above
each, S and T with S(0) = T(0) and the even slopes −Γ·S and −Γ·T over the stretch from 0 to b, Γ not below 0, agree at b. -/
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
open ConstructiveReal ExponentialDecay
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

/-- **The rate alone fixes the curve**: a chance to survive that starts at 1 and falls, evenly over the stretch from 0 to b, at the rate
Γ times itself is e^(−Γb) at its end. Familiar form: S′ = −Γ·S with S(0) = 1 has one solution. -/
theorem decay_only {S : R → R} {Γ b M : R} (hΓ : 0 ≤ Γ) (hb : 0 ≤ b) (hM : 0 ≤ M) (start : S 0 = 1)
    (even : EvenSlope S (fun t => -(Γ * S t)) 0 b M) : S b = survival Γ b :=
  same_fall exists_whole_above hΓ hb hM (mul_nonneg (le_of_lt two_pos) (mul_self_nonneg Γ)) (start.trans (survival_zero Γ).symm)
    even (survival_even hΓ b)

end Decay

end RealityCheck.DecayCurve
