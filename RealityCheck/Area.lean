import RealityCheck.ExponentialDecay
import RealityCheck.Exchange

/-!
# The area under a curve, without choosing anything

Cut the stretch from a to b into n equal steps of width h and add up width times height at the left end of each. A is the area when
every such sum with short enough steps comes as near to A as you like. The picture: a row of thin boxes under the curve; thinner
boxes miss less, and A is the one number that no thin enough row misses by more than you allow.

It is a statement about a number A, not an operation on the curve, so nothing has to be chosen and no limit has to be built. A curve
that has an area hands the number over with it.

- `HasArea.unique`: a curve has only one area over a stretch, on numbers with a whole number above each.
- `HasArea.add`, `HasArea.scaled`, `HasArea.le`: areas add and stretch with the heights, and, on numbers with a whole number above each, keep
  their order.
- `area_of_rise`: a curve's rise is the area under its slope, F(b) − F(a), when the slope is measured evenly over the stretch, with a
  miss of at most M·h² for a step h. Familiar name: the fundamental theorem of calculus. The picture (`walk`): climb a staircase of
  small rises; the misses are n of size M·h², which is M·(b − a)·h in all, and that shrinks with h.
- `EvenSlope.bends_up`: a curve whose slope rises bends up, so its height is below the middle of its neighbours'.
- `LineArea`: the area under a whole line's curve, as its areas over the stretches from −L to L settle on one number.

Known mathematics (Riemann sums; Newton and Leibniz; Bishop, *Foundations of Constructive Analysis*, 1967, for the even slope).
Root Composition builds areas from brackets of fractions by the same steps (`areaUnder`, its page 9.2.5.4.14); here the area is a
property of a number, on any numbers a theory can bring. That there is only one, and that areas keep their order, asks for a whole number
above each number (`above`), as the fractions and the constructive reals have; without it a stretch can be too long for any row of thin
boxes, and then every number is its area. Core Lean only, no choice.
-/

namespace RealityCheck.Area

open Lean.Grind Constructive ConstructiveOrderedField Exchange Slope

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

/-! ## Two numbers within a margin of each other -/

/-- x and y are at most ε apart, whichever is the larger. -/
def Within (x y ε : α) : Prop := x ≤ y + ε ∧ y ≤ x + ε

/-- What each half says, as a gap not below 0. -/
theorem Within.gaps {x y ε : α} (h : Within x y ε) : 0 ≤ y + ε - x ∧ 0 ≤ x + ε - y :=
  ⟨le_iff_sub_nonneg.mp h.1, le_iff_sub_nonneg.mp h.2⟩

theorem Within.of_gaps {x y ε : α} (h : 0 ≤ y + ε - x) (k : 0 ≤ x + ε - y) : Within x y ε :=
  ⟨le_iff_sub_nonneg.mpr h, le_iff_sub_nonneg.mpr k⟩

theorem Within.of_eq {x y ε : α} (e : x = y) (h : 0 ≤ ε) : Within x y ε := by
  subst e; exact ⟨le_of_eq_add rfl h, le_of_eq_add rfl h⟩

theorem Within.symm {x y ε : α} (h : Within x y ε) : Within y x ε := ⟨h.2, h.1⟩

theorem Within.wider {x y ε ε' : α} (h : Within x y ε) (w : ε ≤ ε') : Within x y ε' :=
  ⟨le_trans h.1 (add_le_add (le_refl y) w), le_trans h.2 (add_le_add (le_refl x) w)⟩

/-- Margins add along a chain. -/
theorem Within.trans {x y z ε ε' : α} (h : Within x y ε) (k : Within y z ε') : Within x z (ε + ε') := by
  obtain ⟨a, b⟩ := h.gaps; obtain ⟨c, d⟩ := k.gaps
  exact ⟨le_of_eq_add (c := (y + ε - x) + (z + ε' - y)) (by constructive_ring) (add_nonneg a c),
    le_of_eq_add (c := (x + ε - y) + (y + ε' - z)) (by constructive_ring) (add_nonneg b d)⟩

/-- Margins add when the numbers do. -/
theorem Within.add {x y x' y' ε ε' : α} (h : Within x y ε) (k : Within x' y' ε') : Within (x + x') (y + y') (ε + ε') := by
  obtain ⟨a, b⟩ := h.gaps; obtain ⟨c, d⟩ := k.gaps
  exact ⟨le_of_eq_add (c := (y + ε - x) + (y' + ε' - x')) (by constructive_ring) (add_nonneg a c),
    le_of_eq_add (c := (x + ε - y) + (x' + ε' - y')) (by constructive_ring) (add_nonneg b d)⟩

/-- A number that is not below 0 when doubled is not below 0. -/
theorem of_twice {z : α} (h : 0 ≤ 2 * z) : 0 ≤ z :=
  (mul_le_mul_left two_pos).mp (by rwa [show (2 : α) * 0 = 0 by constructive_ring])

/-- Multiplying by a number m no larger than P either way stretches a margin by at most P. -/
theorem Within.times {x y ε m P : α} (h : Within x y ε) (up : m ≤ P) (down : -P ≤ m) : Within (m * x) (m * y) (P * ε) := by
  obtain ⟨a, b⟩ := h.gaps
  have u := le_iff_sub_nonneg.mp up
  have d : 0 ≤ P + m := by
    have := le_iff_sub_nonneg.mp down
    rwa [show m - -P = P + m by constructive_ring] at this
  refine Within.of_gaps (of_twice ?_) (of_twice ?_)
  · have := add_nonneg (mul_nonneg d a) (mul_nonneg u b)
    rwa [show (P + m) * (y + ε - x) + (P - m) * (x + ε - y) = 2 * (m * y + P * ε - m * x) by constructive_ring] at this
  · have := add_nonneg (mul_nonneg u a) (mul_nonneg d b)
    rwa [show (P - m) * (y + ε - x) + (P + m) * (x + ε - y) = 2 * (m * x + P * ε - m * y) by constructive_ring] at this

/-- m² + 1 is above the size of m, whichever its sign. -/
theorem size_below (m : α) : m ≤ m * m + 1 ∧ -(m * m + 1) ≤ m := by
  have rest : 0 ≤ m * m + 1 := add_nonneg (mul_self_nonneg m) (le_of_lt zero_lt_one)
  refine ⟨le_iff_sub_nonneg.mpr (of_twice ?_), le_iff_sub_nonneg.mpr (of_twice ?_)⟩
  · have := add_nonneg (mul_self_nonneg (m - 1)) rest
    rwa [show (m - 1) * (m - 1) + (m * m + 1) = 2 * (m * m + 1 - m) by constructive_ring] at this
  · have := add_nonneg (mul_self_nonneg (m + 1)) rest
    rwa [show (m + 1) * (m + 1) + (m * m + 1) = 2 * (m - -(m * m + 1)) by constructive_ring] at this

/-- Multiplying by any m stretches a margin by at most m² + 1. -/
theorem Within.scaled {x y ε : α} (h : Within x y ε) (m : α) : Within (m * x) (m * y) ((m * m + 1) * ε) :=
  h.times (size_below m).1 (size_below m).2

/-- A number that is above another by no more than any margin is not above it. -/
theorem le_of_margins {u v : α} (h : ∀ ε, 0 < ε → v ≤ u + ε) : v ≤ u := by
  refine le_iff_not_lt.mpr fun g => ?_
  obtain ⟨t, ht, e2⟩ : ∃ t : α, 0 < t ∧ 2 * t = 1 := ⟨recip _ two_pos, recip_pos _ two_pos, mul_recip _ two_pos⟩
  have hd := mul_pos (lt_iff_sub_pos.mp g) ht
  refine le_iff_not_lt.mp (h _ hd) (lt_of_eq_add (c := (v - u) * t) ?_ hd)
  calc v = u + (v - u) * (2 * t) := by rw [e2]; constructive_ring
    _ = u + (v - u) * t + (v - u) * t := by constructive_ring

/-- Two numbers within every margin of each other are equal. -/
theorem eq_of_within {x y : α} (h : ∀ ε, 0 < ε → Within x y ε) : x = y :=
  le_antisymm (le_of_margins fun ε hε => (h ε hε).1) (le_of_margins fun ε hε => (h ε hε).2)

/-- A share of any margin: below it, and small enough that c of them still fit. -/
theorem exists_share {ε c : α} (hε : 0 < ε) (hc : 0 ≤ c) : ∃ η, 0 < η ∧ c * η ≤ ε := by
  have big : 0 < c + 1 := lt_of_lt_of_le zero_lt_one (le_of_eq_add (c := c) (by constructive_ring) hc)
  obtain ⟨q, hq, e⟩ : ∃ q, 0 < q ∧ (c + 1) * q = 1 := ⟨recip _ big, recip_pos _ big, mul_recip _ big⟩
  refine ⟨ε * q, mul_pos hε hq, le_of_eq_add (c := ε * q) ?_ (le_of_lt (mul_pos hε hq))⟩
  calc ε = ε * ((c + 1) * q) := by rw [e]; constructive_ring
    _ = c * (ε * q) + ε * q := by constructive_ring

/-! ## Step sums -/

/-- The k-th place on the way from a in steps of h. -/
def stop (a h : α) (k : Nat) : α := a + (k : α) * h

theorem stop_zero (a h : α) : stop a h 0 = a := by
  show a + ((0 : Nat) : α) * h = a
  rw [Semiring.natCast_zero]; constructive_ring

theorem stop_succ (a h : α) (k : Nat) : stop a h (k + 1) = stop a h k + h := by
  show a + ((k + 1 : Nat) : α) * h = a + (k : α) * h + h
  rw [Semiring.natCast_succ]; constructive_ring

/-- When n steps of h lead from a to b, every stop on the way lies between them. -/
theorem stop_inside {a b h : α} {n k : Nat} (h0 : 0 ≤ h) (fill : (n : α) * h = b - a) (hk : k ≤ n) :
    a ≤ stop a h k ∧ stop a h k ≤ b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [OrderedFieldFacts.natCast_add] at fill
  have hk := mul_nonneg (ExponentialDecay.whole_nonneg (α := α) k) h0
  have hj := mul_nonneg (ExponentialDecay.whole_nonneg (α := α) j) h0
  refine ⟨le_of_eq_add rfl hk, le_of_eq_add (c := (j : α) * h) ?_ hj⟩
  show b = a + (k : α) * h + (j : α) * h
  calc b = a + (b - a) := by constructive_ring
    _ = a + (k : α) * h + (j : α) * h := by rw [← fill]; constructive_ring

/-- **The step sum**: n boxes of width h from a on, each as high as the curve at its left end. -/
def boxes (f : α → α) (a h : α) (n : Nat) : α := h * sumTo n fun k => f (stop a h k)

/-- **The staircase.** In plain words: if each step up misses h times the slope by at most c, then n steps miss h times the sum of
the slopes by at most n·c. -/
theorem walk {u g : Nat → α} {h c : α} : ∀ n : Nat, (∀ k, k < n → Within (u (k + 1)) (u k + h * g k) c) →
    Within (u n) (u 0 + h * sumTo n g) ((n : α) * c)
  | 0, _ => by
    refine Within.of_eq (show u 0 = u 0 + h * 0 by constructive_ring) (le_of_eq ?_)
    rw [Semiring.natCast_zero]; constructive_ring
  | n + 1, small => by
    obtain ⟨a, b⟩ := (walk n fun k hk => small k (Nat.lt_succ_of_lt hk)).gaps
    obtain ⟨p, q⟩ := (small n (Nat.lt_succ_self n)).gaps
    show Within (u (n + 1)) (u 0 + h * (sumTo n g + g n)) (((n + 1 : Nat) : α) * c)
    rw [Semiring.natCast_succ]
    generalize sumTo n g = S at *; generalize (n : α) = N at *; generalize u (n + 1) = v at *; generalize u n = w at *
    exact ⟨le_of_eq_add (c := (w + h * g n + c - v) + (u 0 + h * S + N * c - w)) (by constructive_ring) (add_nonneg p a),
      le_of_eq_add (c := (v + c - (w + h * g n)) + (w + N * c - (u 0 + h * S))) (by constructive_ring) (add_nonneg q b)⟩

/-! ## The area over a stretch -/

/-- **A is the area under f from a to b.** In plain words: every row of equal boxes, thin enough, comes as near to A as you like.
Formally: for every ε > 0 there is a δ > 0 such that n steps of width h < δ from a to b have h·Σ f(a + k·h) within ε of A. Familiar
name: the Riemann integral, which it agrees with on every curve that has one, continuous curves on the reals among them. Reading equal
boxes at their left ends alone also gives a number to some curves that have none. -/
def HasArea (f : α → α) (a b A : α) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ (n : Nat) (h : α), 0 ≤ h → h < δ → (n : α) * h = b - a → Within (boxes f a h n) A ε

/-- **A curve has only one area over a stretch**, on numbers with a whole number above each. -/
theorem HasArea.unique (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f : α → α} {a b A A' : α} (hab : a ≤ b)
    (h : HasArea f a b A) (h' : HasArea f a b A') : A = A' := by
  refine eq_of_within fun ε hε => ?_
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨δ, hδ, k⟩ := h η hη
  obtain ⟨δ', hδ', k'⟩ := h' η hη
  obtain ⟨d, hd, dδ, dδ'⟩ := exists_below_both hδ hδ'
  obtain ⟨n, w, w0, wd, fill⟩ := ExponentialDecay.SteadyDecay.exists_ticks above (le_iff_sub_nonneg.mp hab) hd
  refine ((k n w w0 (lt_trans wd dδ) fill).symm.trans (k' n w w0 (lt_trans wd dδ') fill)).wider ?_
  rwa [show η + η = 2 * η by constructive_ring]

/-- **Areas add.** -/
theorem HasArea.add {f g : α → α} {a b A B : α} (hf : HasArea f a b A) (hg : HasArea g a b B) :
    HasArea (fun x => f x + g x) a b (A + B) := by
  intro ε hε
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨δ, hδ, k⟩ := hf η hη
  obtain ⟨δ', hδ', k'⟩ := hg η hη
  obtain ⟨d, hd, dδ, dδ'⟩ := exists_below_both hδ hδ'
  refine ⟨d, hd, fun n h h0 hh fill => ?_⟩
  have e : boxes (fun x => f x + g x) a h n = boxes f a h n + boxes g a h n := by
    show h * sumTo n (fun k => f (stop a h k) + g (stop a h k)) = h * sumTo n _ + h * sumTo n _
    rw [sumTo_add]; constructive_ring
  rw [e]
  refine ((k n h h0 (lt_trans hh dδ) fill).add (k' n h h0 (lt_trans hh dδ') fill)).wider ?_
  rwa [show η + η = 2 * η by constructive_ring]

/-- **Stretch the heights by m and the area stretches by m.** -/
theorem HasArea.scaled {f : α → α} {a b A : α} (hf : HasArea f a b A) (m : α) : HasArea (fun x => m * f x) a b (m * A) := by
  intro ε hε
  obtain ⟨η, hη, fits⟩ := exists_share hε (add_nonneg (mul_self_nonneg m) (le_of_lt zero_lt_one))
  obtain ⟨δ, hδ, k⟩ := hf η hη
  refine ⟨δ, hδ, fun n h h0 hh fill => ?_⟩
  have e : boxes (fun x => m * f x) a h n = m * boxes f a h n := by
    show h * sumTo n (fun k => m * f (stop a h k)) = m * (h * sumTo n _)
    rw [sumTo_scale]; constructive_ring
  rw [e]; exact ((k n h h0 hh fill).scaled m).wider fits

theorem sumTo_le (n : Nat) {g h : Nat → α} (le : ∀ k, k < n → g k ≤ h k) : sumTo n g ≤ sumTo n h := by
  induction n with
  | zero => exact le_refl (0 : α)
  | succ n ih => exact add_le_add (ih fun k hk => le k (Nat.lt_succ_of_lt hk)) (le n (Nat.lt_succ_self n))

/-- **A curve that is nowhere above another has no more area.** -/
theorem HasArea.le (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f g : α → α} {a b A B : α} (hab : a ≤ b)
    (hf : HasArea f a b A) (hg : HasArea g a b B) (under : ∀ x, a ≤ x → x ≤ b → f x ≤ g x) : A ≤ B := by
  refine le_of_margins fun ε hε => ?_
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨δ, hδ, k⟩ := hf η hη
  obtain ⟨δ', hδ', k'⟩ := hg η hη
  obtain ⟨d, hd, dδ, dδ'⟩ := exists_below_both hδ hδ'
  obtain ⟨n, w, w0, wd, fill⟩ := ExponentialDecay.SteadyDecay.exists_ticks above (le_iff_sub_nonneg.mp hab) hd
  have less := mul_nonneg w0 (le_iff_sub_nonneg.mp (sumTo_le n fun k (hk : k < n) =>
    under (stop a w k) (stop_inside w0 fill (Nat.le_of_lt hk)).1 (stop_inside w0 fill (Nat.le_of_lt hk)).2))
  have p := (k n w w0 (lt_trans wd dδ) fill).gaps.2
  have q := (k' n w w0 (lt_trans wd dδ') fill).gaps.1
  unfold boxes at p q
  generalize sumTo n (fun k => f (stop a w k)) = F at *; generalize sumTo n (fun k => g (stop a w k)) = G at *
  exact le_of_eq_add (c := (w * F + η - A) + (B + η - w * G) + w * (G - F) + (ε - 2 * η)) (by constructive_ring)
    (add_nonneg (add_nonneg (add_nonneg p q) less) (le_iff_sub_nonneg.mp fits))

/-- Nothing under the curve, no area. -/
theorem hasArea_nothing (a b : α) : HasArea (fun _ : α => 0) a b 0 := fun ε hε => ⟨1, zero_lt_one, fun n h _ _ _ =>
  Within.of_eq (show h * sumTo n (fun _ => (0 : α)) = 0 by rw [sumTo_zero n _ fun _ => rfl]; constructive_ring) (le_of_lt hε)⟩

/-! ## A rise is the area under its slope -/

/-- **An even slope over a stretch**: at every place x from a to b and for every step on to a place y still in it, the curve F changes
by (y − x) times f x to within M times the step's square, with one M for the whole stretch. Familiar name: F is uniformly
differentiable, with derivative f and a second-order bound. -/
def EvenSlope (F f : α → α) (a b M : α) : Prop :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b → Within (F y) (F x + (y - x) * f x) (M * ((y - x) * (y - x)))

/-- **The slope of a curve multiplied by its distance from p**: (x − p)·F has slope F + (x − p)·F′, evenly, when F has the even slope
F′ and F′ is bounded. Familiar name: the product rule, for one factor a line. -/
theorem EvenSlope.times_place {F F' : α → α} {a b C B P p : α} (even : EvenSlope F F' a b C)
    (steep : ∀ x, a ≤ x → x ≤ b → F' x ≤ B ∧ -B ≤ F' x) (far : ∀ y, a ≤ y → y ≤ b → y - p ≤ P ∧ -P ≤ y - p) :
    EvenSlope (fun x => (x - p) * F x) (fun x => F x + (x - p) * F' x) a b (P * C + B) := by
  intro x y ax xy yb
  have ay := le_trans ax xy
  have xb := le_trans xy yb
  have miss := (even x y ax xy yb).times (far y ay yb).1 (far y ay yb).2
  have hh := mul_self_nonneg (y - x)
  have u := mul_nonneg hh (le_iff_sub_nonneg.mp (steep x ax xb).1)
  have d := mul_nonneg hh (le_iff_sub_nonneg.mp (steep x ax xb).2)
  -- what the product of the two small steps leaves
  have corner : Within ((y - p) * (F x + (y - x) * F' x)) ((x - p) * F x + (y - x) * (F x + (x - p) * F' x))
      (B * ((y - x) * (y - x))) :=
    ⟨le_of_eq_add (c := (y - x) * (y - x) * (B - F' x)) (by constructive_ring) u,
      le_of_eq_add (c := (y - x) * (y - x) * (F' x - -B)) (by constructive_ring) d⟩
  exact (miss.trans corner).wider (le_of_eq (by constructive_ring))

/-- **A curve's rise is the area under its slope**: F(b) − F(a) is the area under f from a to b, for any F with the even slope f. -/
theorem area_of_rise {F f : α → α} {a b M : α} (hab : a ≤ b) (hM : 0 ≤ M) (even : EvenSlope F f a b M) :
    HasArea f a b (F b - F a) := by
  intro ε hε
  obtain ⟨δ, hδ, fits⟩ := exists_share hε (mul_nonneg hM (le_iff_sub_nonneg.mp hab))
  refine ⟨δ, hδ, fun n h h0 hh fill => ?_⟩
  have climb := walk (u := fun k => F (stop a h k)) (g := fun k => f (stop a h k)) (h := h) (c := M * (h * h)) n fun k hk => by
    have here := (stop_inside h0 fill (Nat.le_of_lt hk)).1
    have next := (stop_inside h0 fill hk).2
    have s := even (stop a h k) (stop a h (k + 1)) here (by rw [stop_succ]; exact le_of_eq_add rfl h0) next
    rwa [show stop a h (k + 1) - stop a h k = h by rw [stop_succ]; constructive_ring] at s
  have last : stop a h n = b := by
    show a + (n : α) * h = b
    rw [fill]; constructive_ring
  have climb : Within (F (stop a h n)) (F (stop a h 0) + boxes f a h n) ((n : α) * (M * (h * h))) := climb
  rw [last, stop_zero] at climb
  -- the n misses together are M·(b − a)·h
  have small : (n : α) * (M * (h * h)) ≤ ε := by
    rw [show (n : α) * (M * (h * h)) = M * ((n : α) * h) * h by constructive_ring, fill]
    refine le_trans (le_of_eq_add (c := M * (b - a) * (δ - h)) (by constructive_ring)
      (mul_nonneg (mul_nonneg hM (le_iff_sub_nonneg.mp hab)) (le_of_lt (lt_iff_sub_pos.mp hh)))) fits
  obtain ⟨p, q⟩ := (climb.wider small).gaps
  generalize boxes f a h n = S at *
  exact ⟨le_of_eq_add (c := F b + ε - (F a + S)) (by constructive_ring) q,
    le_of_eq_add (c := F a + S + ε - F b) (by constructive_ring) p⟩

/-- **A curve that starts level and has slope 0, evenly, stays level**: its rise is an area with nothing under it. -/
theorem level_of_no_slope (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {F : α → α} {a b M : α} (hab : a ≤ b) (hM : 0 ≤ M)
    (even : EvenSlope F (fun _ => 0) a b M) : F b = F a := by
  have e := (area_of_rise hab hM even).unique above hab (hasArea_nothing a b)
  calc F b = F b - F a + F a := by constructive_ring
    _ = F a := by rw [e]; constructive_ring

/-- **A curve whose slope rises bends up**: its height is below the middle of its two neighbours', by the slope's gain. The picture:
the climb over the next step e against the climb over the last one. Each height of the slope is above the one a step e back by at least
c·e, so the area under it, which is the climb, is larger by at least c·e². Formally: if f(p) + c·(q − p) ≤ f(q) for p ≤ q in the stretch,
then 2F(x) + c·e² ≤ F(x + e) + F(x − e). -/
theorem EvenSlope.bends_up (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {F f : α → α} {a b M c x e : α} (hM : 0 ≤ M)
    (even : EvenSlope F f a b M) (rising : ∀ p q, a ≤ p → p ≤ q → q ≤ b → f p + c * (q - p) ≤ f q)
    (he : 0 ≤ e) (left : a ≤ x - e) (right : x + e ≤ b) : 2 * F x + c * (e * e) ≤ F (x + e) + F (x - e) := by
  have next : x ≤ x + e := le_of_eq_add rfl he
  have last : ∀ t, t - e ≤ t := fun t => le_of_eq_add (c := e) (by constructive_ring) he
  have lo : ∀ t, x ≤ t → a ≤ t - e := fun t h =>
    le_trans left (le_of_eq_add (c := t - x) (by constructive_ring) (le_iff_sub_nonneg.mp h))
  -- the last step's climb, moved on by e and raised by c·e
  have back : EvenSlope (fun t => F (t - e) + c * e * t) (fun t => f (t - e) + c * e) x (x + e) M := by
    intro p q xp pq qe
    have s := even (p - e) (q - e) (lo p xp) (le_of_eq_add (c := q - p) (by constructive_ring) (le_iff_sub_nonneg.mp pq))
      (le_trans (last q) (le_trans qe right))
    rw [show q - e - (p - e) = q - p by constructive_ring] at s
    show Within (F (q - e) + c * e * q) (F (p - e) + c * e * p + (q - p) * (f (p - e) + c * e)) (M * ((q - p) * (q - p)))
    obtain ⟨g1, g2⟩ := s.gaps
    generalize F (q - e) = v at *; generalize F (p - e) = u at *; generalize f (p - e) = w at *
    exact ⟨le_of_eq_add (c := u + (q - p) * w + M * ((q - p) * (q - p)) - v) (by constructive_ring) g1,
      le_of_eq_add (c := v + M * ((q - p) * (q - p)) - (u + (q - p) * w)) (by constructive_ring) g2⟩
  have on : EvenSlope F f x (x + e) M := fun p q xp pq qe => even p q (le_trans (lo p xp) (last p)) pq (le_trans qe right)
  have more : ∀ t, x ≤ t → t ≤ x + e → f (t - e) + c * e ≤ f t := fun t xt te => by
    have r := rising (t - e) t (lo t xt) (last t) (le_trans te right)
    rwa [show t - (t - e) = e by constructive_ring] at r
  have less : F (x + e - e) + c * e * (x + e) - (F (x - e) + c * e * x) ≤ F (x + e) - F x :=
    HasArea.le above next (area_of_rise next hM back) (area_of_rise next hM on) more
  rw [show x + e - e = x by constructive_ring] at less
  have gap := le_iff_sub_nonneg.mp less
  exact le_of_eq_add (c := F (x + e) - F x - (F x + c * e * (x + e) - (F (x - e) + c * e * x))) (by constructive_ring) gap

/-- So twice its height is strictly below its neighbours' together, when the slope gains (c above 0) and the step is above 0. -/
theorem EvenSlope.bends_up_strictly (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {F f : α → α} {a b M c x e : α} (hM : 0 ≤ M)
    (hc : 0 < c) (even : EvenSlope F f a b M) (rising : ∀ p q, a ≤ p → p ≤ q → q ≤ b → f p + c * (q - p) ≤ f q)
    (he : 0 < e) (left : a ≤ x - e) (right : x + e ≤ b) : 2 * F x < F (x + e) + F (x - e) :=
  lt_of_lt_of_le (lt_of_eq_add rfl (mul_pos hc (mul_pos he he))) (even.bends_up above hM rising (le_of_lt he) left right)

/-! ## The area under a whole line's curve -/

/-- **A is the area under f over the whole line**: f has an area W L over every stretch from −L to L, and those settle on A as L
grows. Familiar name: the improper Riemann integral, taken evenly both ways, so a curve that is odd about 0 has area 0. -/
def LineArea (f : α → α) (A : α) : Prop :=
  ∃ W : α → α, (∀ L, 0 ≤ L → HasArea f (-L) L (W L)) ∧
    ∀ ε, 0 < ε → ∃ L₀, 0 ≤ L₀ ∧ ∀ L, L₀ ≤ L → Within (W L) A ε

theorem stretch {L : α} (h : 0 ≤ L) : -L ≤ L := le_of_eq_add (c := L + L) (by constructive_ring) (add_nonneg h h)

/-- Two stretches fit in one. -/
theorem exists_past_both {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∃ L, 0 ≤ L ∧ a ≤ L ∧ b ≤ L :=
  ⟨a + b, add_nonneg ha hb, le_of_eq_add rfl hb, le_of_eq_add (c := a) (by constructive_ring) ha⟩

/-- A curve on the line has only one area, on numbers with a whole number above each. -/
theorem LineArea.unique (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f : α → α} {A A' : α} (h : LineArea f A)
    (h' : LineArea f A') : A = A' := by
  obtain ⟨W, area, near⟩ := h; obtain ⟨W', area', near'⟩ := h'
  refine eq_of_within fun ε hε => ?_
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨p, p0, hp⟩ := near η hη
  obtain ⟨q, q0, hq⟩ := near' η hη
  obtain ⟨L, L0, pL, qL⟩ := exists_past_both p0 q0
  have a := hp L pL; have b := hq L qL
  rw [(area L L0).unique above (stretch L0) (area' L L0)] at a
  refine (a.symm.trans b).wider ?_
  rwa [show η + η = 2 * η by constructive_ring]

/-- **A curve that is nowhere below 0 has an area that is not below 0.** -/
theorem LineArea.nonneg (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f : α → α} {A : α} (h : LineArea f A)
    (up : ∀ x, 0 ≤ f x) : 0 ≤ A := by
  obtain ⟨W, area, near⟩ := h
  refine le_of_margins fun ε hε => ?_
  obtain ⟨L, L0, k⟩ := near ε hε
  exact le_trans (HasArea.le above (stretch L0) (hasArea_nothing (-L) L) (area L L0) fun x _ _ => up x) (k L (le_refl L)).1

/-- Areas over the line add. -/
theorem LineArea.add {f g : α → α} {A B : α} (hf : LineArea f A) (hg : LineArea g B) : LineArea (fun x => f x + g x) (A + B) := by
  obtain ⟨W, area, near⟩ := hf; obtain ⟨W', area', near'⟩ := hg
  refine ⟨fun L => W L + W' L, fun L L0 => (area L L0).add (area' L L0), fun ε hε => ?_⟩
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨p, p0, hp⟩ := near η hη
  obtain ⟨q, q0, hq⟩ := near' η hη
  obtain ⟨L₀, L0, pL, qL⟩ := exists_past_both p0 q0
  refine ⟨L₀, L0, fun L hL => ((hp L (le_trans pL hL)).add (hq L (le_trans qL hL))).wider ?_⟩
  rwa [show η + η = 2 * η by constructive_ring]

/-- And stretch with the heights. -/
theorem LineArea.scaled {f : α → α} {A : α} (hf : LineArea f A) (m : α) : LineArea (fun x => m * f x) (m * A) := by
  obtain ⟨W, area, near⟩ := hf
  refine ⟨fun L => m * W L, fun L L0 => (area L L0).scaled m, fun ε hε => ?_⟩
  obtain ⟨η, hη, fits⟩ := exists_share hε (add_nonneg (mul_self_nonneg m) (le_of_lt zero_lt_one))
  obtain ⟨L₀, L0, h⟩ := near η hη
  exact ⟨L₀, L0, fun L hL => ((h L hL).scaled m).wider fits⟩

end RealityCheck.Area
