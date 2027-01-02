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
- `HasArea.add`, `HasArea.scaled`, `HasArea.squeezed`, `HasArea.le`: areas add, stretch with the heights and shrink when the curve is
  squeezed along the line, and, on numbers with a whole number above each, keep their order.
- `area_of_rise`: a curve's rise is the area under its slope, F(b) − F(a), when the slope is measured evenly over the stretch, with a
  miss of at most M·h² for a step h. Familiar name: the fundamental theorem of calculus. The picture (`walk`): climb a staircase of
  small rises; the misses are n of size M·h², which is M·(b − a)·h in all, and that shrinks with h.
- `EvenSlope.bends_up`: a curve whose slope rises bends up, so its height is below the middle of its neighbours'.
- `LineArea`: the area under a whole line's curve, as its areas over the stretches from −L to L settle on one number.
- `LineArea.wide`: for a curve whose ups and downs are bounded in all, one row of boxes that widens as it gets finer settles on that area too
  (`WideArea`). The picture (`boxes_split`): in one box the curve can't leave its height by more than its ups and downs there, so the whole row
  misses by at most one step times all of them.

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

/-- Two numbers that can't fail to be near are near: nearness is two comparisons, and each only says that something is not so. -/
theorem Within.stable {x y ε : α} (h : ¬¬Within x y ε) : Within x y ε :=
  ⟨le_iff_not_lt.mpr fun l => h fun w => le_iff_not_lt.mp w.1 l, le_iff_not_lt.mpr fun l => h fun w => le_iff_not_lt.mp w.2 l⟩

/-- So it may be shown on either side of any place b, with no way asked for to tell which side a number a is on. -/
theorem Within.by_sides {x y ε a b : α} (low : a ≤ b → Within x y ε) (high : b < a → Within x y ε) : Within x y ε :=
  Within.stable fun k => k (low (le_iff_not_lt.mpr fun l => k (high l)))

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

/-- Rows that are near place by place are near as a whole. -/
theorem within_sum {a b m : Nat → α} : ∀ n, (∀ k, k < n → Within (a k) (b k) (m k)) → Within (sumTo n a) (sumTo n b) (sumTo n m)
  | 0, _ => Within.of_eq rfl (le_refl 0)
  | n + 1, each => (within_sum n fun k hk => each k (Nat.lt_succ_of_lt hk)).add (each n (Nat.lt_succ_self n))

omit [LE α] [LT α] [ConstructiveOrderedField α] in
theorem sumTo_same (c : α) : ∀ n : Nat, sumTo n (fun _ => c) = (n : α) * c
  | 0 => by rw [Semiring.natCast_zero]; show (0 : α) = 0 * c; constructive_ring
  | n + 1 => by
    rw [Semiring.natCast_succ]
    show sumTo n (fun _ => c) + c = ((n : α) + 1) * c
    rw [sumTo_same c n]; constructive_ring

omit [LE α] [LT α] [ConstructiveOrderedField α] in
theorem sumTo_join (g : Nat → α) (n : Nat) : ∀ m, sumTo (n + m) g = sumTo n g + sumTo m fun j => g (n + j)
  | 0 => by show sumTo n g = sumTo n g + 0; constructive_ring
  | m + 1 => by
    show sumTo (n + m) g + g (n + m) = sumTo n g + (sumTo m (fun j => g (n + j)) + g (n + m))
    rw [sumTo_join g n m]; constructive_ring

/-! ## What step sums settle on -/

/-- **The step sums S settle on A over a length l.** In plain words: cut the length into n equal steps of width h; once the steps are
short enough, every such sum is as near to A as you like. Areas under curves and over squares (`HasArea`, `PlaneArea.HasPlaneArea`)
are both this. -/
def Settles (S : Nat → α → α) (l A : α) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ (n : Nat) (h : α), 0 ≤ h → h < δ → (n : α) * h = l → Within (S n h) A ε

theorem Settles.congr {S T : Nat → α → α} {l A : α} (k : Settles S l A) (e : ∀ n h, S n h = T n h) : Settles T l A := by
  have e : S = T := funext fun n => funext fun h => e n h
  rw [← e]; exact k

/-- Two sums are near what they settle on with the same steps. -/
theorem Settles.both {S T : Nat → α → α} {l A B η : α} (hS : Settles S l A) (hT : Settles T l B) (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ (n : Nat) (h : α), 0 ≤ h → h < δ → (n : α) * h = l → Within (S n h) A η ∧ Within (T n h) B η := by
  obtain ⟨δ, hδ, k⟩ := hS η hη
  obtain ⟨δ', hδ', k'⟩ := hT η hη
  obtain ⟨d, hd, dδ, dδ'⟩ := exists_below_both hδ hδ'
  exact ⟨d, hd, fun n h h0 hh fill => ⟨k n h h0 (lt_trans hh dδ) fill, k' n h h0 (lt_trans hh dδ') fill⟩⟩

/-- **They settle on one number only**, on numbers with a whole number above each. -/
theorem Settles.unique (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {S : Nat → α → α} {l A A' : α} (hl : 0 ≤ l)
    (h : Settles S l A) (h' : Settles S l A') : A = A' := by
  refine eq_of_within fun ε hε => ?_
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨δ, hδ, k⟩ := h.both h' hη
  obtain ⟨n, w, w0, wd, fill⟩ := ExponentialDecay.SteadyDecay.exists_ticks above hl hδ
  obtain ⟨a, b⟩ := k n w w0 wd fill
  refine (a.symm.trans b).wider ?_
  rwa [show η + η = 2 * η by constructive_ring]

theorem Settles.add {S T : Nat → α → α} {l A B : α} (hS : Settles S l A) (hT : Settles T l B) :
    Settles (fun n h => S n h + T n h) l (A + B) := by
  intro ε hε
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨δ, hδ, k⟩ := hS.both hT hη
  refine ⟨δ, hδ, fun n h h0 hh fill => ?_⟩
  obtain ⟨a, b⟩ := k n h h0 hh fill
  refine (a.add b).wider ?_
  rwa [show η + η = 2 * η by constructive_ring]

theorem Settles.scaled {S : Nat → α → α} {l A : α} (hS : Settles S l A) (m : α) : Settles (fun n h => m * S n h) l (m * A) := by
  intro ε hε
  obtain ⟨η, hη, fits⟩ := exists_share hε (add_nonneg (mul_self_nonneg m) (le_of_lt zero_lt_one))
  obtain ⟨δ, hδ, k⟩ := hS η hη
  exact ⟨δ, hδ, fun n h h0 hh fill => ((k n h h0 hh fill).scaled m).wider fits⟩

/-! ## The area over a stretch -/

/-- **A is the area under f from a to b.** In plain words: every row of equal boxes, thin enough, comes as near to A as you like.
Formally: for every ε > 0 there is a δ > 0 such that n steps of width h < δ from a to b have h·Σ f(a + k·h) within ε of A. Familiar
name: the Riemann integral, which it agrees with on every curve that has one, continuous curves on the reals among them. Reading equal
boxes at their left ends alone also gives a number to some curves that have none. -/
def HasArea (f : α → α) (a b A : α) : Prop := Settles (fun n h => boxes f a h n) (b - a) A

/-- **A curve has only one area over a stretch**, on numbers with a whole number above each. -/
theorem HasArea.unique (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f : α → α} {a b A A' : α} (hab : a ≤ b)
    (h : HasArea f a b A) (h' : HasArea f a b A') : A = A' :=
  Settles.unique above (le_iff_sub_nonneg.mp hab) h h'

/-- **Areas add.** -/
theorem HasArea.add {f g : α → α} {a b A B : α} (hf : HasArea f a b A) (hg : HasArea g a b B) :
    HasArea (fun x => f x + g x) a b (A + B) := by
  refine (Settles.add hf hg).congr fun n h => ?_
  show h * sumTo n _ + h * sumTo n _ = h * sumTo n (fun k => f (stop a h k) + g (stop a h k))
  rw [sumTo_add]; constructive_ring

/-- **Stretch the heights by m and the area stretches by m.** -/
theorem HasArea.scaled {f : α → α} {a b A : α} (hf : HasArea f a b A) (m : α) : HasArea (fun x => m * f x) a b (m * A) := by
  refine (Settles.scaled hf m).congr fun n h => ?_
  show m * (h * sumTo n _) = h * sumTo n (fun k => m * f (stop a h k))
  rw [sumTo_scale]; constructive_ring

/-- **Squeeze a curve along the line and its area shrinks alike.** The curve x ↦ f(m·x) has the heights of f, met m times as fast; its
area from a to b is w = 1/m times the area of f from m·a to m·b, since every box is w times as wide. -/
theorem HasArea.squeezed {f : α → α} {a b A m w : α} (hm : 0 < m) (hw : 0 < w) (e : m * w = 1) (hf : HasArea f (m * a) (m * b) A) :
    HasArea (fun x => f (m * x)) a b (w * A) := by
  intro ε hε
  obtain ⟨η, hη, fits⟩ := exists_share hε (add_nonneg (mul_self_nonneg w) (le_of_lt zero_lt_one))
  obtain ⟨δ, hδ, k⟩ := hf η hη
  refine ⟨w * δ, mul_pos hw hδ, fun n h h0 hh fill => ?_⟩
  have short : m * h < δ := by
    have s := (mul_lt_mul_left hm).mpr hh
    rwa [show m * (w * δ) = δ by
      calc m * (w * δ) = m * w * δ := by constructive_ring
        _ = δ := by rw [e]; constructive_ring] at s
  have wide : (n : α) * (m * h) = m * b - m * a := by
    calc (n : α) * (m * h) = m * ((n : α) * h) := by constructive_ring
      _ = m * b - m * a := by rw [fill]; constructive_ring
  have same : boxes (fun x => f (m * x)) a h n = w * boxes f (m * a) (m * h) n := by
    show h * sumTo n (fun k => f (m * stop a h k)) = w * (m * h * sumTo n (fun k => f (stop (m * a) (m * h) k)))
    rw [show (fun k => f (m * stop a h k)) = fun k => f (stop (m * a) (m * h) k) from funext fun k => congrArg f
      (show m * (a + (k : α) * h) = m * a + (k : α) * (m * h) by constructive_ring)]
    generalize sumTo n (fun k => f (stop (m * a) (m * h) k)) = S
    calc h * S = m * w * (h * S) := by rw [e]; constructive_ring
      _ = w * (m * h * S) := by constructive_ring
  show Within (boxes (fun x => f (m * x)) a h n) (w * A) ε
  rw [same]
  exact ((k n (m * h) (mul_nonneg (le_of_lt hm) h0) short wide).scaled w).wider fits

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
  have p := (show Within (boxes f a w n) A η from k n w w0 (lt_trans wd dδ) fill).gaps.2
  have q := (show Within (boxes g a w n) B η from k' n w w0 (lt_trans wd dδ') fill).gaps.1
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
  show Within (boxes f a h n) (F b - F a) ε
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

theorem stretch {L : α} (h : 0 ≤ L) : -L ≤ L := le_of_eq_add (c := L + L) (by constructive_ring) (add_nonneg h h)

/-- Two stretches fit in one. -/
theorem exists_past_both {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∃ L, 0 ≤ L ∧ a ≤ L ∧ b ≤ L :=
  ⟨a + b, add_nonneg ha hb, le_of_eq_add rfl hb, le_of_eq_add (c := a) (by constructive_ring) ha⟩

/-- **A is where a quantity settles as the stretch from −L to L grows**: it has a number W L for every L not below 0, and those settle
on A. -/
def Grown (on : α → α → Prop) (A : α) : Prop :=
  ∃ W : α → α, (∀ L, 0 ≤ L → on L (W L)) ∧
    ∀ ε, 0 < ε → ∃ L₀, 0 ≤ L₀ ∧ ∀ L, L₀ ≤ L → Within (W L) A ε

/-- A quantity with one number for every stretch has one over the whole line. -/
theorem Grown.unique {on : α → α → Prop} (one : ∀ {L A A'}, 0 ≤ L → on L A → on L A' → A = A') {A A' : α} (h : Grown on A)
    (h' : Grown on A') : A = A' := by
  obtain ⟨W, area, near⟩ := h; obtain ⟨W', area', near'⟩ := h'
  refine eq_of_within fun ε hε => ?_
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨p, p0, hp⟩ := near η hη
  obtain ⟨q, q0, hq⟩ := near' η hη
  obtain ⟨L, L0, pL, qL⟩ := exists_past_both p0 q0
  have a := hp L pL; have b := hq L qL
  rw [one L0 (area L L0) (area' L L0)] at a
  refine (a.symm.trans b).wider ?_
  rwa [show η + η = 2 * η by constructive_ring]

theorem Grown.add {on on' both : α → α → Prop} (adds : ∀ {L A B}, on L A → on' L B → both L (A + B)) {A B : α} (h : Grown on A)
    (h' : Grown on' B) : Grown both (A + B) := by
  obtain ⟨W, area, near⟩ := h; obtain ⟨W', area', near'⟩ := h'
  refine ⟨fun L => W L + W' L, fun L L0 => adds (area L L0) (area' L L0), fun ε hε => ?_⟩
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨p, p0, hp⟩ := near η hη
  obtain ⟨q, q0, hq⟩ := near' η hη
  obtain ⟨L₀, L0, pL, qL⟩ := exists_past_both p0 q0
  refine ⟨L₀, L0, fun L hL => ((hp L (le_trans pL hL)).add (hq L (le_trans qL hL))).wider ?_⟩
  rwa [show η + η = 2 * η by constructive_ring]

theorem Grown.scaled {on on' : α → α → Prop} (m : α) (scales : ∀ {L A}, on L A → on' L (m * A)) {A : α} (h : Grown on A) :
    Grown on' (m * A) := by
  obtain ⟨W, area, near⟩ := h
  refine ⟨fun L => m * W L, fun L L0 => scales (area L L0), fun ε hε => ?_⟩
  obtain ⟨η, hη, fits⟩ := exists_share hε (add_nonneg (mul_self_nonneg m) (le_of_lt zero_lt_one))
  obtain ⟨L₀, L0, k⟩ := near η hη
  exact ⟨L₀, L0, fun L hL => ((k L hL).scaled m).wider fits⟩

/-- **A is the area under f over the whole line**: f has an area W L over every stretch from −L to L, and those settle on A as L
grows. Familiar name: the improper Riemann integral, taken evenly both ways, so a curve that is odd about 0 has area 0. -/
def LineArea (f : α → α) (A : α) : Prop := Grown (fun L A => HasArea f (-L) L A) A

/-- **A is the area under f over the whole line, with one step length for every stretch.** In plain words: name a margin; there is a step length
and a width, and every row of boxes at least that fine and that wide comes within the margin of A. So the row may widen as it gets finer. In
`LineArea` each stretch has a step length of its own. Familiar name: f is directly Riemann integrable. -/
def WideArea (f : α → α) (A : α) : Prop :=
  ∀ ε, 0 < ε → ∃ δ L₀, 0 < δ ∧ 0 ≤ L₀ ∧ ∀ (n : Nat) (h L : α), 0 ≤ h → h < δ → L₀ ≤ L → (n : α) * h = L - -L → Within (boxes f (-L) h n) A ε

theorem WideArea.add {f g : α → α} {A B : α} (hf : WideArea f A) (hg : WideArea g B) : WideArea (fun x => f x + g x) (A + B) := by
  intro ε hε
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨δ, p, hδ, p0, k⟩ := hf η hη
  obtain ⟨δ', q, hδ', q0, k'⟩ := hg η hη
  obtain ⟨d, hd, dδ, dδ'⟩ := exists_below_both hδ hδ'
  obtain ⟨L₀, L0, pL, qL⟩ := exists_past_both p0 q0
  refine ⟨d, L₀, hd, L0, fun n h L h0 hh hL fill => ?_⟩
  have s := (k n h L h0 (lt_trans hh dδ) (le_trans pL hL) fill).add (k' n h L h0 (lt_trans hh dδ') (le_trans qL hL) fill)
  have e : boxes f (-L) h n + boxes g (-L) h n = boxes (fun x => f x + g x) (-L) h n := by
    show h * sumTo n _ + h * sumTo n _ = h * sumTo n (fun k => f (stop (-L) h k) + g (stop (-L) h k))
    rw [sumTo_add]; constructive_ring
  rw [e] at s
  refine s.wider ?_
  rwa [show η + η = 2 * η by constructive_ring]

theorem WideArea.scaled {f : α → α} {A : α} (hf : WideArea f A) (m : α) : WideArea (fun x => m * f x) (m * A) := by
  intro ε hε
  obtain ⟨η, hη, fits⟩ := exists_share hε (add_nonneg (mul_self_nonneg m) (le_of_lt zero_lt_one))
  obtain ⟨δ, L₀, hδ, L0, k⟩ := hf η hη
  refine ⟨δ, L₀, hδ, L0, fun n h L h0 hh hL fill => ?_⟩
  have s := (k n h L h0 hh hL fill).scaled m
  have e : m * boxes f (-L) h n = boxes (fun x => m * f x) (-L) h n := by
    show m * (h * sumTo n _) = h * sumTo n (fun k => m * f (stop (-L) h k))
    rw [sumTo_scale]; constructive_ring
  rw [e] at s
  exact s.wider fits

theorem WideArea.congr {f g : α → α} {A : α} (h : WideArea f A) (e : ∀ x, f x = g x) : WideArea g A := by
  rw [← show f = g from funext e]; exact h

/-- Nothing under the curve, no area. -/
theorem wideArea_nothing : WideArea (fun _ : α => 0) 0 := fun ε hε => ⟨1, 0, zero_lt_one, le_refl 0, fun n h _ _ _ _ _ =>
  Within.of_eq (show h * sumTo n (fun _ => (0 : α)) = 0 by rw [sumTo_zero n _ fun _ => rfl]; constructive_ring) (le_of_lt hε)⟩

/-- Both ways of adding up the whole line agree on A. -/
def WholeArea (f : α → α) (A : α) : Prop := LineArea f A ∧ WideArea f A

/-- **The two ways of adding up the whole line can't disagree**: a curve with an area of each kind has the same number for both, on numbers with a
whole number above each. -/
theorem LineArea.eq_wide (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f : α → α} {A B : α} (line : LineArea f A) (wide : WideArea f B) : A = B := by
  obtain ⟨W, area, near⟩ := line
  refine eq_of_within fun ε hε => ?_
  obtain ⟨η, hη, fits⟩ := exists_share hε (add_nonneg (le_of_lt two_pos) (le_of_lt (zero_lt_one (α := α))))
  obtain ⟨p, p0, hp⟩ := near η hη
  obtain ⟨δ, q, hδ, q0, hq⟩ := wide η hη
  obtain ⟨L, L0, pL, qL⟩ := exists_past_both p0 q0
  obtain ⟨δ', hδ', k⟩ := area L L0 η hη
  obtain ⟨d, hd, dδ, dδ'⟩ := exists_below_both hδ hδ'
  -- one row of boxes fine enough and wide enough for both
  obtain ⟨n, w, w0, wd, fill⟩ := ExponentialDecay.SteadyDecay.exists_ticks above (le_iff_sub_nonneg.mp (stretch L0)) hd
  have a : Within (boxes f (-L) w n) (W L) η := k n w w0 (lt_trans wd dδ') fill
  have b := hq n w L w0 (lt_trans wd dδ) qL fill
  exact (((hp L pL).symm.trans a.symm).trans b).wider (le_trans (le_of_eq (by constructive_ring)) fits)

/-- A curve on the line has only one area, on numbers with a whole number above each. -/
theorem LineArea.unique (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f : α → α} {A A' : α} (h : LineArea f A)
    (h' : LineArea f A') : A = A' :=
  Grown.unique (fun L0 p q => HasArea.unique above (stretch L0) p q) h h'

/-- **A curve that is nowhere below 0 has an area that is not below 0.** -/
theorem LineArea.nonneg (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f : α → α} {A : α} (h : LineArea f A)
    (up : ∀ x, 0 ≤ f x) : 0 ≤ A := by
  obtain ⟨W, area, near⟩ := h
  refine le_of_margins fun ε hε => ?_
  obtain ⟨L, L0, k⟩ := near ε hε
  exact le_trans (HasArea.le above (stretch L0) (hasArea_nothing (-L) L) (area L L0) fun x _ _ => up x) (k L (le_refl L)).1

theorem LineArea.congr {f g : α → α} {A : α} (h : LineArea f A) (e : ∀ x, f x = g x) : LineArea g A := by
  rw [← show f = g from funext e]; exact h

/-- Areas over the line add. -/
theorem LineArea.add {f g : α → α} {A B : α} (hf : LineArea f A) (hg : LineArea g B) : LineArea (fun x => f x + g x) (A + B) :=
  Grown.add (both := fun L A => HasArea (fun x => f x + g x) (-L) L A) (fun p q => HasArea.add p q) hf hg

/-- And stretch with the heights. -/
theorem LineArea.scaled {f : α → α} {A : α} (hf : LineArea f A) (m : α) : LineArea (fun x => m * f x) (m * A) :=
  Grown.scaled (on' := fun L A => HasArea (fun x => m * f x) (-L) L A) m (fun p => HasArea.scaled p m) hf

theorem WholeArea.add {f g : α → α} {A B : α} (hf : WholeArea f A) (hg : WholeArea g B) : WholeArea (fun x => f x + g x) (A + B) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem WholeArea.congr {f g : α → α} {A : α} (h : WholeArea f A) (e : ∀ x, f x = g x) : WholeArea g A := by
  rw [← show f = g from funext e]; exact h

theorem WholeArea.scaled {f : α → α} {A : α} (hf : WholeArea f A) (m : α) : WholeArea (fun x => m * f x) (m * A) :=
  ⟨hf.1.scaled m, hf.2.scaled m⟩

/-- And shrink when the curve is squeezed: x ↦ f(m·x) has w = 1/m times the area. -/
theorem LineArea.squeezed {f : α → α} {A m w : α} (hm : 0 < m) (hw : 0 < w) (e : m * w = 1) (hf : LineArea f A) :
    LineArea (fun x => f (m * x)) (w * A) := by
  obtain ⟨W, area, near⟩ := hf
  refine ⟨fun L => w * W (m * L), fun L L0 => ?_, fun ε hε => ?_⟩
  · have k : HasArea f (-(m * L)) (m * L) (W (m * L)) := area (m * L) (mul_nonneg (le_of_lt hm) L0)
    rw [show -(m * L) = m * -L by constructive_ring] at k
    exact k.squeezed hm hw e
  · obtain ⟨η, hη, fits⟩ := exists_share hε (add_nonneg (mul_self_nonneg w) (le_of_lt zero_lt_one))
    obtain ⟨L₀, L0, k⟩ := near η hη
    refine ⟨w * L₀, mul_nonneg (le_of_lt hw) L0, fun L hL => ((k (m * L) ?_).scaled w).wider fits⟩
    have far := (mul_le_mul_left hm).mpr hL
    rwa [show m * (w * L₀) = L₀ by
      calc m * (w * L₀) = m * w * L₀ := by constructive_ring
        _ = L₀ := by rw [e]; constructive_ring] at far

/-- **A curve over the line that is nowhere above another has no more area.** -/
theorem LineArea.le (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f g : α → α} {A B : α} (hf : LineArea f A) (hg : LineArea g B)
    (under : ∀ x, f x ≤ g x) : A ≤ B := by
  have k := (hg.add (hf.scaled (-1))).nonneg above fun x => by
    show 0 ≤ g x + -1 * f x
    exact le_trans (le_iff_sub_nonneg.mp (under x)) (le_of_eq (by constructive_ring))
  exact le_of_eq_add (c := B + -1 * A) (by constructive_ring) k

/-! ## Curves whose ups and downs are bounded

The picture: V keeps the tally of all that f has gone up and down so far. Within one box f can't leave the height it started at by more than what
the tally gains there, so a whole row of boxes misses the area by at most one step times the tally's whole gain. Familiar name: f has bounded
variation. -/

/-- **Finer boxes change a step sum little**: cut each of n boxes of width h into m, and the sum moves by at most h times the tally's gain. -/
theorem boxes_split {f V : α → α} {a b h w : α} {m : Nat}
    (change : ∀ x y, a ≤ x → x ≤ y → y ≤ b → Within (f y) (f x) (V y - V x)) (w0 : 0 ≤ w) (cut : (m : α) * w = h) :
    ∀ n : Nat, stop a h n ≤ b → Within (boxes f a h n) (boxes f a w (n * m)) (h * (V (stop a h n) - V a))
  | 0, _ => by
    rw [Nat.zero_mul, stop_zero]
    refine Within.of_eq ?_ (le_of_eq (by constructive_ring))
    show h * (0 : α) = w * 0
    constructive_ring
  | n + 1, inside => by
    have h0 : 0 ≤ h := by rw [← cut]; exact mul_nonneg (ExponentialDecay.whole_nonneg m) w0
    rw [stop_succ] at inside
    have on : stop a h n ≤ stop a h n + h := le_of_eq_add rfl h0
    have ih := boxes_split change w0 cut n (le_trans on inside)
    have start : a ≤ stop a h n := le_of_eq_add rfl (mul_nonneg (ExponentialDecay.whole_nonneg n) h0)
    have each : ∀ j, j < m → Within (f (stop a h n)) (f (stop (stop a h n) w j)) (V (stop a h n + h) - V (stop a h n)) := fun j hj => by
      obtain ⟨lo, hi⟩ := stop_inside (b := stop a h n + h) w0
        (cut.trans (show h = stop a h n + h - stop a h n by constructive_ring)) (Nat.le_of_lt hj)
      have here := change _ _ start lo (le_trans hi inside)
      obtain ⟨p, q⟩ := (change _ _ (le_trans start lo) hi inside).gaps
      -- what the tally gains from there to the box's end is not below 0
      refine here.symm.wider (le_iff_sub_nonneg.mpr (of_twice (le_trans (add_nonneg p q) (le_of_eq ?_))))
      constructive_ring
    have sum := within_sum m each
    rw [sumTo_same, sumTo_same] at sum
    have back : -w ≤ w := le_of_eq_add (c := w + w) (by constructive_ring) (add_nonneg w0 w0)
    have wide := sum.times (le_refl w) back
    have box : ∀ y : α, w * ((m : α) * y) = h * y := fun y => by rw [← cut]; constructive_ring
    rw [box, box] at wide
    have fine : sumTo ((n + 1) * m) (fun k => f (stop a w k))
        = sumTo (n * m) (fun k => f (stop a w k)) + sumTo m (fun j => f (stop (stop a h n) w j)) := by
      rw [Nat.succ_mul, sumTo_join]
      have e : sumTo m (fun j => f (stop a w (n * m + j))) = sumTo m (fun j => f (stop (stop a h n) w j)) :=
        sumTo_congr m fun j _ => congrArg f (by
          show a + ((n * m + j : Nat) : α) * w = a + (n : α) * h + (j : α) * w
          rw [OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_mul, ← cut]; constructive_ring)
      rw [e]
    have ih : Within (h * sumTo n (fun k => f (stop a h k))) (w * sumTo (n * m) (fun k => f (stop a w k))) (h * (V (stop a h n) - V a)) := ih
    show Within (h * (sumTo n (fun k => f (stop a h k)) + f (stop a h n))) (w * sumTo ((n + 1) * m) (fun k => f (stop a w k)))
      (h * (V (stop a h (n + 1)) - V a))
    rw [fine, stop_succ]
    have k := ih.add wide
    generalize sumTo n (fun k => f (stop a h k)) = S at *; generalize sumTo (n * m) (fun k => f (stop a w k)) = T at *
    generalize sumTo m (fun j => f (stop (stop a h n) w j)) = U at *
    rw [show h * (S + f (stop a h n)) = h * S + h * f (stop a h n) by constructive_ring, show w * (T + U) = w * T + w * U by constructive_ring]
    exact k.wider (le_of_eq (by constructive_ring))

/-- **How far a row of boxes is from the area**: at most one step times the tally's gain over the stretch. -/
theorem HasArea.off (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f V : α → α} {a b A : α}
    (change : ∀ x y, a ≤ x → x ≤ y → y ≤ b → Within (f y) (f x) (V y - V x)) (area : HasArea f a b A) {n : Nat} {h : α} (h0 : 0 ≤ h)
    (fill : (n : α) * h = b - a) : Within (boxes f a h n) A (h * (V b - V a)) := by
  have last : stop a h n = b := by
    show a + (n : α) * h = b
    rw [fill]; constructive_ring
  have near : ∀ ε, 0 < ε → Within (boxes f a h n) A (h * (V b - V a) + ε) := fun ε hε => by
    obtain ⟨δ, hδ, k⟩ := area ε hε
    obtain ⟨m, w, w0, wδ, cut⟩ := ExponentialDecay.SteadyDecay.exists_ticks above h0 hδ
    have s := boxes_split change w0 cut n (le_of_eq last)
    rw [last] at s
    have k : Within (boxes f a w (n * m)) A ε := k (n * m) w w0 wδ (by
      rw [OrderedFieldFacts.natCast_mul, ← fill, ← cut]; constructive_ring)
    exact s.trans k
  exact ⟨le_of_margins fun ε hε => le_trans (near ε hε).1 (le_of_eq (by constructive_ring)),
    le_of_margins fun ε hε => le_trans (near ε hε).2 (le_of_eq (by constructive_ring))⟩

/-- **Step sums over a row that widens as it gets finer settle on the area over the whole line**, for any curve that has such an area and whose ups
and downs add to at most B. -/
theorem LineArea.wide (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f V : α → α} {A B : α} (line : LineArea f A)
    (change : ∀ x y, x ≤ y → Within (f y) (f x) (V y - V x)) (bounded : ∀ x y, x ≤ y → V y - V x ≤ B) : WideArea f A := by
  have B0 : 0 ≤ B := le_trans (le_of_eq (by constructive_ring)) (bounded 0 0 (le_refl 0))
  intro ε hε
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨δ, hδ, small⟩ := exists_share hη B0
  obtain ⟨W, area, near⟩ := line
  obtain ⟨L₀, L0, k⟩ := near η hη
  refine ⟨δ, L₀, hδ, L0, fun n h L h0 hh hL fill => ?_⟩
  have out := stretch (le_trans L0 hL)
  have row := (area L (le_trans L0 hL)).off above (fun x y _ xy _ => change x y xy) h0 fill
  have gain := mul_nonneg h0 (le_iff_sub_nonneg.mp (bounded _ _ out))
  have step := mul_nonneg B0 (le_of_lt (lt_iff_sub_pos.mp hh))
  have row := row.wider (show h * (V L - V (-L)) ≤ η from
    le_trans (le_of_eq_add (c := h * (B - (V L - V (-L))) + B * (δ - h)) (by constructive_ring) (add_nonneg gain step)) small)
  refine (row.trans (k L hL)).wider ?_
  rwa [show η + η = 2 * η by constructive_ring]

/-- A curve with an even slope f′ goes up and down by no more than V gains, when V's even slope is at least the size of f′ everywhere. -/
theorem change_of_slope (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f f' V v : α → α} {a b M M' : α} (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (even : EvenSlope f f' a b M) (tally : EvenSlope V v a b M') (under : ∀ x, a ≤ x → x ≤ b → f' x ≤ v x ∧ -(f' x) ≤ v x) :
    ∀ x y, a ≤ x → x ≤ y → y ≤ b → Within (f y) (f x) (V y - V x) := fun x y ax xy yb => by
  have here : EvenSlope f f' x y M := fun p q xp pq qy => even p q (le_trans ax xp) pq (le_trans qy yb)
  have here' : EvenSlope V v x y M' := fun p q xp pq qy => tally p q (le_trans ax xp) pq (le_trans qy yb)
  have F := area_of_rise xy hM here
  have G := area_of_rise xy hM' here'
  have up := HasArea.le above xy F G fun z xz zy => (under z (le_trans ax xz) (le_trans zy yb)).1
  have down := HasArea.le above xy (F.scaled (-1)) G fun z xz zy => by
    show -1 * f' z ≤ v z
    exact le_trans (le_of_eq (by constructive_ring)) (under z (le_trans ax xz) (le_trans zy yb)).2
  exact ⟨le_of_eq_add (c := V y - V x - (f y - f x)) (by constructive_ring) (le_iff_sub_nonneg.mp up),
    le_of_eq_add (c := V y - V x - -1 * (f y - f x)) (by constructive_ring) (le_iff_sub_nonneg.mp down)⟩

/-- **The same from a slope**: a curve with an area over the line and an even slope on every stretch, whose size stays under the slope of a V that
gains at most B in all. Familiar form: f and f′ integrable, with V the running integral of |f′|. -/
theorem LineArea.wide_of_slope (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {f f' V v : α → α} {A B : α} (line : LineArea f A)
    (even : ∀ L, 0 ≤ L → ∃ M, 0 ≤ M ∧ EvenSlope f f' (-L) L M) (tally : ∀ L, 0 ≤ L → ∃ M, 0 ≤ M ∧ EvenSlope V v (-L) L M)
    (under : ∀ x, f' x ≤ v x ∧ -(f' x) ≤ v x) (bounded : ∀ x y, x ≤ y → V y - V x ≤ B) : WideArea f A := by
  refine line.wide above (V := V) (fun x y xy => ?_) bounded
  have nx := add_nonneg (mul_self_nonneg x) (le_of_lt (zero_lt_one (α := α)))
  have ny := add_nonneg (mul_self_nonneg y) (le_of_lt (zero_lt_one (α := α)))
  have L0 := add_nonneg nx ny
  obtain ⟨M, hM, e⟩ := even _ L0; obtain ⟨M', hM', t⟩ := tally _ L0
  exact change_of_slope above hM hM' e t (fun z _ _ => under z) x y
    (le_trans (le_of_eq_add (c := y * y + 1) (by constructive_ring) ny) (size_below x).2) xy
    (le_trans (size_below y).1 (le_of_eq_add (c := x * x + 1) (by constructive_ring) nx))

end RealityCheck.Area
