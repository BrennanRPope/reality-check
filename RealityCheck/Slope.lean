import RealityCheck.Numbers

/-!
# Slopes, without choosing anything

How steep a curve is at a point, on any numbers a theory can bring (`ConstructiveOrderedField`): the fractions, the
constructive reals, Mathlib's reals. The picture: stand at r on the curve, lay a straight line of slope s through the
point, and take a step h. The line misses the curve by f(r + h) − f(r) − s·h. When the miss is as small a share of the
step as you like, for every short enough step, s is the slope there.

Everything is stated in squares, the miss's square against the step's square. A square doesn't care which way the step
goes, so one inequality covers both sides of r, with no absolute value and no cases. It is the usual derivative (Cauchy),
read as a property of s rather than as an operation on f, so nothing has to be chosen.

- `hasSlope_of_close`: if the miss is at most a fixed multiple of h², s is the slope. This is how a slope is shown.
- `HasSlope.unique`: a curve has only one slope at a point. This is what lets a theorem speak of the slope.
- `HasSlope.along_line`: reading a curve along a straight line multiplies its slope by the line's.
- `Bends`: how much a curve bends at a point is the slope there of its slope.
- `hasSlope_hyperbola`: the curve (y − a)(f(y) − m) = k has slope −k/(r − a)² at r. The miss is worked out exactly,
  k·h²/((y − a)(r − a)²), so one formula serves every step that stays on the curve.

Known mathematics. Root Composition's `CloseAntiderivative` asks for the same squared miss, over a stretch and in numbers
whose order is decided; here it is asked at one point, on every constructive ordered field. Core Lean only, no choice.
-/

namespace RealityCheck.Slope

open Lean.Grind Constructive ConstructiveOrderedField

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]

/-! ## Order facts used below -/

theorem le_of_eq_add {a b c : α} (e : b = a + c) (h : 0 ≤ c) : a ≤ b :=
  le_iff_sub_nonneg.mpr (by rw [e, show a + c - a = c by constructive_ring]; exact h)

theorem lt_of_eq_add {a b c : α} (e : b = a + c) (h : 0 < c) : a < b :=
  lt_iff_sub_pos.mpr (by rw [e, show a + c - a = c by constructive_ring]; exact h)

theorem two_pos : (0 : α) < 2 := by
  have h : (0 : α) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  rwa [show (1 : α) + 1 = 2 by constructive_ring] at h

theorem four_pos : (0 : α) < 4 := by
  have h : (0 : α) < 2 + 2 := add_pos two_pos two_pos
  rwa [show (2 : α) + 2 = 4 by constructive_ring] at h

theorem five_pos : (0 : α) < 5 := by
  have h : (0 : α) < 4 + 1 := add_pos four_pos zero_lt_one
  rwa [show (4 : α) + 1 = 5 by constructive_ring] at h

/-- Below two numbers above zero there is a third: a·b/(a + b), the two resistors in parallel. Nothing asks which of the
two is smaller. -/
theorem exists_below_both {a b : α} (ha : 0 < a) (hb : 0 < b) : ∃ c, 0 < c ∧ c < a ∧ c < b := by
  have hab := add_pos ha hb
  obtain ⟨t, ht, e⟩ : ∃ t, 0 < t ∧ (a + b) * t = 1 := ⟨recip _ hab, recip_pos _ hab, mul_recip _ hab⟩
  refine ⟨a * b * t, mul_pos (mul_pos ha hb) ht,
    lt_of_eq_add (c := a * (a * t)) ?_ (mul_pos ha (mul_pos ha ht)),
    lt_of_eq_add (c := b * (b * t)) ?_ (mul_pos hb (mul_pos hb ht))⟩
  · calc a = a * ((a + b) * t) := by rw [e]; constructive_ring
      _ = a * b * t + a * (a * t) := by constructive_ring
  · calc b = b * ((a + b) * t) := by rw [e]; constructive_ring
      _ = a * b * t + b * (b * t) := by constructive_ring

/-- Of two numbers not below zero, the smaller has the smaller square. -/
theorem mul_self_lt {a b : α} (ha : 0 ≤ a) (h : a < b) : a * a < b * b := by
  have hd := lt_iff_sub_pos.mp h
  have hs : 0 < b - a + (a + a) := lt_of_lt_of_le hd (le_of_eq_add rfl (add_nonneg ha ha))
  exact lt_of_eq_add (by constructive_ring) (mul_pos hd hs)

/-- A square has only one root not below zero. -/
theorem eq_of_mul_self_eq {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a * a = b * b) : a = b :=
  eq_of_not_apart fun ap => ap.elim (fun h => ne_of_apart (.inl (mul_self_lt ha h)) e)
    (fun h => ne_of_apart (.inl (mul_self_lt hb h)) e.symm)

/-- A number apart from zero has a one-over. -/
theorem exists_inverse {a : α} (ha : Apart a 0) : ∃ t, a * t = 1 := by
  rcases ha with ha | ha
  · have hp := lt_iff_sub_pos.mp ha
    refine ⟨-recip _ hp, ?_⟩
    have := mul_recip _ hp
    calc a * -recip (0 - a) hp = (0 - a) * recip (0 - a) hp := by constructive_ring
      _ = 1 := this
  · exact ⟨recip _ ha, mul_recip _ ha⟩

/-- A number apart from zero can be cancelled. -/
theorem eq_zero_of_mul {a b : α} (ha : Apart a 0) (h : a * b = 0) : b = 0 := by
  obtain ⟨t, e⟩ := exists_inverse ha
  calc b = a * t * b := by rw [e]; constructive_ring
    _ = a * b * t := by constructive_ring
    _ = 0 := by rw [h]; constructive_ring

/-! ## The slope of a curve at a point -/

/-- **s is the slope of f at r.** In plain words: walk a short way from r; the straight line of slope s misses the curve by
as small a share of the walk as you like. Formally: for every ε > 0 there is a δ > 0 such that (y − r)² < δ gives
(f y − f r − s·(y − r))² ≤ ε·(y − r)². Familiar name: the derivative of f at r is s. -/
def HasSlope (f : α → α) (r s : α) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ y, (y - r) * (y - r) < δ →
    (f y - f r - s * (y - r)) * (f y - f r - s * (y - r)) ≤ ε * ((y - r) * (y - r))

/-- **How a slope is shown.** If, for steps whose square is below D, the line misses the curve by at most a fixed multiple
of the step's square (here in squares: miss² ≤ M·h²·h²), then its slope is the curve's. -/
theorem hasSlope_of_close {f : α → α} {r s M D : α} (hM : 0 ≤ M) (hD : 0 < D)
    (close : ∀ y, (y - r) * (y - r) < D →
      (f y - f r - s * (y - r)) * (f y - f r - s * (y - r)) ≤ M * (((y - r) * (y - r)) * ((y - r) * (y - r)))) :
    HasSlope f r s := by
  intro ε hε
  have hM1 : 0 < M + 1 := lt_of_lt_of_le zero_lt_one (le_of_eq_add (c := M) (by constructive_ring) hM)
  obtain ⟨t, ht, e⟩ : ∃ t, 0 < t ∧ (M + 1) * t = 1 := ⟨recip _ hM1, recip_pos _ hM1, mul_recip _ hM1⟩
  obtain ⟨δ, hδ, δD, δε⟩ := exists_below_both hD (mul_pos hε ht)
  refine ⟨δ, hδ, fun y hy => le_trans (close y (lt_trans hy δD)) ?_⟩
  have sq := mul_self_nonneg (y - r)
  generalize (y - r) * (y - r) = H at hy sq ⊢
  have gap := mul_nonneg (le_of_lt hM1) (le_iff_sub_nonneg.mp (le_of_lt (lt_trans hy δε)))
  refine le_of_eq_add ?_ (mul_nonneg (add_nonneg gap sq) sq)
  calc ε * H = ε * ((M + 1) * t) * H := by rw [e]; constructive_ring
    _ = M * (H * H) + ((M + 1) * (ε * t - H) + H) * H := by constructive_ring

/-- **A curve has only one slope at a point.** Two lines through the same point part by (s − s')·h; if both stay within any
share of h of the curve, they stay within any share of h of each other, so they don't part. -/
theorem HasSlope.unique {f : α → α} {r s s' : α} (h : HasSlope f r s) (h' : HasSlope f r s') : s = s' := by
  have small : ∀ ε, 0 < ε → (s - s') * (s - s') ≤ 4 * ε := by
    intro ε hε
    obtain ⟨δ, hδ, k⟩ := h ε hε
    obtain ⟨δ', hδ', k'⟩ := h' ε hε
    obtain ⟨m, hm, mδ, mδ'⟩ := exists_below_both hδ hδ'
    obtain ⟨t, ht, t1, tm⟩ := exists_below_both (zero_lt_one (α := α)) hm
    have tt : t * t < m := by
      have := (mul_lt_mul_left ht).mpr t1
      rw [show t * 1 = t by constructive_ring] at this
      exact lt_trans this tm
    have step : (r + t - r) * (r + t - r) = t * t := by constructive_ring
    have a := k (r + t) (by rw [step]; exact lt_trans tt mδ)
    have b := k' (r + t) (by rw [step]; exact lt_trans tt mδ')
    rw [step] at a b
    have a := le_iff_sub_nonneg.mp a
    have b := le_iff_sub_nonneg.mp b
    have c := mul_self_nonneg ((f (r + t) - f r - s * (r + t - r)) + (f (r + t) - f r - s' * (r + t - r)))
    refine (mul_le_mul_left (mul_pos ht ht)).mp
      (le_of_eq_add ?_ (add_nonneg (add_nonneg (add_nonneg a a) (add_nonneg b b)) c))
    constructive_ring
  refine eq_of_not_apart fun ap => ?_
  have pos : 0 < (s - s') * (s - s') := by
    rcases ap with g | g
    · have g := lt_iff_sub_pos.mp g
      have := mul_pos g g
      rwa [show (s' - s) * (s' - s) = (s - s') * (s - s') by constructive_ring] at this
    · have g := lt_iff_sub_pos.mp g
      exact mul_pos g g
  obtain ⟨t, ht, e⟩ : ∃ t : α, 0 < t ∧ 5 * t = 1 := ⟨recip _ five_pos, recip_pos _ five_pos, mul_recip _ five_pos⟩
  have share := mul_pos pos ht
  refine le_iff_not_lt.mp (small _ share) (lt_of_eq_add ?_ share)
  calc (s - s') * (s - s') = (s - s') * (s - s') * (5 * t) := by rw [e]; constructive_ring
    _ = 4 * ((s - s') * (s - s') * t) + (s - s') * (s - s') * t := by constructive_ring

/-- **Along a straight line, a slope is multiplied by the line's slope.** Read a curve f at m·y + b instead of at y: each
step h becomes m·h, so the curve is met m times as fast. Familiar name: the chain rule, for a straight inner line. -/
theorem HasSlope.along_line {f : α → α} {m b r s : α} (h : HasSlope f (m * r + b) s) :
    HasSlope (fun y => f (m * y + b)) r (s * m) := by
  intro ε hε
  have hm := mul_self_nonneg m
  have big : 0 < m * m + 1 := lt_of_lt_of_le zero_lt_one (le_of_eq_add (c := m * m) (by constructive_ring) hm)
  obtain ⟨t, ht, e⟩ : ∃ t, 0 < t ∧ (m * m + 1) * t = 1 := ⟨recip _ big, recip_pos _ big, mul_recip _ big⟩
  obtain ⟨δ, hδ, k⟩ := h (ε * t) (mul_pos hε ht)
  refine ⟨δ * t, mul_pos hδ ht, fun y hy => ?_⟩
  have step : (m * y + b - (m * r + b)) * (m * y + b - (m * r + b)) = m * m * ((y - r) * (y - r)) := by constructive_ring
  have sq := mul_self_nonneg (y - r)
  have near : m * m * ((y - r) * (y - r)) < δ := by
    have := (mul_lt_mul_left big).mpr hy
    rw [show (m * m + 1) * (δ * t) = δ * ((m * m + 1) * t) by constructive_ring, e,
      show δ * 1 = δ by constructive_ring] at this
    exact lt_of_le_of_lt (le_of_eq_add (c := (y - r) * (y - r)) (by constructive_ring) sq) this
  have miss := k (m * y + b) (by rw [step]; exact near)
  rw [step] at miss
  show (f (m * y + b) - f (m * r + b) - s * m * (y - r)) * (f (m * y + b) - f (m * r + b) - s * m * (y - r))
    ≤ ε * ((y - r) * (y - r))
  rw [show f (m * y + b) - f (m * r + b) - s * m * (y - r)
    = f (m * y + b) - f (m * r + b) - s * (m * y + b - (m * r + b)) by constructive_ring]
  refine le_trans miss (le_of_eq_add ?_ (mul_nonneg (mul_nonneg (le_of_lt hε) (le_of_lt ht)) sq))
  calc ε * ((y - r) * (y - r)) = ε * ((m * m + 1) * t) * ((y - r) * (y - r)) := by rw [e]; constructive_ring
    _ = ε * t * (m * m * ((y - r) * (y - r))) + ε * t * ((y - r) * (y - r)) := by constructive_ring

/-- Stretching a curve's heights by m stretches its slope by m. -/
theorem HasSlope.scaled {f : α → α} {r s : α} (h : HasSlope f r s) (m : α) : HasSlope (fun y => f y * m) r (s * m) := by
  intro ε hε
  have hm := mul_self_nonneg m
  have big : 0 < m * m + 1 := lt_of_lt_of_le zero_lt_one (le_of_eq_add (c := m * m) (by constructive_ring) hm)
  obtain ⟨t, ht, e⟩ : ∃ t, 0 < t ∧ (m * m + 1) * t = 1 := ⟨recip _ big, recip_pos _ big, mul_recip _ big⟩
  obtain ⟨δ, hδ, k⟩ := h (ε * t) (mul_pos hε ht)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have sq := mul_self_nonneg (y - r)
  have miss := mul_nonneg hm (le_iff_sub_nonneg.mp (k y hy))
  show (f y * m - f r * m - s * m * (y - r)) * (f y * m - f r * m - s * m * (y - r)) ≤ ε * ((y - r) * (y - r))
  refine le_of_eq_add ?_ (add_nonneg miss (mul_nonneg (mul_nonneg (le_of_lt hε) (le_of_lt ht)) sq))
  calc ε * ((y - r) * (y - r)) = ε * ((m * m + 1) * t) * ((y - r) * (y - r)) := by rw [e]; constructive_ring
    _ = _ := by constructive_ring

/-- The parabola y² has slope 2r at r: the line misses it by exactly h². -/
theorem hasSlope_square (r : α) : HasSlope (fun y => y * y) r (2 * r) := by
  refine hasSlope_of_close (M := 1) (le_of_lt zero_lt_one) (D := 1) zero_lt_one fun y _ => le_of_eq ?_
  show (y * y - r * r - 2 * r * (y - r)) * (y * y - r * r - 2 * r * (y - r)) = _
  constructive_ring

/-- A straight line through 0 has its own slope everywhere. -/
theorem hasSlope_line (m r : α) : HasSlope (fun y => m * y) r m := by
  refine hasSlope_of_close (M := 1) (le_of_lt zero_lt_one) (D := 1) zero_lt_one fun y _ => ?_
  show (m * y - m * r - m * (y - r)) * (m * y - m * r - m * (y - r)) ≤ _
  rw [show m * y - m * r - m * (y - r) = 0 by constructive_ring]
  exact le_of_eq_add (by constructive_ring) (mul_nonneg (le_of_lt zero_lt_one)
    (mul_self_nonneg ((y - r) * (y - r))))

/-! ## How much a curve bends: the slope of its slope -/

/-- u bends by s at x: s is the slope there of u's slope. Familiar name: the second derivative of u at x is s. -/
def Bends (u : α → α) (x s : α) : Prop := ∃ u' : α → α, (∀ y, HasSlope u y (u' y)) ∧ HasSlope u' x s

/-- A curve bends by only one amount at a point. -/
theorem Bends.unique {u : α → α} {x s s' : α} (h : Bends u x s) (h' : Bends u x s') : s = s' := by
  obtain ⟨d, hd, k⟩ := h
  obtain ⟨d', hd', k'⟩ := h'
  have e : d = d' := funext fun y => (hd y).unique (hd' y)
  subst e
  exact k.unique k'

/-- Along a straight line of slope m, a curve bends by m² times as much. -/
theorem Bends.along_line {u : α → α} {m b r s : α} (h : Bends u (m * r + b) s) :
    Bends (fun y => u (m * y + b)) r (s * (m * m)) := by
  obtain ⟨d, hd, k⟩ := h
  refine ⟨fun y => d (m * y + b) * m, fun y => (hd _).along_line, ?_⟩
  have k := (k.along_line (b := b)).scaled m
  rwa [show s * m * m = s * (m * m) by constructive_ring] at k

/-- Stretching a curve's heights by m stretches its bend by m. -/
theorem Bends.scaled {u : α → α} {x s : α} (h : Bends u x s) (m : α) : Bends (fun y => u y * m) x (s * m) := by
  obtain ⟨d, hd, k⟩ := h
  exact ⟨fun y => d y * m, fun y => (hd y).scaled m, k.scaled m⟩

/-- The parabola x² bends by 2 everywhere. -/
theorem bends_square (x : α) : Bends (fun y : α => y * y) x 2 :=
  ⟨fun y => 2 * y, fun y => hasSlope_square y, hasSlope_line 2 x⟩

/-! ## The hyperbola -/

/-- **A hyperbola's slope.** On the curve (y − a)(f(y) − m) = k, for y above a, the slope at r is −k·q², where q is one over
r − a. The picture: the curve is m plus k shared out over the distance from a; moving out by h lowers each share from q to
p = 1/(y − a), and p − q is −p·q·h. So the line misses by exactly k·h²·p·q², a multiple of h².

Recipes: 1/y at r is a = 0, m = 0, k = 1, with slope −1/r². The two curves of a round mass (`RealityCheck.RoundMass`) are
the others in use. -/
theorem hasSlope_hyperbola {f : α → α} {a m k r q : α} (curve : ∀ y, a < y → (y - a) * (f y - m) = k) (hr : a < r)
    (hq : (r - a) * q = 1) : HasSlope f r (-(k * (q * q))) := by
  have hd := lt_iff_sub_pos.mp hr
  obtain ⟨t, ht, e4⟩ : ∃ t : α, 0 < t ∧ 4 * t = 1 := ⟨recip _ four_pos, recip_pos _ four_pos, mul_recip _ four_pos⟩
  refine hasSlope_of_close (M := 4 * (k * k) * (q * q * (q * q) * (q * q))) (D := (r - a) * (r - a) * t)
    (mul_nonneg (mul_nonneg (le_of_lt four_pos) (mul_self_nonneg k))
      (mul_nonneg (mul_nonneg (mul_self_nonneg q) (mul_self_nonneg q)) (mul_self_nonneg q)))
    (mul_pos (mul_pos hd hd) ht) fun y hy => ?_
  -- the step is less than half the way back to a
  have short : 4 * ((y - r) * (y - r)) < (r - a) * (r - a) := by
    have := (mul_lt_mul_left four_pos).mpr hy
    rwa [show 4 * ((r - a) * (r - a) * t) = (r - a) * (r - a) * (4 * t) by constructive_ring, e4,
      show (r - a) * (r - a) * 1 = (r - a) * (r - a) by constructive_ring] at this
  -- so y is still above a
  have hy' : a < y := by
    have gap : a + a < a + r := lt_of_eq_add (by constructive_ring) hd
    rcases lt_or_lt gap (y + y) with g | g
    · have g := lt_iff_sub_pos.mp g
      rw [show y + y - (a + a) = 2 * (y - a) by constructive_ring] at g
      exact lt_iff_sub_pos.mpr (pos_of_mul_pos two_pos g)
    · have u := lt_iff_sub_pos.mp g
      refine absurd (lt_of_eq_add ?_ (mul_pos u (add_pos u (add_pos hd hd)))) (lt_asymm short)
      constructive_ring
  have hp := lt_iff_sub_pos.mp hy'
  obtain ⟨p, ep⟩ : ∃ p, (y - a) * p = 1 := ⟨recip _ hp, mul_recip _ hp⟩
  have fy : f y = m + k * p := by
    calc f y = m + (f y - m) * ((y - a) * p) := by rw [ep]; constructive_ring
      _ = m + (y - a) * (f y - m) * p := by constructive_ring
      _ = m + k * p := by rw [curve y hy']
  have fr : f r = m + k * q := by
    calc f r = m + (f r - m) * ((r - a) * q) := by rw [hq]; constructive_ring
      _ = m + (r - a) * (f r - m) * q := by constructive_ring
      _ = m + k * q := by rw [curve r hr]
  have pq : p - q = -(p * q * (y - r)) := by
    calc p - q = p * 1 - q * 1 := by constructive_ring
      _ = p * ((r - a) * q) - q * ((y - a) * p) := by rw [hq, ep]
      _ = -(p * q * (y - r)) := by constructive_ring
  have miss : f y - f r - -(k * (q * q)) * (y - r) = k * ((y - r) * (y - r)) * (p * (q * q)) := by
    calc f y - f r - -(k * (q * q)) * (y - r) = k * (p - q) + k * (q * q) * (y - r) := by
          rw [fy, fr]; constructive_ring
      _ = k * -(p * q * (y - r)) + k * (q * q) * (y - r) := by rw [pq]
      _ = -(k * q * (y - r)) * (p - q) := by constructive_ring
      _ = -(k * q * (y - r)) * -(p * q * (y - r)) := by rw [pq]
      _ = k * ((y - r) * (y - r)) * (p * (q * q)) := by constructive_ring
  -- with the step that short, p is at most twice q
  have pp : p * p ≤ 4 * (q * q) := by
    have sq := mul_self_nonneg (r - a + 2 * (y - r))
    have w := mul_nonneg (add_nonneg (le_of_lt (lt_iff_sub_pos.mp short)) (add_nonneg sq sq))
      (mul_nonneg (mul_self_nonneg p) (mul_self_nonneg q))
    refine le_of_eq_add ?_ w
    calc 4 * (q * q) = 4 * (q * q) * (1 * 1) := by constructive_ring
      _ = 4 * (q * q) * ((y - a) * p * ((y - a) * p)) := by rw [ep]
      _ = p * p * ((r - a) * q * ((r - a) * q)) + ((r - a) * (r - a) - 4 * ((y - r) * (y - r))
            + ((r - a + 2 * (y - r)) * (r - a + 2 * (y - r)) + (r - a + 2 * (y - r)) * (r - a + 2 * (y - r))))
            * (p * p * (q * q)) := by constructive_ring
      _ = _ := by rw [hq, show p * p * ((1 : α) * 1) = p * p by constructive_ring]
  rw [miss]
  refine le_of_eq_add ?_ (mul_nonneg (mul_nonneg (mul_self_nonneg (k * ((y - r) * (y - r)))) (mul_self_nonneg (q * q)))
    (le_iff_sub_nonneg.mp pp))
  constructive_ring

end RealityCheck.Slope
