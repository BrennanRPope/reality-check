import RealityCheck.Slope

/-!
# Outside a round mass: one curve for clocks and for falling

Draw one curve against the distance r from the middle of a round, still mass: f(r) = 1 − r_s/r, where r_s = 2GM/c². It is
0 at the horizon r_s and climbs toward 1 far away. It is a hyperbola, and two things are read off it (c = 1):

- **Its height is a clock's rate, squared.** A clock held at r gains √f(r) for each unit of far-away time, from
  dτ² = f·dt² (`rate_unique`, `height_eq`).
- **Half its steepness is how fast things fall.** A body moving along a radius has r̈ = −f′(r)/2 = −r_s/(2r²) in its own
  time, Newton's −GM/r², however fast it moves and whatever it is made of (`fall_is_half_the_slope`, `fall`).

**What is put in by hand.** The shape of the curve: f(r) = 1 − r_s/r, with g_tt = −f and g_rr = 1/f, is the known solution
of Einstein's vacuum equations for a round mass (Schwarzschild 1916); that it solves them is not proved here. So is the
geodesic equation, with the usual formula for its two symbols along a radius in such a metric:
r̈ = −Γʳ_tt·ṫ² − Γʳ_rr·ṙ², Γʳ_tt = −½·gʳʳ·∂g_tt, Γʳ_rr = ½·gʳʳ·∂g_rr, gʳʳ = f. **What is worked out:** both slopes, the
fall and the clock's rate.

Nothing takes a square root. Only the squares T = ṫ² and R = ṙ² enter the geodesic equation, so the fall is stated in them,
and a clock's rate is the one number not below zero whose square is f. So it holds on any numbers a theory brings, the
fractions included: a body at rest at r = 2r_s has T = 2, though its ṫ is not a fraction.

Known physics and mathematics; it hands over no model and meets no target. Core Lean only, no choice.
-/

namespace RealityCheck.RoundMass

open Lean.Grind Constructive ConstructiveOrderedField Slope

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]

/-- f is the curve 1 − r_s/r at every distance above zero, said without dividing: y·f(y) = y − r_s. The metric's time part
is g_tt = −f. -/
def IsTimePart (rs : α) (f : α → α) : Prop := ∀ y, 0 < y → y * f y = y - rs

/-- g is 1/f outside the horizon, said without dividing. The metric's distance part is g_rr = g. -/
def IsSpacePart (rs : α) (f g : α → α) : Prop := ∀ y, rs < y → f y * g y = 1

/-- The slope of g_tt = −f is −r_s/r². The curve is the hyperbola y·(−f(y) + 1) = r_s. -/
theorem slope_time {rs r q : α} {f : α → α} (hf : IsTimePart rs f) (hr : 0 < r) (hq : r * q = 1) :
    HasSlope (fun y => -f y) r (-(rs * (q * q))) := by
  refine hasSlope_hyperbola (a := 0) (m := -1) (fun y hy => ?_) hr ?_
  · calc (y - 0) * (-f y - -1) = y - y * f y := by constructive_ring
      _ = y - (y - rs) := by rw [hf y hy]
      _ = rs := by constructive_ring
  · rw [show r - 0 = r by constructive_ring]; exact hq

/-- The slope of g_rr = 1/f is −r_s/(r − r_s)². It is the same hyperbola moved out by r_s: (y − r_s)·(g(y) − 1) = r_s. -/
theorem slope_space {rs r q : α} {f g : α → α} (h0 : 0 ≤ rs) (hf : IsTimePart rs f) (hg : IsSpacePart rs f g)
    (hr : rs < r) (hq : (r - rs) * q = 1) : HasSlope g r (-(rs * (q * q))) := by
  refine hasSlope_hyperbola (a := rs) (m := 1) (fun y hy => ?_) hr hq
  calc (y - rs) * (g y - 1) = (y - rs) * g y - (y - rs) := by constructive_ring
    _ = y * f y * g y - (y - rs) := by rw [hf y (lt_of_le_of_lt h0 hy)]
    _ = y * (f y * g y) - (y - rs) := by constructive_ring
    _ = y * 1 - (y - rs) := by rw [hg y hy]
    _ = rs := by constructive_ring

/-- **A body falls at half the slope.** Take any body moving along a radius outside the horizon, with T = ṫ² and R = ṙ² and
a four-velocity of unit length (−f·T + R/f = −1), and let A be the acceleration the geodesic equation gives it (written
doubled, so no half is needed). Then 2A is the slope of g_tt = −f, so A is minus half the slope of f.

Why: f·g is 1, so the two slopes are tied, f·∂g_rr = g_rr·∂g_tt, and 2A comes out as ∂g_tt times f·T − R/f, which is 1.
How fast the body moves drops out, and what it is made of never came in. T and R stand for squares, so in use they are not
below zero; the proof doesn't need that, so it isn't asked. -/
theorem fall_is_half_the_slope {rs r dtt drr T R A : α} {f g : α → α} (h0 : 0 ≤ rs) (hr : rs < r)
    (hf : IsTimePart rs f) (hg : IsSpacePart rs f g)
    (htt : HasSlope (fun y => -f y) r dtt) (hrr : HasSlope g r drr)
    (unit : -f r * T + g r * R = -1) (geodesic : 2 * A = f r * dtt * T - f r * drr * R) : 2 * A = dtt := by
  have hr0 : 0 < r := lt_of_le_of_lt h0 hr
  have hd := lt_iff_sub_pos.mp hr
  obtain ⟨p, ep⟩ : ∃ p, r * p = 1 := ⟨recip _ hr0, mul_recip _ hr0⟩
  obtain ⟨q, eq⟩ : ∃ q, (r - rs) * q = 1 := ⟨recip _ hd, mul_recip _ hd⟩
  have ett := htt.unique (slope_time hf hr0 ep)
  have err := hrr.unique (slope_space h0 hf hg hr eq)
  have fr : f r = (r - rs) * p := by
    calc f r = f r * 1 := by constructive_ring
      _ = f r * (r * p) := by rw [ep]
      _ = r * f r * p := by constructive_ring
      _ = (r - rs) * p := by rw [hf r hr0]
  have gr : g r = r * q := by
    calc g r = g r * 1 := by constructive_ring
      _ = g r * ((r - rs) * q) := by rw [eq]
      _ = g r * (r * f r * q) := by rw [hf r hr0]
      _ = r * q * (f r * g r) := by constructive_ring
      _ = r * q * 1 := by rw [hg r hr]
      _ = r * q := by constructive_ring
  have tied : f r * drr = g r * dtt := by
    calc f r * drr = (r - rs) * p * -(rs * (q * q)) := by rw [fr, err]
      _ = -(rs * (p * q)) * ((r - rs) * q) := by constructive_ring
      _ = -(rs * (p * q)) * (r * p) := by rw [eq, ep]
      _ = r * q * -(rs * (p * p)) := by constructive_ring
      _ = g r * dtt := by rw [gr, ett]
  calc 2 * A = f r * dtt * T - f r * drr * R := geodesic
    _ = f r * dtt * T - g r * dtt * R := by rw [tied]
    _ = dtt * -(-f r * T + g r * R) := by constructive_ring
    _ = dtt * -(-1) := by rw [unit]
    _ = dtt := by constructive_ring

/-- **The fall worked out:** 2r²·A = −r_s, so A = −r_s/(2r²) = −GM/r². -/
theorem fall {rs r dtt drr T R A : α} {f g : α → α} (h0 : 0 ≤ rs) (hr : rs < r)
    (hf : IsTimePart rs f) (hg : IsSpacePart rs f g)
    (htt : HasSlope (fun y => -f y) r dtt) (hrr : HasSlope g r drr)
    (unit : -f r * T + g r * R = -1) (geodesic : 2 * A = f r * dtt * T - f r * drr * R) :
    2 * (r * r) * A = -rs := by
  have hr0 : 0 < r := lt_of_le_of_lt h0 hr
  obtain ⟨p, ep⟩ : ∃ p, r * p = 1 := ⟨recip _ hr0, mul_recip _ hr0⟩
  have ett := htt.unique (slope_time hf hr0 ep)
  calc 2 * (r * r) * A = r * r * (2 * A) := by constructive_ring
    _ = r * r * -(rs * (p * p)) := by rw [fall_is_half_the_slope h0 hr hf hg htt hrr unit geodesic, ett]
    _ = -(rs * (r * p * (r * p))) := by constructive_ring
    _ = -(rs * (1 * 1)) := by rw [ep]
    _ = -rs := by constructive_ring

/-- **The curve's height at a place named by s.** At the distance where r·(1 − s²) = r_s, the curve's height is s². -/
theorem height_eq {rs r s : α} {f : α → α} (hf : IsTimePart rs f) (hr : 0 < r) (place : r * (1 - s * s) = rs) :
    f r = s * s := by
  obtain ⟨p, ep⟩ : ∃ p, r * p = 1 := ⟨recip _ hr, mul_recip _ hr⟩
  calc f r = f r * 1 := by constructive_ring
    _ = f r * (r * p) := by rw [ep]
    _ = r * f r * p := by constructive_ring
    _ = (r - r * (1 - s * s)) * p := by rw [hf r hr, place]
    _ = s * s * (r * p) := by constructive_ring
    _ = s * s := by rw [ep]; constructive_ring

/-- **So a clock held there runs at s,** and at nothing else: s is the one rate not below zero whose square is the curve's
height (dτ² = f·dt²). -/
theorem rate_unique {rs r s w : α} {f : α → α} (hf : IsTimePart rs f) (hr : 0 < r) (place : r * (1 - s * s) = rs)
    (hs : 0 ≤ s) (hw : 0 ≤ w) (clock : w * w = f r) : w = s :=
  eq_of_mul_self_eq hw hs (clock.trans (height_eq hf hr place))

end RealityCheck.RoundMass
