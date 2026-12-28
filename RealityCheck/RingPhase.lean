import RealityCheck.GridWaves
import RealityCheck.QuarterTurn

/-!
# The ring's own root of 1, and its phase, without choice

On a ring of N points a clock and a shift differ by a power of any ζ with ζᴺ = 1 (`GridWaves.ring_rule`). Here is the ring's own ζ: the
hand that goes once round in N equal ticks (`omega`, familiar name e^(2πi/N)). The picture: cut a full turn into N equal ticks; after
all of them the hand is back (`omega_pow`).

Give place and momentum the same even spacing a, with a² one tick (`spacing_sq`, familiar name √(2π/N)). Then the ring's phase after m
steps of one and n of the other is the line's phase at the grid points m·a and n·a, exactly (`phase_grid`): m·n ticks are the
rectangle m·a by n·a. So the ring keeps the line's rule at its grid points (`ring_phase`). As the ring gets more points the spacing
goes to 0 (`spacing_small`), every place on the line has grid points near it (`near_point`), and the ring's phases there close in on
the line's (`phase_limit`): the line's rule is the limit of the ring's.

Known mathematics (Weyl 1927). N is written as N + 1, so there is always a point. On the constructive reals; core Lean only, no choice.
-/

namespace RealityCheck.RingPhase

open Lean.Grind Constructive ConstructiveOrderedField ConstructiveReal SettlingRun GridWaves QuarterTurn Slope Area
local notation "R" => ConstructiveReal

/-! ## Turning n times by the same amount -/

theorem times_zero (a : R) : ofFraction ((0 : Nat) : Fraction) * a = 0 :=
  (congrArg (· * a) (congrArg ofFraction (show ((0 : Nat) : Fraction) = 0 by decide +kernel))).trans
    (show (0 : R) * a = 0 by constructive_ring)

theorem times_succ (n : Nat) (a : R) : ofFraction ((n + 1 : Nat) : Fraction) * a = ofFraction (n : Fraction) * a + a := by
  rw [WholeRoot.cast_succ n]
  show (ofFraction (n : Fraction) + 1) * a = _
  constructive_ring

/-- Turning by n times a is n turns by a. -/
theorem turn_times (a : R) (n : Nat) : turn (ofFraction (n : Fraction) * a) = turn a ^ n := by
  induction n with
  | zero => exact (congrArg turn (times_zero a)).trans (turn_zero.trans (Semiring.pow_zero (turn a)).symm)
  | succ n ih =>
    calc turn (ofFraction ((n + 1 : Nat) : Fraction) * a) = turn (ofFraction (n : Fraction) * a + a) := congrArg turn (times_succ n a)
      _ = turn (ofFraction (n : Fraction) * a) * turn a := turn_add _ _
      _ = turn a ^ n * turn a := congrArg (· * turn a) ih
      _ = turn a ^ (n + 1) := (Semiring.pow_succ (turn a) n).symm

/-! ## The ring's tick and its root -/

/-- One tick on a ring of N + 1 points: a full turn's (N + 1)-th part. Familiar name: 2π/(N + 1). -/
def tick (N : Nat) : R := 4 * quarterTurn * ofFraction ((N + 1 : Nat) : Fraction)⁻¹

/-- N + 1 ticks make a full turn. -/
theorem ticks_round (N : Nat) : ofFraction ((N + 1 : Nat) : Fraction) * tick N = 4 * quarterTurn := by
  have i : ofFraction ((N + 1 : Nat) : Fraction) * ofFraction ((N + 1 : Nat) : Fraction)⁻¹ = 1 :=
    congrArg ofFraction (WholeRoot.part_inv N)
  unfold tick
  generalize ofFraction ((N + 1 : Nat) : Fraction)⁻¹ = d at *; generalize ofFraction ((N + 1 : Nat) : Fraction) = c at *
  calc c * (4 * quarterTurn * d) = 4 * quarterTurn * (c * d) := by constructive_ring
    _ = 4 * quarterTurn := by rw [i]; constructive_ring

/-- The ring's own root of 1: the hand after one tick. Familiar name: e^(2πi/(N + 1)). -/
def omega (N : Nat) : Cx R := turn (tick N)

/-- After N + 1 ticks the hand is back where it started. -/
theorem omega_pow (N : Nat) : omega N ^ (N + 1) = 1 :=
  (turn_times (tick N) (N + 1)).symm.trans ((congrArg turn (ticks_round N)).trans turn_full)

theorem tick_pos (N : Nat) : 0 < tick N :=
  mul_pos (mul_pos four_pos (lt_of_lt_of_le zero_lt_one one_le_quarter)) (lt_of_fractions (p := 0) (WholeRoot.part_pos N))

/-! ## The grid's spacing, and the phase at its points -/

/-- The spacing of the grid, in place and in momentum alike: the side of a square as large as one tick. Familiar name: √(2π/(N + 1)). -/
def spacing (N : Nat) : R := root 1 (tick N)

theorem spacing_sq (N : Nat) : spacing N * spacing N = tick N := by
  have := root_pow 1 (le_of_lt (tick_pos N))
  rwa [show root 1 (tick N) ^ (1 + 1) = spacing N * spacing N by
    show 1 * spacing N * spacing N = _; constructive_ring] at this

theorem spacing_nonneg (N : Nat) : 0 ≤ spacing N := root_nonneg _ _

/-- **The ring's phase is the line's at the grid points**: m·n ticks turn the hand as far as the line does over the rectangle m·a by
n·a. Familiar form: ω^(mn) = e^(i(ma)(na)). -/
theorem phase_grid (N m n : Nat) :
    omega N ^ (m * n) = turn (ofFraction (m : Fraction) * spacing N * (ofFraction (n : Fraction) * spacing N)) := by
  refine (turn_times (tick N) (m * n)).symm.trans (congrArg turn ?_)
  have e : ofFraction ((m * n : Nat) : Fraction) = ofFraction (m : Fraction) * ofFraction (n : Fraction) :=
    congrArg ofFraction (OrderedFieldFacts.natCast_mul m n)
  rw [e, ← spacing_sq N]
  constructive_ring

/-- **Clock and shift on the ring, with the line's own phase**: shifting by n places after m ticks of the clock differs from the other
order by e^(i(ma)(na)), exactly, for every wave on the ring. That factor is the power ω^(mn) of the ring's own rule (`ticks_power`). -/
theorem ring_phase (N m n : Nat) (f : Nat → Cx R) (j : Nat) :
    shift (N + 1) n (clock (omega N ^ m) f) j
      = turn (ofFraction (m : Fraction) * spacing N * (ofFraction (n : Fraction) * spacing N))
        * clock (omega N ^ m) (shift (N + 1) n f) j := by
  rw [ring_rule_ticks (omega_pow N), phase_grid]

/-- **The spacing goes to 0** as the ring gets more points: below any margin from some number of points on. -/
theorem spacing_small {ε : Fraction} (hε : 0 < ε) : ∃ M, ∀ N, M ≤ N → spacing N ≤ ofFraction ε := by
  obtain ⟨M, hM⟩ := WholeRoot.step_small (OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos hε hε)
    (show (0 : Fraction) < 1 / 8 by decide +kernel))
  refine ⟨M, fun N hN => le_of_mul_self_le (of_fractions (p := 0) (OrderedFieldFacts.le_of_lt hε)) ?_⟩
  rw [spacing_sq]
  have d0 : (0 : R) ≤ ofFraction ((N + 1 : Nat) : Fraction)⁻¹ :=
    of_fractions (p := 0) (OrderedFieldFacts.le_of_lt (WholeRoot.part_pos N))
  have four0 : (0 : R) ≤ 4 := le_of_lt four_pos
  have wide : tick N ≤ 8 * ofFraction ((N + 1 : Nat) : Fraction)⁻¹ :=
    le_of_eq_add (c := 4 * ((2 - quarterTurn) * ofFraction ((N + 1 : Nat) : Fraction)⁻¹)) (by unfold tick; constructive_ring)
      (mul_nonneg four0 (mul_nonneg (le_iff_sub_nonneg.mp quarter_le_two) d0))
  refine le_trans wide (show ofFraction (8 * ((N + 1 : Nat) : Fraction)⁻¹) ≤ ofFraction (ε * ε) from of_fractions ?_)
  have q : (8 : Fraction) * (1 / 8) = 1 := by decide +kernel
  calc 8 * ((N + 1 : Nat) : Fraction)⁻¹ ≤ 8 * (ε * ε * (1 / 8)) :=
        OrderedFieldFacts.mul_le_mul_of_nonneg_left (hM N hN) (by decide +kernel)
    _ = 8 * (1 / 8) * (ε * ε) := by constructive_ring
    _ = ε * ε := by rw [q]; constructive_ring

/-! ## Every place on the line has a grid point near it -/

theorem near_above {a : R} (ha : 0 < a) (j : Nat) : ∀ {x : R}, 0 ≤ x → x ≤ ofFraction (j : Fraction) * a →
    ∃ n : Nat, Within (ofFraction (n : Fraction) * a) x (2 * a) := by
  have a0 := le_of_lt ha
  have wide : 0 ≤ 2 * a := mul_nonneg (le_of_lt two_pos) a0
  -- a place no further than two steps out is near the start
  have first : ∀ {x : R}, 0 ≤ x → x ≤ 2 * a → Within (ofFraction ((0 : Nat) : Fraction) * a) x (2 * a) := fun {x} x0 h => by
    rw [times_zero]
    exact ⟨le_of_eq_add (c := x + 2 * a) (by constructive_ring) (add_nonneg x0 wide),
      le_trans h (le_of_eq_add (c := 0) (by constructive_ring) (le_refl 0))⟩
  induction j with
  | zero =>
    intro x x0 h
    rw [times_zero] at h
    exact ⟨0, first x0 (le_trans h wide)⟩
  | succ j ih =>
    intro x x0 h
    rcases lt_or_lt (lt_of_eq_add (a := a) (b := 2 * a) (c := a) (by constructive_ring) ha) x with k | k
    · -- past the first step: step back once, and use the grid point found there
      have back : x - a ≤ ofFraction (j : Fraction) * a := by
        rw [times_succ] at h
        have := le_iff_sub_nonneg.mp h
        exact le_of_eq_add (c := ofFraction (j : Fraction) * a + a - x) (by constructive_ring) this
      obtain ⟨n, hn⟩ := ih (le_iff_sub_nonneg.mp (le_of_lt k)) back
      obtain ⟨g1, g2⟩ := hn.gaps
      refine ⟨n + 1, ?_⟩
      rw [times_succ]
      refine Within.of_gaps ?_ ?_
      · rwa [show x + 2 * a - (ofFraction (n : Fraction) * a + a) = x - a + 2 * a - ofFraction (n : Fraction) * a by constructive_ring]
      · rwa [show ofFraction (n : Fraction) * a + a + 2 * a - x = ofFraction (n : Fraction) * a + 2 * a - (x - a) by constructive_ring]
    · exact ⟨0, first x0 (le_of_lt k)⟩

/-- **A grid point near any place**: for any spacing a above 0, some whole number of steps, forwards or back, ends within 2a of s. The
nearest one can't be picked, since that would mean comparing two numbers that may be equal; one within two steps can. -/
theorem near_point {a : R} (ha : 0 < a) (s : R) : ∃ k : Int, Within (ofFraction (k : Fraction) * a) s (2 * a) := by
  obtain ⟨r, e⟩ : ∃ r, a * r = 1 := ⟨ConstructiveOrderedField.recip a ha, ConstructiveOrderedField.mul_recip a ha⟩
  obtain ⟨K, hK⟩ := exists_whole_above ((s * s + 1) * r)
  have hK : (s * s + 1) * r ≤ ofFraction (K : Fraction) := hK
  obtain ⟨up, down⟩ := size_below s
  have far : s * s + 1 ≤ ofFraction (K : Fraction) * a := by
    refine le_of_eq_add (c := (ofFraction (K : Fraction) - (s * s + 1) * r) * a) ?_ (mul_nonneg (le_iff_sub_nonneg.mp hK) (le_of_lt ha))
    generalize ofFraction (K : Fraction) = k
    calc k * a = (s * s + 1) * (a * r) + (k - (s * s + 1) * r) * a := by constructive_ring
      _ = s * s + 1 + (k - (s * s + 1) * r) * a := by rw [e]; constructive_ring
  have two : ofFraction ((K + K : Nat) : Fraction) = ofFraction (K : Fraction) + ofFraction (K : Fraction) :=
    congrArg ofFraction (OrderedFieldFacts.natCast_add K K)
  have x0 : 0 ≤ s + ofFraction (K : Fraction) * a := by
    have := add_nonneg (le_iff_sub_nonneg.mp down) (le_iff_sub_nonneg.mp far)
    rwa [show s - -(s * s + 1) + (ofFraction (K : Fraction) * a - (s * s + 1)) = s + ofFraction (K : Fraction) * a
      by constructive_ring] at this
  have x1 : s + ofFraction (K : Fraction) * a ≤ ofFraction ((K + K : Nat) : Fraction) * a := by
    rw [two]
    exact le_of_eq_add (c := ofFraction (K : Fraction) * a - s) (by constructive_ring) (le_iff_sub_nonneg.mp (le_trans up far))
  obtain ⟨n, hn⟩ := near_above ha (K + K) x0 x1
  have c : ofFraction ((((n : Int) + -(K : Int) : Int)) : Fraction) = ofFraction (n : Fraction) + -ofFraction (K : Fraction) :=
    congrArg ofFraction (show ((((n : Int) + -(K : Int) : Int)) : Fraction) = (n : Fraction) + -(K : Fraction)
      from OrderedFieldFacts.intCast_add (n : Int) (-(K : Int)))
  obtain ⟨g1, g2⟩ := hn.gaps
  refine ⟨(n : Int) + -(K : Int), ?_⟩
  rw [c]
  generalize ofFraction (n : Fraction) = u at *; generalize ofFraction (K : Fraction) = k at *
  refine Within.of_gaps ?_ ?_
  · rwa [show s + 2 * a - (u + -k) * a = s + k * a + 2 * a - u * a by constructive_ring]
  · rwa [show (u + -k) * a + 2 * a - s = u * a + 2 * a - (s + k * a) by constructive_ring]

/-! ## Turning by nearly the same amount -/

/-- Both parts of a hand of length 1 lie between −1 and 1. -/
theorem hand_within (a : R) : (cos a ≤ 1 ∧ -1 ≤ cos a) ∧ (sin a ≤ 1 ∧ -1 ≤ sin a) := by
  have one : cos a * cos a + sin a * sin a = 1 := normSq_turn a
  have h0 : (0 : R) ≤ 1 := le_of_lt zero_lt_one
  constructor
  · refine within_of_mul_self_le h0 (le_of_eq_add (c := sin a * sin a) ?_ (mul_self_nonneg _))
    rw [one]; constructive_ring
  · refine within_of_mul_self_le h0 (le_of_eq_add (c := cos a * cos a) ?_ (mul_self_nonneg _))
    rw [show sin a * sin a + cos a * cos a = cos a * cos a + sin a * sin a by constructive_ring, one]; constructive_ring

/-- **Nearly the same turn ends at nearly the same place**: two turns within e of each other, e at most 1, leave the hand within 3e
each way. -/
theorem turn_near {u v e : R} (e0 : 0 ≤ e) (e1 : e ≤ 1) (h : Within u v e) :
    Within (cos u) (cos v) (3 * e) ∧ Within (sin u) (sin v) (3 * e) := by
  obtain ⟨g1, g2⟩ := h.gaps
  have up : u - v ≤ e := le_of_eq_add (c := v + e - u) (by constructive_ring) g1
  have down : -e ≤ u - v := le_of_eq_add (c := u + e - v) (by constructive_ring) g2
  obtain ⟨⟨c1, c2⟩, ⟨s1, s2⟩⟩ := turn_tick e0 e1 up down
  have small : 0 ≤ e - e * e := by
    have := mul_nonneg e0 (le_iff_sub_nonneg.mp e1)
    rwa [show e * (1 - e) = e - e * e by constructive_ring] at this
  -- the difference u − v is a turn that hardly moves the hand
  have c : Within (cos (u - v)) 1 e :=
    ⟨le_trans c1 (le_of_eq_add (c := e - e * e) (by constructive_ring) small),
      le_of_eq_add (c := (cos (u - v) - (1 + -(e * e))) + (e - e * e)) (by constructive_ring)
        (add_nonneg (le_iff_sub_nonneg.mp c2) small)⟩
  have s : Within (sin (u - v)) 0 (2 * e) :=
    ⟨le_of_eq_add (c := (u - v + e * e - sin (u - v)) + (e - (u - v)) + (e - e * e)) (by constructive_ring)
        (add_nonneg (add_nonneg (le_iff_sub_nonneg.mp s1) (le_iff_sub_nonneg.mp up)) small),
      le_of_eq_add (c := (sin (u - v) - (u - v + -(e * e))) + ((u - v) - -e) + (e - e * e)) (by constructive_ring)
        (add_nonneg (add_nonneg (le_iff_sub_nonneg.mp s2) (le_iff_sub_nonneg.mp down)) small)⟩
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hand_within v
  have nb1 : -sin v ≤ 1 := le_of_eq_add (c := sin v - -1) (by constructive_ring) (le_iff_sub_nonneg.mp b2)
  have nb2 : -1 ≤ -sin v := le_of_eq_add (c := 1 - sin v) (by constructive_ring) (le_iff_sub_nonneg.mp b1)
  have split : u = v + (u - v) := by constructive_ring
  have cu : cos u = cos v * cos (u - v) + -sin v * sin (u - v) := by
    calc cos u = cos (v + (u - v)) := congrArg cos split
      _ = cos v * cos (u - v) - sin v * sin (u - v) := cos_add _ _
      _ = _ := by constructive_ring
  have su : sin u = cos v * sin (u - v) + sin v * cos (u - v) := (congrArg sin split).trans (sin_add _ _)
  rw [cu, su]
  have x := (c.times a1 a2).add (s.times nb1 nb2)
  have y := (s.times a1 a2).add (c.times b1 b2)
  rw [show cos v * 1 + -sin v * 0 = cos v by constructive_ring] at x
  rw [show cos v * 0 + sin v * 1 = sin v by constructive_ring] at y
  exact ⟨x.wider (le_of_eq (by constructive_ring)), y.wider (le_of_eq (by constructive_ring))⟩

/-! ## The line's rule is the ring's, as the ring grows -/

/-- The spacing is above 0. -/
theorem spacing_pos (N : Nat) : 0 < spacing N := by
  have b0 := spacing_nonneg N
  have sq : 0 < spacing N * spacing N := by rw [spacing_sq]; exact tick_pos N
  have wide := le_iff_sub_nonneg.mp (size_below (spacing N)).1
  generalize spacing N = b at *
  exact pos_of_mul_pos (add_pos sq zero_lt_one)
    (lt_of_lt_of_le sq (le_of_eq_add (c := (b * b + 1 - b) * b) (by constructive_ring) (mul_nonneg wide b0)))

/-- The phase after m steps of place and n of momentum, forwards or back: m·n ticks. For whole numbers not below 0 it is the power
ω^(mn) (`ticks_power`), and a step back undoes a step forward (`turn_add`). -/
theorem phase_grid_int (N : Nat) (m n : Int) : turn (ofFraction ((m * n : Int) : Fraction) * tick N)
    = turn (ofFraction (m : Fraction) * spacing N * (ofFraction (n : Fraction) * spacing N)) := by
  have e : ofFraction ((m * n : Int) : Fraction) = ofFraction (m : Fraction) * ofFraction (n : Fraction) :=
    congrArg ofFraction (OrderedFieldFacts.intCast_mul m n)
  refine congrArg turn ?_
  rw [e, ← spacing_sq N]
  constructive_ring

/-- For whole numbers not below 0 the m·n ticks are the power ω^(mn) that the ring's rule has (`ring_rule_ticks`). -/
theorem ticks_power (N m n : Nat) : turn (ofFraction ((((m : Int) * (n : Int) : Int)) : Fraction) * tick N) = omega N ^ (m * n) := by
  have e : ((((m : Int) * (n : Int) : Int)) : Fraction) = ((m * n : Nat) : Fraction) :=
    (OrderedFieldFacts.intCast_mul_natCast (m : Int) n).trans
      ((congrArg (· * (n : Fraction)) (OrderedFieldFacts.intCast_natCast m)).trans (OrderedFieldFacts.natCast_mul m n).symm)
  exact (congrArg (fun q => turn (ofFraction q * tick N)) e).trans (turn_times (tick N) (m * n))

/-- **The line's rule is the limit of the ring's.** Take any place s and momentum t on the line and any margin ε. From some number of
points on, the ring's phase at every pair of grid points within two steps of them is within ε of the line's e^(ist), and such pairs
exist (`near_point`). -/
theorem phase_limit (s t : R) {ε : R} (hε : 0 < ε) : ∃ M, ∀ N, M ≤ N → ∀ m n : Int,
    Within (ofFraction (m : Fraction) * spacing N) s (2 * spacing N) →
    Within (ofFraction (n : Fraction) * spacing N) t (2 * spacing N) →
    Within (turn (ofFraction ((m * n : Int) : Fraction) * tick N)).re (turn (s * t)).re ε ∧
      Within (turn (ofFraction ((m * n : Int) : Fraction) * tick N)).im (turn (s * t)).im ε := by
  -- how much the rectangle can miss by, in steps
  have s0 := mul_self_nonneg s; have t0 := mul_self_nonneg t
  have one0 : (0 : R) ≤ 1 := le_of_lt zero_lt_one
  have two0 : (0 : R) ≤ 2 := le_of_lt two_pos
  have C0 : 0 ≤ s * s + t * t + 3 := add_nonneg (add_nonneg s0 t0) (of_fractions (p := 0) (q := 3) (by decide +kernel))
  have six0 : (0 : R) ≤ 6 := of_fractions (p := 0) (q := 6) (by decide +kernel)
  obtain ⟨g, g0, g1, gε⟩ := exists_below_both zero_lt_one hε
  obtain ⟨η, η0, hη⟩ := exists_share g0 (mul_nonneg six0 C0)
  obtain ⟨δ, δ0, hδ⟩ := exists_fraction_below η0
  obtain ⟨M, hM⟩ := spacing_small δ0
  refine ⟨M, fun N hN m n hm hn => ?_⟩
  rw [phase_grid_int]
  have aη : spacing N ≤ η := le_trans (hM N hN) (le_of_lt hδ)
  have a0 := spacing_nonneg N
  generalize ofFraction (m : Fraction) * spacing N = x at *; generalize ofFraction (n : Fraction) * spacing N = y at *
  generalize spacing N = a at *
  -- three times the miss still fits under g, and so under 1 and under ε
  have fit : 3 * ((s * s + t * t + 3) * (2 * a)) ≤ g := by
    refine le_trans (le_of_eq_add (c := 6 * (s * s + t * t + 3) * (η - a)) ?_
      (mul_nonneg (mul_nonneg six0 C0) (le_iff_sub_nonneg.mp aη))) hη
    constructive_ring
  have miss0 : 0 ≤ (s * s + t * t + 3) * (2 * a) := mul_nonneg C0 (mul_nonneg two0 a0)
  have miss1 : (s * s + t * t + 3) * (2 * a) ≤ 1 :=
    le_trans (le_of_eq_add (c := 2 * ((s * s + t * t + 3) * (2 * a))) (by constructive_ring) (mul_nonneg two0 miss0))
      (le_trans fit (le_of_lt g1))
  have a1 : 2 * a ≤ 1 := by
    refine le_trans (le_of_eq_add (c := (s * s + t * t + 2) * (2 * a)) (by constructive_ring) (mul_nonneg ?_ (mul_nonneg two0 a0))) miss1
    exact add_nonneg (add_nonneg s0 t0) two0
  -- the rectangle x by y against s by t: move one side, then the other
  obtain ⟨ty1, ty2⟩ := size_below t
  obtain ⟨h1, h2⟩ := hn.gaps
  have yu : y ≤ t * t + 2 :=
    le_of_eq_add (c := (t + 2 * a - y) + (t * t + 1 - t) + (1 - 2 * a)) (by constructive_ring)
      (add_nonneg (add_nonneg h1 (le_iff_sub_nonneg.mp ty1)) (le_iff_sub_nonneg.mp a1))
  have yd : -(t * t + 2) ≤ y :=
    le_of_eq_add (c := (y + 2 * a - t) + (t - -(t * t + 1)) + (1 - 2 * a)) (by constructive_ring)
      (add_nonneg (add_nonneg h2 (le_iff_sub_nonneg.mp ty2)) (le_iff_sub_nonneg.mp a1))
  have side := hm.times yu yd
  have other := hn.scaled s
  rw [show y * s = s * y by constructive_ring, show y * x = x * y by constructive_ring] at side
  have near : Within (x * y) (s * t) ((s * s + t * t + 3) * (2 * a)) :=
    (side.trans other).wider (le_of_eq (by constructive_ring))
  obtain ⟨re, im⟩ := turn_near miss0 miss1 near
  exact ⟨re.wider (le_trans fit (le_of_lt gε)), im.wider (le_trans fit (le_of_lt gε))⟩

end RealityCheck.RingPhase
