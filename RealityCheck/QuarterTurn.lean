import RealityCheck.Area
import RealityCheck.Turning

/-!
# The quarter turn, without choosing anything

There is a constructive real where cosine is 0 and sine is 1: `quarterTurn`, whose familiar name is π/2. So i is a quarter turn (`turn_quarter`), −1 is
two of them (`turn_half`) and four bring the hand back to where it started (`turn_full`).

It is built by walking to it. Stand at p on the circle, a little short of the top, and go on by cos p, which is how far the hand still
leans to the side. The picture: near the top the lean and the way left to go are the same to within a small multiple of the lean's
square. Start at 3/2, take cos p from the first few terms of its series, a term more each time, and every step is a fraction (`aim`).
Each step is kept below a bound, a quarter at first, and leaves the lean under half of that bound (`next_lean`), so the next step can be
kept below half of it (`closing`). The bound halves every time, so the walk settles, and where it settles nothing is left to lean. One
step alone need not shrink the lean, since the series is cut short; the bound is what the proof goes by.

The place lies between 1 and 2 (`one_le_quarter`, `quarter_le_two`), and on paper that is what earns it the name: cosine is 0 only once
there. That it is the only such place isn't proved here, and nothing uses it.

No zero is searched for by comparing numbers, which on constructive reals can't be done, and no area or angle formula is needed. Known
mathematics (the first positive zero of cosine is how π is often defined; the walk p ↦ p + cos p is an old way to compute it). Root
Composition has the same facts for its own π, built from angle sums (its page 9.2.5.4.12). Core Lean only, no choice.
-/

namespace RealityCheck.QuarterTurn

open Lean.Grind Constructive ConstructiveOrderedField ConstructiveReal SettlingRun Area Slope ExpSeries TurnSeries
local notation "R" => ConstructiveReal

/-! ## One step of the walk -/

section Step
variable {c C S a b δ : R}

/-- **Each step leaves the lean under half of the step's bound.** Here C and S are the hand's lean and height at p, c the step taken, a and b the
lean and height of the hand turned by c alone, and 64·δ bounds the step: with c within δ of C, a within (64δ)² of 1 and b within
(64δ)² of c, the new lean C·a − S·b is within 31·δ of 0, under half of 64·δ, and the new height S·a + C·b stays above a half. -/
theorem next_lean (h0 : 0 ≤ δ) (h1 : 256 * δ ≤ 1) (one : C * C + S * S = 1) (high : 1 ≤ 2 * S) (near : Within c C δ)
    (size : Within c 0 (64 * δ)) (ha : Within a 1 (64 * δ * (64 * δ))) (hb : Within b c (64 * δ * (64 * δ))) :
    Within (C * a - S * b) 0 (31 * δ) ∧ 1 ≤ 2 * (S * a + C * b) := by
  have two : (0 : R) ≤ 2 := le_of_lt two_pos
  have one0 : (0 : R) ≤ 1 := le_of_lt zero_lt_one
  have t := le_iff_sub_nonneg.mp h1
  have S0 : 0 ≤ S := of_twice (le_trans one0 high)
  have S1 : S ≤ 1 := le_of_mul_self_le one0 (le_of_eq_add (c := C * C) (by
    calc (1 : R) * 1 = 1 := by constructive_ring
      _ = C * C + S * S := one.symm
      _ = S * S + C * C := by constructive_ring) (mul_self_nonneg C))
  have rest := le_iff_sub_nonneg.mp S1
  have m1 : -(1 : R) ≤ S := le_trans (le_of_eq_add (c := 1) (by constructive_ring) one0) S0
  -- the lean is at most 65δ
  have lean : Within C 0 (65 * δ) := (near.symm.trans size).wider (le_of_eq (by constructive_ring))
  obtain ⟨l1, l2⟩ := lean
  have l1 : C ≤ 65 * δ := le_trans l1 (le_of_eq (by constructive_ring))
  have l2 : -(65 * δ) ≤ C := le_of_eq_add (c := C + 65 * δ - 0) (by constructive_ring) (le_iff_sub_nonneg.mp l2)
  have flat := mul_self_le_of_within l1 l2
  -- the height misses 1 by at most the lean's square
  have short : 1 - S ≤ 65 * δ * (65 * δ) := le_trans (le_of_eq_add (c := (1 - S) * S) (by
    calc C * C = C * C + S * S - S * S := by constructive_ring
      _ = 1 - S + (1 - S) * S := by rw [one]; constructive_ring) (mul_nonneg rest S0)) flat
  have down0 : -(65 * δ * (65 * δ)) ≤ 1 - S :=
    le_of_eq_add (c := (1 - S) + 65 * δ * (65 * δ)) (by constructive_ring) (add_nonneg rest (mul_self_nonneg (65 * δ)))
  obtain ⟨n1, n2⟩ := near.gaps
  obtain ⟨p1, p2⟩ := (size.times short down0).gaps
  obtain ⟨q1, q2⟩ := (ha.times l1 l2).gaps
  obtain ⟨r1, r2⟩ := (hb.times S1 m1).gaps
  obtain ⟨u1, _⟩ := (ha.times S1 m1).symm.gaps
  obtain ⟨_, v2⟩ := ((hb.trans size).times l1 l2).gaps
  have sq := mul_self_nonneg δ
  -- what is left of the 31δ, with 256δ at most 1
  have room : 0 ≤ δ * (5 + 16 * (1 - 256 * δ) + 9 * ((1 - 256 * δ) * (1 + 256 * δ)) + 53184 * (δ * δ)) := by
    have big : (0 : R) ≤ 256 := of_fractions (p := 0) (q := 256) (by decide +kernel)
    have k5 : (0 : R) ≤ 5 := of_fractions (p := 0) (q := 5) (by decide +kernel)
    have k16 : (0 : R) ≤ 16 := of_fractions (p := 0) (q := 16) (by decide +kernel)
    have k9 : (0 : R) ≤ 9 := of_fractions (p := 0) (q := 9) (by decide +kernel)
    have k : (0 : R) ≤ 53184 := of_fractions (p := 0) (q := 53184) (by decide +kernel)
    exact mul_nonneg h0 (add_nonneg (add_nonneg (add_nonneg k5 (mul_nonneg k16 t))
      (mul_nonneg k9 (mul_nonneg t (add_nonneg one0 (mul_nonneg big h0))))) (mul_nonneg k sq))
  refine ⟨⟨le_of_eq_add (c := (c + δ - C) + ((1 - S) * 0 + 65 * δ * (65 * δ) * (64 * δ) - (1 - S) * c)
      + (C * 1 + 65 * δ * (64 * δ * (64 * δ)) - C * a) + (S * b + 1 * (64 * δ * (64 * δ)) - S * c)
      + δ * (5 + 16 * (1 - 256 * δ) + 9 * ((1 - 256 * δ) * (1 + 256 * δ)) + 53184 * (δ * δ))) (by constructive_ring) ?_,
    le_of_eq_add (c := (C + δ - c) + ((1 - S) * c + 65 * δ * (65 * δ) * (64 * δ) - (1 - S) * 0)
      + (C * a + 65 * δ * (64 * δ * (64 * δ)) - C * 1) + (S * c + 1 * (64 * δ * (64 * δ)) - S * b)
      + δ * (5 + 16 * (1 - 256 * δ) + 9 * ((1 - 256 * δ) * (1 + 256 * δ)) + 53184 * (δ * δ))) (by constructive_ring) ?_⟩, ?_⟩
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg n2 p1) q1) r2) room
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg n1 p2) q2) r1) room
  · have s := le_iff_sub_nonneg.mp short
    have big : (0 : R) ≤ 256 := of_fractions (p := 0) (q := 256) (by decide +kernel)
    have k1 : (0 : R) ≤ 38494 := of_fractions (p := 0) (q := 38494) (by decide +kernel)
    have k2 : (0 : R) ≤ 2080 := of_fractions (p := 0) (q := 2080) (by decide +kernel)
    refine le_of_eq_add (c := 2 * (S * a + 1 * (64 * δ * (64 * δ)) - S * 1)
      + 2 * (C * b + 65 * δ * (64 * δ * (64 * δ) + 64 * δ) - C * 0) + 2 * (65 * δ * (65 * δ) - (1 - S))
      + ((1 - 256 * δ) * (1 + 256 * δ) + δ * δ * (38494 + 2080 * (1 - 256 * δ)))) (by constructive_ring) ?_
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg two u1) (mul_nonneg two v2)) (mul_nonneg two s))
      (add_nonneg (mul_nonneg t (add_nonneg one0 (mul_nonneg big h0))) (mul_nonneg sq (add_nonneg k1 (mul_nonneg k2 t))))

end Step

/-! ## The walk, on fractions -/

/-- Where the walk stands after n steps: start at 3/2, and go on by the first n + 10 terms of cosine. -/
def aim : Nat → Fraction
  | 0 => 3 / 2
  | n + 1 => aim n + weighted cosWeight (aim n) (n + 10)

/-- The n-th step. -/
def stepAt (n : Nat) : Fraction := weighted cosWeight (aim n) (n + 10)

/-- What the n-th step is kept below: a quarter, halved n times. -/
def share : Nat → Fraction
  | 0 => 1 / 4
  | n + 1 => share n * (1 / 2)

theorem share_pos : ∀ n, 0 < share n
  | 0 => by decide +kernel
  | n + 1 => half_pos (share_pos n)

theorem share_le : ∀ n, share n ≤ 1 / 4
  | 0 => by decide +kernel
  | n + 1 => by
    have a := share_le n; have b := half_add (share n); have c := half_pos (share_pos n)
    show share n * (1 / 2) ≤ 1 / 4
    generalize share n * (1 / 2) = h at *; constructive_linarith

/-- The terms cosine is cut off at are far below the step. -/
theorem cut_small : ∀ n, 2 * term 2 (n + 10) ≤ share n * (1 / 64)
  | 0 => by decide +kernel
  | n + 1 => by
    have a := cut_small n
    have h : 2 * (2 : Fraction) ≤ ((n + 10 + 1 : Nat) : Fraction) :=
      OrderedFieldFacts.le_trans (show 2 * (2 : Fraction) ≤ ((11 : Nat) : Fraction) by decide +kernel)
        (OrderedFieldFacts.natCast_le_natCast_of_le (Nat.le_add_left 11 n))
    have b := term_halves (B := 2) (by decide +kernel) h
    show 2 * term 2 (n + 1 + 10) ≤ share n * (1 / 2) * (1 / 64)
    rw [show n + 1 + 10 = n + 10 + 1 from Nat.add_right_comm n 1 10,
      show share n * (1 / 2) * (1 / 64) = share n * (1 / 64) * (1 / 2) by constructive_ring]
    have e := half_add (share n * (1 / 64))
    generalize share n * (1 / 64) * (1 / 2) = h at *; generalize share n * (1 / 64) = s at *
    constructive_linarith

theorem share_times : ∀ n : Nat, share n * ((n + 1 : Nat) : Fraction) ≤ 1 / 4
  | 0 => by decide +kernel
  | n + 1 => by
    refine OrderedFieldFacts.le_trans ?_ (share_times n)
    have p := OrderedFieldFacts.le_of_lt (half_pos (share_pos n))
    have m : (0 : Fraction) ≤ (n : Nat) := OrderedFieldFacts.natCast_nonneg
    show share n * (1 / 2) * ((n + 1 + 1 : Nat) : Fraction) ≤ _
    rw [WholeRoot.cast_succ (n + 1), WholeRoot.cast_succ n]
    have k := mul_nonneg p m
    have e := half_add (share n)
    calc share n * (1 / 2) * ((n : Fraction) + 1 + 1)
        ≤ share n * (1 / 2) * ((n : Fraction) + 1 + 1) + share n * (1 / 2) * (n : Fraction) := by
          generalize share n * (1 / 2) * (n : Fraction) = u at *
          generalize share n * (1 / 2) * ((n : Fraction) + 1 + 1) = v at *; constructive_linarith
      _ = (share n * (1 / 2) + share n * (1 / 2)) * ((n : Fraction) + 1) := by constructive_ring
      _ = share n * ((n : Fraction) + 1) := by rw [e]

theorem share_small {ε : Fraction} (hε : 0 < ε) : ∃ N, 4 * share N ≤ ε := by
  obtain ⟨N, hN⟩ := WholeRoot.step_small hε
  refine ⟨N, OrderedFieldFacts.le_trans ?_ (hN N (Nat.le_refl N))⟩
  have i := WholeRoot.part_inv N
  have p := OrderedFieldFacts.le_of_lt (WholeRoot.part_pos N)
  have h := OrderedFieldFacts.mul_le_mul_of_nonneg_right (share_times N) p
  rw [show share N * ((N + 1 : Nat) : Fraction) * ((N + 1 : Nat) : Fraction)⁻¹
    = share N * (((N + 1 : Nat) : Fraction) * ((N + 1 : Nat) : Fraction)⁻¹) by constructive_ring, i] at h
  have q : (4 : Fraction) * (1 / 4) = 1 := by decide +kernel
  calc 4 * share N = 4 * (share N * 1) := by constructive_ring
    _ ≤ 4 * (1 / 4 * ((N + 1 : Nat) : Fraction)⁻¹) := OrderedFieldFacts.mul_le_mul_of_nonneg_left h (by decide +kernel)
    _ = 4 * (1 / 4) * ((N + 1 : Nat) : Fraction)⁻¹ := by constructive_ring
    _ = ((N + 1 : Nat) : Fraction)⁻¹ := by rw [q]; constructive_ring

/-! ## Each step's bound is half the one before -/

/-- A series' first M terms are within e of the whole, for inputs up to 2, once twice the next term of 2's own is below e. -/
theorem series_near {σ : Nat → Fraction} (hσ : WithinOne σ) {q e : Fraction} (near : q ≤ 2 ∧ -2 ≤ q) {M : Nat}
    (hM : 2 * (2 : Fraction) ≤ ((M + 1 : Nat) : Fraction)) (small : 2 * term 2 M ≤ e) :
    Within (ofFraction (weighted σ q M)) (ofSeries hσ (ofFraction q)) (ofFraction e) := by
  have run : ∀ m, M ≤ m → weighted σ q M ≤ weighted σ q m + e ∧ weighted σ q m ≤ weighted σ q M + e := fun m hm => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨a, b⟩ := weighted_tail hσ (q := q) (B := 2) (by decide +kernel) near hM j
    generalize weighted σ q (M + j) = u at *; generalize weighted σ q M = v at *
    generalize 2 * term 2 M = w at *
    constructor <;> constructive_linarith
  exact ⟨mk_le_mk (x := const (weighted σ q M)) (y := SettlingRun.add (runOf _ (evenly_weighted hσ) (const q)) (const e))
      ⟨M, fun m hm => (run m hm).1⟩,
    mk_le_mk (x := runOf _ (evenly_weighted hσ) (const q)) (y := SettlingRun.add (const (weighted σ q M)) (const e))
      ⟨M, fun m hm => (run m hm).2⟩⟩

theorem fractions_of {p q : Fraction} (h : ofFraction p ≤ ofFraction q) : p ≤ q :=
  if k : p ≤ q then k else absurd (lt_of_fractions (OrderedFieldFacts.lt_of_not_le k)) h

theorem within_zero {p e : Fraction} : Within (ofFraction p) 0 (ofFraction e) ↔ p ≤ e ∧ -e ≤ p := by
  constructor
  · rintro ⟨a, b⟩
    have a : ofFraction p ≤ ofFraction (0 + e) := a
    have b : ofFraction 0 ≤ ofFraction (p + e) := b
    have a := fractions_of a; have b := fractions_of b
    constructor <;> constructive_linarith
  · rintro ⟨a, b⟩
    exact ⟨show ofFraction p ≤ ofFraction (0 + e) from of_fractions (by constructive_linarith),
      show ofFraction 0 ≤ ofFraction (p + e) from of_fractions (by constructive_linarith)⟩

/-- What is not below −x is not below −y for a wider y. -/
theorem below_wider {x y z : Fraction} (h : x ≤ y) (k : -x ≤ z) : -y ≤ z := by constructive_linarith

/-- **The walk closes in.** After n steps it stands between 1 and 2, with room for all the steps still to come; the next step is at most
its share; and the hand is above half its height. -/
theorem closing : ∀ n, (aim n ≤ 2 - 2 * share n ∧ 1 + 2 * share n ≤ aim n) ∧
    (stepAt n ≤ share n ∧ -share n ≤ stepAt n) ∧ 1 ≤ 2 * sin (ofFraction (aim n))
  | 0 => by
    refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    refine mk_le_mk (x := const 1) (y := SettlingRun.mul (const 2) (runOf _ (evenly_weighted sinWeight_within) (const (3 / 2))))
      ⟨10, fun m hm => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have a := (weighted_tail sinWeight_within (q := 3 / 2) (B := 2) (by decide +kernel) (by decide +kernel) (M := 10)
      (by decide +kernel) j).2
    have b : 1 + 2 * (2 * term 2 10) ≤ 2 * weighted sinWeight (3 / 2) 10 := by decide +kernel
    show (1 : Fraction) ≤ 2 * weighted sinWeight (3 / 2) (10 + j)
    generalize weighted sinWeight (3 / 2) (10 + j) = u at *; generalize weighted sinWeight (3 / 2) 10 = v at *
    generalize 2 * term 2 10 = w at *
    constructive_linarith
  | n + 1 => by
    obtain ⟨⟨r1, r2⟩, ⟨s1, s2⟩, high⟩ := closing n
    have pos := share_pos n
    have hs := share_le n
    have half := half_add (share n)
    -- the step taken, seen among constructive reals, with δ a sixty-fourth of its share
    have wide : ofFraction (share n) = 64 * ofFraction (share n * (1 / 64)) :=
      eq_of (x := const _) (y := SettlingRun.mul (const 64) (const _)) fun _ => show share n = 64 * (share n * (1 / 64)) by
        have q : (64 : Fraction) * (1 / 64) = 1 := by decide +kernel
        calc share n = share n * (64 * (1 / 64)) := by rw [q]; constructive_ring
          _ = 64 * (share n * (1 / 64)) := by constructive_ring
    have δ0 : 0 ≤ ofFraction (share n * (1 / 64)) :=
      of_fractions (p := 0) (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos pos (by decide +kernel)))
    have δ1 : 256 * ofFraction (share n * (1 / 64)) ≤ 1 :=
      show ofFraction (256 * (share n * (1 / 64))) ≤ ofFraction 1 from of_fractions (by
        have q : (256 : Fraction) * (1 / 64) = 4 := by decide +kernel
        have q' : (4 : Fraction) * (1 / 4) = 1 := by decide +kernel
        calc 256 * (share n * (1 / 64)) = 256 * (1 / 64) * share n := by constructive_ring
          _ = 4 * share n := by rw [q]
          _ ≤ 4 * (1 / 4) := OrderedFieldFacts.mul_le_mul_of_nonneg_left hs (by decide +kernel)
          _ = 1 := q')
    have cutoff : ∀ k : Nat, 2 * (2 : Fraction) ≤ ((k + 10 + 1 : Nat) : Fraction) := fun k =>
      OrderedFieldFacts.le_trans (show 2 * (2 : Fraction) ≤ ((11 : Nat) : Fraction) by decide +kernel)
        (OrderedFieldFacts.natCast_le_natCast_of_le (Nat.le_add_left 11 k))
    have near : Within (ofFraction (stepAt n)) (cos (ofFraction (aim n))) (ofFraction (share n * (1 / 64))) :=
      series_near cosWeight_within ⟨by constructive_linarith, by constructive_linarith⟩ (cutoff n) (cut_small n)
    have size : Within (ofFraction (stepAt n)) 0 (64 * ofFraction (share n * (1 / 64))) := by
      rw [← wide]; exact within_zero.mpr ⟨s1, s2⟩
    have δ64 : 64 * ofFraction (share n * (1 / 64)) ≤ 1 := by
      rw [← wide]; exact of_fractions (q := 1) (by constructive_linarith)
    have up : ofFraction (stepAt n) ≤ 64 * ofFraction (share n * (1 / 64)) := by rw [← wide]; exact of_fractions s1
    have down : -(64 * ofFraction (share n * (1 / 64))) ≤ ofFraction (stepAt n) := by
      rw [← wide]; exact (show ofFraction (-share n) ≤ ofFraction (stepAt n) from of_fractions s2)
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := turn_tick (by rw [← wide]; exact of_fractions (p := 0) (OrderedFieldFacts.le_of_lt pos)) δ64 up down
    have next := next_lean δ0 δ1 (normSq_turn (ofFraction (aim n))) high near size
      ⟨a1, le_of_eq_add (c := cos (ofFraction (stepAt n)) - (1 + -(64 * ofFraction (share n * (1 / 64)) * (64 * ofFraction (share n * (1 / 64))))))
        (by constructive_ring) (le_iff_sub_nonneg.mp a2)⟩
      ⟨b1, le_of_eq_add (c := sin (ofFraction (stepAt n))
        - (ofFraction (stepAt n) + -(64 * ofFraction (share n * (1 / 64)) * (64 * ofFraction (share n * (1 / 64))))))
        (by constructive_ring) (le_iff_sub_nonneg.mp b2)⟩
    have there : ofFraction (aim (n + 1)) = ofFraction (aim n) + ofFraction (stepAt n) := rfl
    have lean : Within (cos (ofFraction (aim (n + 1)))) 0 (31 * ofFraction (share n * (1 / 64))) := by
      rw [there, cos_add]; exact next.1
    have top : 1 ≤ 2 * (sin (ofFraction (aim n)) * cos (ofFraction (stepAt n))
      + cos (ofFraction (aim n)) * sin (ofFraction (stepAt n))) := next.2
    have high' : 1 ≤ 2 * sin (ofFraction (aim (n + 1))) := by
      rw [there, sin_add]; exact le_trans top (le_of_eq (by constructive_ring))
    have here : aim (n + 1) = aim n + stepAt n := rfl
    have half' : share (n + 1) = share n * (1 / 2) := rfl
    have r1' : aim (n + 1) ≤ 2 - 2 * share (n + 1) := by
      rw [here, half']; generalize share n * (1 / 2) = h at *; constructive_linarith
    have r2' : 1 + 2 * share (n + 1) ≤ aim (n + 1) := by
      rw [here, half']; generalize share n * (1 / 2) = h at *; constructive_linarith
    have pos' := share_pos (n + 1)
    refine ⟨⟨r1', r2'⟩, ?_, high'⟩
    have near' : Within (ofFraction (stepAt (n + 1))) (cos (ofFraction (aim (n + 1)))) (ofFraction (share (n + 1) * (1 / 64))) :=
      series_near cosWeight_within ⟨by constructive_linarith, by constructive_linarith⟩ (cutoff (n + 1)) (cut_small (n + 1))
    have all := near'.trans lean
    have all : Within (ofFraction (stepAt (n + 1))) 0 (ofFraction (share (n + 1) * (1 / 64) + 31 * (share n * (1 / 64)))) := all
    obtain ⟨t1, t2⟩ := within_zero.mp all
    have fits : share (n + 1) * (1 / 64) + 31 * (share n * (1 / 64)) ≤ share (n + 1) := by
      rw [half']
      have q : (1 : Fraction) / 64 = 1 / 2 * (1 / 32) := by decide +kernel
      have q' : (32 : Fraction) * (1 / 32) = 1 := by decide +kernel
      have k := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos (half_pos pos) (show (0 : Fraction) < 1 / 64 by decide +kernel))
      have e : share n * (1 / 2) = 32 * (share n * (1 / 64)) := by
        calc share n * (1 / 2) = share n * (1 / 2) * (32 * (1 / 32)) := by rw [q']; constructive_ring
          _ = 32 * (share n * (1 / 2 * (1 / 32))) := by constructive_ring
          _ = 32 * (share n * (1 / 64)) := by rw [← q]
      have e' : share n * (1 / 2) * (1 / 64) + share n * (1 / 2) * (1 / 64) = share n * (1 / 64) := by
        rw [← OrderedFieldFacts.add_mul, half_add]
      generalize share n * (1 / 2) * (1 / 64) = x at *; generalize share n * (1 / 64) = y at *
      generalize share n * (1 / 2) = z at *
      constructive_linarith
    constructor
    · exact OrderedFieldFacts.le_trans t1 fits
    · exact below_wider fits t2

/-- All the steps from the n-th on together stay below twice its share. -/
theorem aim_near (n : Nat) : ∀ j, aim (n + j) - aim n ≤ 2 * share n - 2 * share (n + j) ∧
    -(2 * share n - 2 * share (n + j)) ≤ aim (n + j) - aim n
  | 0 => by show aim n - aim n ≤ 2 * share n - 2 * share n ∧ -(2 * share n - 2 * share n) ≤ aim n - aim n
            constructor <;> constructive_linarith
  | j + 1 => by
    obtain ⟨a, b⟩ := aim_near n j
    obtain ⟨c, d⟩ := (closing (n + j)).2.1
    have e := half_add (share (n + j))
    show aim (n + j) + stepAt (n + j) - aim n ≤ 2 * share n - 2 * (share (n + j) * (1 / 2)) ∧
      -(2 * share n - 2 * (share (n + j) * (1 / 2))) ≤ aim (n + j) + stepAt (n + j) - aim n
    generalize share (n + j) * (1 / 2) = h at *
    constructor <;> constructive_linarith

/-- The walk as a run of fractions that settles. -/
def walkRun : SettlingRun where
  at_ := aim
  settles ε hε := by
    obtain ⟨N, small⟩ := share_small hε
    refine ⟨N, fun m n hm hn => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have a := (aim_near N i).1; have b := (aim_near N j).2
    have p := share_pos (N + i); have q := share_pos (N + j)
    constructive_linarith

/-- **The quarter turn**, where the walk settles. Familiar name: π/2. -/
def quarterTurn : R := mk walkRun

/-! ## Where the hand stands there -/

theorem aim_inside (n : Nat) : aim n ≤ 2 ∧ -2 ≤ aim n := by
  obtain ⟨⟨a, b⟩, _⟩ := closing n
  have p := share_pos n
  constructor <;> constructive_linarith

/-- The quarter turn is not below 1. -/
theorem one_le_quarter : 1 ≤ quarterTurn := by
  refine mk_le_mk (x := const 1) (y := walkRun) ⟨0, fun n _ => ?_⟩
  have a := (closing n).1.2; have p := share_pos n
  show 1 ≤ aim n
  constructive_linarith

/-- The quarter turn is not above 2. -/
theorem quarter_le_two : quarterTurn ≤ 2 := by
  refine mk_le_mk (x := walkRun) (y := const 2) ⟨0, fun n _ => ?_⟩
  exact (aim_inside n).1

/-- **At the quarter turn nothing is left to lean**: cosine is 0. -/
theorem cos_quarter : cos quarterTurn = 0 := by
  refine sound (x := runOf _ (evenly_weighted cosWeight_within) walkRun) (y := const 0) fun ε hε => ?_
  obtain ⟨δ, hδ, N, even⟩ := evenly_weighted cosWeight_within 2 _ (by decide +kernel) (half_pos hε)
  obtain ⟨M, small⟩ := share_small hε
  refine ⟨max N M, fun n hn => ?_⟩
  have n1 := Nat.le_trans (Nat.le_max_left N M) hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_max_right N M) hn)
  have n2 := Nat.le_trans n1 (Nat.le_add_right (M + j) 10)
  obtain ⟨p1, p2⟩ := aim_inside (M + j)
  have δ0 : aim (M + j) - aim (M + j) ≤ δ := by constructive_linarith
  have a : weighted cosWeight (aim (M + j)) (M + j) - weighted cosWeight (aim (M + j)) (M + j + 10) ≤ ε * (1 / 2) :=
    even _ _ n1 n2 _ _ p1 p2 p1 p2 δ0 δ0
  have b : weighted cosWeight (aim (M + j)) (M + j + 10) - weighted cosWeight (aim (M + j)) (M + j) ≤ ε * (1 / 2) :=
    even _ _ n2 n1 _ _ p1 p2 p1 p2 δ0 δ0
  obtain ⟨c, d⟩ := (closing (M + j)).2.1
  have k := (aim_near M j).1; have k' := (aim_near M j).2
  have e := half_add ε; have q := share_pos (M + j); have q' := share_pos M
  have c : weighted cosWeight (aim (M + j)) (M + j + 10) ≤ share (M + j) := c
  have d : -share (M + j) ≤ weighted cosWeight (aim (M + j)) (M + j + 10) := d
  show weighted cosWeight (aim (M + j)) (M + j) - 0 ≤ ε ∧ 0 - weighted cosWeight (aim (M + j)) (M + j) ≤ ε
  generalize weighted cosWeight (aim (M + j)) (M + j + 10) = u at *
  generalize weighted cosWeight (aim (M + j)) (M + j) = v at *
  generalize ε * (1 / 2) = h at *
  constructor <;> constructive_linarith

/-- The hand is not below the middle there. -/
theorem sin_quarter_nonneg : 0 ≤ sin quarterTurn := by
  refine mk_le_mk (x := const 0) (y := runOf _ (evenly_weighted sinWeight_within) walkRun) ?_
  obtain ⟨δ, hδ, N, even⟩ := evenly_weighted sinWeight_within 2 (1 / 4) (by decide +kernel) (by decide +kernel)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨p1, p2⟩ := aim_inside n
  have high : mk (const 1) ≤ mk (SettlingRun.mul (const 2) (runOf _ (evenly_weighted sinWeight_within) (const (aim n)))) :=
    (closing n).2.2
  obtain ⟨M, far⟩ := mk_le_mk_iff.mp high (1 / 4) (by decide +kernel)
  have f := far (max N M) (Nat.le_max_right N M)
  have f : 1 ≤ 2 * weighted sinWeight (aim n) (max N M) + 1 / 4 := f
  have δ0 : aim n - aim n ≤ δ := by constructive_linarith
  have b := even _ _ (Nat.le_max_left N M) hn _ _ p1 p2 p1 p2 δ0 δ0
  have b : weighted sinWeight (aim n) (max N M) - weighted sinWeight (aim n) n ≤ 1 / 4 := b
  have q : (4 : Fraction) * (1 / 4) = 1 := by decide +kernel
  show (0 : Fraction) ≤ weighted sinWeight (aim n) n
  generalize weighted sinWeight (aim n) (max N M) = u at *; generalize weighted sinWeight (aim n) n = v at *
  generalize (1 : Fraction) / 4 = h at *
  constructive_linarith

/-- **And the hand is at the top**: sine is 1. -/
theorem sin_quarter : sin quarterTurn = 1 := by
  refine eq_of_mul_self_eq sin_quarter_nonneg (le_of_lt zero_lt_one) ?_
  have one : cos quarterTurn * cos quarterTurn + sin quarterTurn * sin quarterTurn = 1 := normSq_turn quarterTurn
  rw [cos_quarter] at one
  calc sin quarterTurn * sin quarterTurn = 0 * 0 + sin quarterTurn * sin quarterTurn := by constructive_ring
    _ = 1 := one
    _ = 1 * 1 := by constructive_ring

/-- A quarter turn takes 1 to i. -/
theorem turn_quarter : turn quarterTurn = Cx.I := Cx.ext' cos_quarter sin_quarter

/-- **Half a turn**, familiar name π, takes 1 to −1. -/
theorem turn_half : turn (quarterTurn + quarterTurn) = -1 := by rw [turn_add, turn_quarter, Cx.I_mul_I]

/-- **A full turn**, familiar name 2π, brings the hand back: e^(2πi) = 1. -/
theorem turn_full : turn (4 * quarterTurn) = 1 := by
  rw [show 4 * quarterTurn = quarterTurn + quarterTurn + (quarterTurn + quarterTurn) by constructive_ring, turn_add, turn_half]
  constructive_ring

end RealityCheck.QuarterTurn
