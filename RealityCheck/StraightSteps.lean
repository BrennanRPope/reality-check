import RealityCheck.RingPhase
import RealityCheck.SmoothCurves

/-!
# A turn as the limit of small straight steps, without choice

Schrödinger's equation says how a phase starts out: over a short time it goes from 1 to 1 + iu, straight along the tangent. Take the
same short straight step n times and the places multiply, (1 + iu)ⁿ. The picture: a hand that steps along the tangent ends a little
outside the circle each time; the miss is of the size of u², and n of them together are n·u², which shrinks as the steps do. So the
steps close in on the turn itself, e^(iT) with T = n·u (`turn_limit`).

One argument for every T and either direction: undo the turn from each straight step, and what is left is a number within 3u² of 1,
whose n-th power is within 12·n·u² of 1 (`power_near_one`).

Known mathematics (Euler's limit). On the constructive reals; core Lean only, no choice.
-/

namespace RealityCheck.StraightSteps

open Lean.Grind Constructive ConstructiveOrderedField ConstructiveReal RingPhase Slope Area
local notation "R" => ConstructiveReal

/-- Two amplitudes with both parts within d of each other. -/
def Close (z w : Cx R) (d : R) : Prop := Within z.re w.re d ∧ Within z.im w.im d

/-- A number of size at most 1 times one near 0 is as near 0. -/
theorem times_small {a x d : R} (up : a ≤ 1) (down : -1 ≤ a) (h : Within x 0 d) : Within (a * x) 0 d := by
  have k := h.times up down
  rw [show a * 0 = 0 by constructive_ring, show 1 * d = d by constructive_ring] at k
  exact k

/-- **A number near 1 has powers near 1**: with both parts of its miss at most d, the n-th power misses by at most 4nd, as long as that
is no more than 1. -/
theorem power_near_one {x y d : R} (d0 : 0 ≤ d) (hx : Within x 0 d) (hy : Within y 0 d) (n : Nat) :
    ofFraction (n : Fraction) * (4 * d) ≤ 1 → Close ((⟨1 + x, y⟩ : Cx R) ^ n) 1 (ofFraction (n : Fraction) * (4 * d)) := by
  have four0 : 0 ≤ 4 * d := mul_nonneg (le_of_lt four_pos) d0
  induction n with
  | zero =>
    intro _
    rw [Semiring.pow_zero, times_zero]
    exact ⟨Within.of_eq rfl (le_refl 0), Within.of_eq rfl (le_refl 0)⟩
  | succ n ih =>
    intro fit
    rw [times_succ] at fit ⊢
    have before := le_trans (le_of_eq_add rfl four0) fit
    obtain ⟨a, b⟩ := ih before
    rw [Semiring.pow_succ]
    generalize (⟨1 + x, y⟩ : Cx R) ^ n = p at *
    generalize ofFraction (n : Fraction) * (4 * d) = V at *
    have a : Within p.re 1 V := a
    have b : Within p.im 0 V := b
    obtain ⟨a1, a2⟩ := (a.wider before).gaps
    obtain ⟨b1, b2⟩ := (b.wider before).gaps
    -- the power so far misses by at most 1 each way
    have r1 : p.re - 1 ≤ 1 := le_of_eq_add (c := 1 + 1 - p.re) (by constructive_ring) a1
    have r2 : -1 ≤ p.re - 1 := le_of_eq_add (c := p.re + 1 - 1) (by constructive_ring) a2
    have i1 : p.im ≤ 1 := le_of_eq_add (c := 0 + 1 - p.im) (by constructive_ring) b1
    have i2 : -1 ≤ p.im := le_of_eq_add (c := p.im + 1 - 0) (by constructive_ring) b2
    have j1 : -p.im ≤ 1 := le_of_eq_add (c := p.im + 1 - 0) (by constructive_ring) b2
    have j2 : -1 ≤ -p.im := le_of_eq_add (c := 0 + 1 - p.im) (by constructive_ring) b1
    have room : V + d + d + d ≤ V + 4 * d := le_of_eq_add (c := d) (by constructive_ring) d0
    have re := ((a.add hx).add (times_small r1 r2 hx)).add (times_small j1 j2 hy)
    have im := ((b.add hy).add (times_small r1 r2 hy)).add (times_small i1 i2 hx)
    rw [show p.re + x + (p.re - 1) * x + -p.im * y = p.re * (1 + x) - p.im * y by constructive_ring,
      show (1 : R) + 0 + 0 + 0 = 1 by constructive_ring] at re
    rw [show p.im + y + (p.re - 1) * y + p.im * x = p.re * y + p.im * (1 + x) by constructive_ring,
      show (0 : R) + 0 + 0 + 0 = 0 by constructive_ring] at im
    exact ⟨re.wider room, im.wider room⟩

/-- **One straight step against one turn**: undo the turn by u from the step 1 + iu, and what is left is within 3u² of 1. -/
theorem step_against_turn {u : R} (short : u * u ≤ 1) :
    ∃ x y, Within x 0 (3 * (u * u)) ∧ Within y 0 (3 * (u * u)) ∧ (⟨1, u⟩ : Cx R) = turn u * ⟨1 + x, y⟩ := by
  obtain ⟨e, e0, e1, ee, up, down⟩ := SmoothCurves.exists_short_size short
  obtain ⟨⟨c1, c2⟩, ⟨s1, s2⟩⟩ := turn_tick e0 e1 up down
  have one : cos u * cos u + sin u * sin u = 1 := normSq_turn u
  have u1 := le_trans up e1
  have u2 : -1 ≤ u := le_of_eq_add (c := (1 - e) + (u - -e)) (by constructive_ring)
    (add_nonneg (le_iff_sub_nonneg.mp e1) (le_iff_sub_nonneg.mp down))
  have sq := mul_self_nonneg u
  rw [ee] at c1 c2 s1 s2
  have c : Within (cos u - 1) 0 (u * u) :=
    ⟨le_of_eq_add (c := 1 + u * u - cos u) (by constructive_ring) (le_iff_sub_nonneg.mp c1),
      le_of_eq_add (c := cos u - (1 + -(u * u))) (by constructive_ring) (le_iff_sub_nonneg.mp c2)⟩
  have s : Within (u - sin u) 0 (u * u) :=
    ⟨le_of_eq_add (c := sin u - (u + -(u * u))) (by constructive_ring) (le_iff_sub_nonneg.mp s2),
      le_of_eq_add (c := u + u * u - sin u) (by constructive_ring) (le_iff_sub_nonneg.mp s1)⟩
  have flat : Within (u * u) 0 (u * u) :=
    ⟨le_of_eq (by constructive_ring), le_of_eq_add (c := u * u + u * u) (by constructive_ring) (add_nonneg sq sq)⟩
  have nu1 : -u ≤ 1 := le_of_eq_add (c := u - -1) (by constructive_ring) (le_iff_sub_nonneg.mp u2)
  have nu2 : -1 ≤ -u := le_of_eq_add (c := 1 - u) (by constructive_ring) (le_iff_sub_nonneg.mp u1)
  have x := (c.add flat).add (times_small nu1 nu2 s)
  have y := (times_small u1 u2 c).add s
  rw [show (0 : R) + 0 + 0 = 0 by constructive_ring] at x
  rw [show (0 : R) + 0 = 0 by constructive_ring] at y
  refine ⟨_, _, x.wider (le_of_eq (by constructive_ring)), y.wider (le_of_eq_add (c := u * u) (by constructive_ring) sq), ?_⟩
  refine Cx.ext' ?_ ?_
  · show 1 = cos u * (1 + (cos u - 1 + u * u + -u * (u - sin u))) - sin u * (u * (cos u - 1) + (u - sin u))
    calc (1 : R) = cos u * cos u + sin u * sin u := one.symm
      _ = _ := by constructive_ring
  · show u = cos u * (u * (cos u - 1) + (u - sin u)) + sin u * (1 + (cos u - 1 + u * u + -u * (u - sin u)))
    calc u = u * (cos u * cos u + sin u * sin u) := by rw [one]; constructive_ring
      _ = _ := by constructive_ring

/-- **A turn is the limit of small straight steps**: for any T and any margin ε, from some number of steps on, n equal steps u with
n·u = T give (1 + iu)ⁿ within ε of e^(iT), each part. With T = −E·t this is how an energy state's phase builds up from its first-order
steps. -/
theorem turn_limit (T : R) {ε : R} (hε : 0 < ε) : ∃ M : Nat, ∀ n, M ≤ n → ∀ u, ofFraction (n : Fraction) * u = T →
    Close ((⟨1, u⟩ : Cx R) ^ n) (turn T) ε := by
  obtain ⟨g, g0, g1, gε⟩ := exists_below_both zero_lt_one hε
  have k0 : (0 : R) ≤ 24 := of_fractions (p := 0) (q := 24) (by decide +kernel)
  obtain ⟨η, η0, hη⟩ := exists_share g0 k0
  obtain ⟨r, e⟩ : ∃ r, η * r = 1 := ⟨ConstructiveOrderedField.recip η η0, ConstructiveOrderedField.mul_recip η η0⟩
  obtain ⟨M, hM⟩ := exists_whole_above (T * T * r)
  have hM : T * T * r ≤ ofFraction (M : Fraction) := hM
  refine ⟨M + 1, fun n hn u hu => ?_⟩
  have n1 : (1 : R) ≤ ofFraction (n : Fraction) :=
    of_fractions (p := ((1 : Nat) : Fraction)) (OrderedFieldFacts.natCast_le_natCast_of_le (Nat.le_trans (Nat.le_add_left 1 M) hn))
  have nM : ofFraction (M : Fraction) ≤ ofFraction (n : Fraction) :=
    of_fractions (OrderedFieldFacts.natCast_le_natCast_of_le (Nat.le_trans (Nat.le_succ M) hn))
  have n0 : 0 < ofFraction (n : Fraction) := lt_of_lt_of_le zero_lt_one n1
  have sq := mul_self_nonneg u
  -- all the squared steps together are at most η
  have total : ofFraction (n : Fraction) * (u * u) ≤ η := by
    refine (mul_le_mul_left n0).mp ?_
    have a := mul_nonneg (le_iff_sub_nonneg.mp (le_trans hM nM)) (le_of_lt η0)
    rw [← hu] at a
    generalize ofFraction (n : Fraction) = m at *
    refine le_of_eq_add (c := (m - m * u * (m * u) * r) * η) ?_ a
    calc m * η = m * (m * (u * u)) + (m * η - m * (m * (u * u)) * 1) := by constructive_ring
      _ = m * (m * (u * u)) + (m * η - m * (m * (u * u)) * (η * r)) := by rw [e]
      _ = m * (m * (u * u)) + (m - m * u * (m * u) * r) * η := by constructive_ring
  have short : u * u ≤ 1 := by
    have one_n : u * u ≤ ofFraction (n : Fraction) * (u * u) :=
      le_of_eq_add (c := (ofFraction (n : Fraction) - 1) * (u * u)) (by constructive_ring) (mul_nonneg (le_iff_sub_nonneg.mp n1) sq)
    have η1 : η ≤ 24 * η := le_of_eq_add (c := 23 * η) (by constructive_ring)
      (mul_nonneg (of_fractions (p := 0) (q := 23) (by decide +kernel)) (le_of_lt η0))
    exact le_trans one_n (le_trans total (le_trans η1 (le_trans hη (le_of_lt g1))))
  obtain ⟨x, y, hx, hy, split⟩ := step_against_turn short
  have three0 : (0 : R) ≤ 3 := of_fractions (p := 0) (q := 3) (by decide +kernel)
  have half : 2 * (ofFraction (n : Fraction) * (4 * (3 * (u * u)))) ≤ g :=
    le_trans (le_of_eq_add (c := 24 * (η - ofFraction (n : Fraction) * (u * u))) (by constructive_ring)
      (mul_nonneg k0 (le_iff_sub_nonneg.mp total))) hη
  have V0 : 0 ≤ ofFraction (n : Fraction) * (4 * (3 * (u * u))) :=
    mul_nonneg (le_of_lt n0) (mul_nonneg (le_of_lt four_pos) (mul_nonneg three0 sq))
  have fit : ofFraction (n : Fraction) * (4 * (3 * (u * u))) ≤ 1 :=
    le_trans (le_of_eq_add (c := ofFraction (n : Fraction) * (4 * (3 * (u * u)))) (by constructive_ring) V0) (le_trans half (le_of_lt g1))
  obtain ⟨re, im⟩ := power_near_one (mul_nonneg three0 sq) hx hy n fit
  rw [split, OrderedFieldFacts.mul_pow, ← turn_times, hu]
  generalize (⟨1 + x, y⟩ : Cx R) ^ n = q at *
  generalize ofFraction (n : Fraction) * (4 * (3 * (u * u))) = V at *
  have re : Within q.re 1 V := re
  have im : Within q.im 0 V := im
  -- a turn keeps lengths, so the miss stays small
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hand_within T
  have nb1 : -sin T ≤ 1 := le_of_eq_add (c := sin T - -1) (by constructive_ring) (le_iff_sub_nonneg.mp b2)
  have nb2 : -1 ≤ -sin T := le_of_eq_add (c := 1 - sin T) (by constructive_ring) (le_iff_sub_nonneg.mp b1)
  have wide : 1 * V + 1 * V ≤ ε := le_trans (le_of_eq (by constructive_ring)) (le_trans half (le_of_lt gε))
  have X := (re.times a1 a2).add (im.times nb1 nb2)
  have Y := (im.times a1 a2).add (re.times b1 b2)
  rw [show cos T * q.re + -sin T * q.im = cos T * q.re - sin T * q.im by constructive_ring,
    show cos T * 1 + -sin T * 0 = cos T by constructive_ring] at X
  rw [show cos T * 0 + sin T * 1 = sin T by constructive_ring] at Y
  exact ⟨X.wider wide, Y.wider wide⟩

end RealityCheck.StraightSteps
