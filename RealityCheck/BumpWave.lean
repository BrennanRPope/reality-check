import RealityCheck.TameCurve
import RealityCheck.WaveUncertainty
import RealityCheck.ConstructiveFunctions

/-!
# A wave with its areas worked out, without choice

`WaveUncertainty.wave_uncertainty` holds for every smooth wave that dies away, with the wave's three areas handed over. Here is a wave
with all three: the square of the bump 1 − x², which is nought outside −1 to 1.

The bump is what is left of 1 − x² above 0. The picture: let s(x) be the larger of 1 and |x|; then the bump is s² − x² (`bump_part`).
What is left of a number above 0 has a corner at 0, but its square has none: it goes along its slope with a miss of at most the step's
square, by one inequality for both sides of the corner (`IsPart.square_even`). So every power of the bump from the second on is smooth
(`tame_power`).

Its areas come one from another. The curve x·Bⁿ starts and ends at 0, so there is no area under its slope, which is
(2n + 1)·Bⁿ − 2n·Bⁿ⁻¹. So each power's area is 2n/(2n + 1) of the one before (`area_power`), starting from 4/3 (`area_bump`).

For the wave B² that gives size N = 256/315, spread in place U = 256/3465 and spread in momentum W = 256/105 (`wave_areas`), and 4UW is
twelve elevenths of N² (`wave_bound`, `near_bound`): in squares, the bound's limit is missed by an eleventh.

Known mathematics (Wallis's products; the wave is one of the spline-like bumps). On any numbers with a rule for what is left above 0
(`IsPart`); the constructive reals have one (`aboveZero`). Core Lean only, no choice.
-/

namespace RealityCheck.BumpWave

open Lean.Grind Constructive ConstructiveOrderedField Slope Area TameCurve WaveUncertainty

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

/-! ## What is left of a number above 0 -/

/-- **V is what is left of v above 0**: v itself when v is not below 0, and 0 when v is not above 0, said with no cases. Familiar name:
the positive part, v₊. -/
structure IsPart (v V : α) : Prop where
  nonneg : 0 ≤ V
  above : v ≤ V
  split : V * V = V * v

/-- It is at most any c that is at least v and at least 0. -/
theorem IsPart.le_of {v V c : α} (h : IsPart v V) (hc : 0 ≤ c) (hv : v ≤ c) : V ≤ c := by
  refine le_iff_not_lt.mpr fun k => ?_
  have hV := lt_of_le_of_lt hc k
  refine le_iff_not_lt.mp ?_ ((mul_lt_mul_left hV).mpr k)
  rw [h.split]
  exact le_of_eq_add (c := V * (c - v)) (by constructive_ring) (mul_nonneg h.nonneg (le_iff_sub_nonneg.mp hv))

theorem IsPart.eq_self {v V : α} (h : IsPart v V) (hv : 0 ≤ v) : V = v := le_antisymm (h.le_of hv (le_refl v)) h.above

theorem IsPart.eq_zero {v V : α} (h : IsPart v V) (hv : v ≤ 0) : V = 0 := le_antisymm (h.le_of (le_refl 0) hv) h.nonneg

/-- **The square of what is left above 0 has no corner**: from u to v it goes along the slope 2U with a miss of at most (v − u)². -/
theorem IsPart.square_even {u v U V : α} (hu : IsPart u U) (hv : IsPart v V) :
    Within (V * V) (U * U + 2 * U * (v - u)) ((v - u) * (v - u)) := by
  have two0 : (0 : α) ≤ 2 := le_of_lt two_pos
  have a : 2 * (V * v) - 2 * (V * V) = 0 := by rw [hv.split]; constructive_ring
  have b : 2 * (U * U) - 2 * (U * u) = 0 := by rw [hu.split]; constructive_ring
  constructor
  · refine le_of_eq_add (c := (v - u + U - V) * (v - u + U - V) + 2 * (V * (U - u))) ?_
      (add_nonneg (mul_self_nonneg _) (mul_nonneg two0 (mul_nonneg hv.nonneg (le_iff_sub_nonneg.mp hu.above))))
    calc U * U + 2 * U * (v - u) + (v - u) * (v - u)
        = V * V + ((v - u + U - V) * (v - u + U - V) + 2 * (V * (U - u))) + (2 * (V * v) - 2 * (V * V)) := by constructive_ring
      _ = V * V + ((v - u + U - V) * (v - u + U - V) + 2 * (V * (U - u))) := by rw [a]; constructive_ring
  · refine le_of_eq_add (c := (V - U) * (V - U) + (v - u) * (v - u) + 2 * (U * (V - v))) ?_
      (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
        (mul_nonneg two0 (mul_nonneg hu.nonneg (le_iff_sub_nonneg.mp hv.above))))
    calc V * V + (v - u) * (v - u)
        = U * U + 2 * U * (v - u) + ((V - U) * (V - U) + (v - u) * (v - u) + 2 * (U * (V - v)))
          - (2 * (U * U) - 2 * (U * u)) := by constructive_ring
      _ = U * U + 2 * U * (v - u) + ((V - U) * (V - U) + (v - u) * (v - u) + 2 * (U * (V - v))) := by rw [b]; constructive_ring

/-! ## The bump -/

section Bump
variable (part : α → α)

/-- The larger of 1 and |x|: 1 and what is left of x − 1 and of −x − 1. -/
def reach (x : α) : α := 1 + part (x - 1) + part (-x - 1)

/-- **The bump**: what is left of 1 − x² above 0 (`bump_part`), written as the larger of 1 and |x| squared, less x². -/
def bump (x : α) : α := reach part x * reach part x - x * x

/-- x can't be past 1 and before −1 at once. -/
theorem one_side {x e e' : α} (he : IsPart (x - 1) e) (he' : IsPart (-x - 1) e') : e * e' = 0 := by
  have pos : 0 < e + e' + 2 := lt_of_lt_of_le two_pos (le_of_eq_add (c := e + e') (by constructive_ring) (add_nonneg he.nonneg he'.nonneg))
  refine eq_zero_of_mul (a := e + e' + 2) (.inr pos) ?_
  calc (e + e' + 2) * (e * e') = e * e * e' + e * (e' * e') + 2 * (e * e') := by constructive_ring
    _ = e * (x - 1) * e' + e * (e' * (-x - 1)) + 2 * (e * e') := by rw [he.split, he'.split]
    _ = 0 := by constructive_ring

variable {part} (h : ∀ v, IsPart v (part v))
include h

/-- The bump is what is left of 1 − x² above 0. -/
theorem bump_part (x : α) : IsPart (1 - x * x) (bump part x) := by
  have he := h (x - 1); have he' := h (-x - 1); have z := one_side he he'
  unfold bump reach
  generalize part (x - 1) = e at *; generalize part (-x - 1) = e' at *
  have e0 := he.nonneg; have e0' := he'.nonneg
  have two0 : (0 : α) ≤ 2 := le_of_lt two_pos
  have sum := add_nonneg e0 e0'
  refine ⟨?_, ?_, ?_⟩
  · have a : 0 ≤ 1 + e + e' - x := by
      have := add_nonneg (le_iff_sub_nonneg.mp he.above) e0'
      rwa [show e - (x - 1) + e' = 1 + e + e' - x by constructive_ring] at this
    have b : 0 ≤ 1 + e + e' + x := by
      have := add_nonneg (le_iff_sub_nonneg.mp he'.above) e0
      rwa [show e' - (-x - 1) + e = 1 + e + e' + x by constructive_ring] at this
    have := mul_nonneg a b
    rwa [show (1 + e + e' - x) * (1 + e + e' + x) = (1 + e + e') * (1 + e + e') - x * x by constructive_ring] at this
  · exact le_of_eq_add (c := (e + e') * (e + e') + 2 * (e + e')) (by constructive_ring)
      (add_nonneg (mul_self_nonneg _) (mul_nonneg two0 sum))
  · have a : (1 + e + e' - x) * e = 0 := by
      calc (1 + e + e' - x) * e = e * e' + (e * e - e * (x - 1)) := by constructive_ring
        _ = 0 := by rw [z, he.split]; constructive_ring
    have b : (1 + e + e' + x) * e' = 0 := by
      calc (1 + e + e' + x) * e' = e * e' + (e' * e' - e' * (-x - 1)) := by constructive_ring
        _ = 0 := by rw [z, he'.split]; constructive_ring
    calc ((1 + e + e') * (1 + e + e') - x * x) * ((1 + e + e') * (1 + e + e') - x * x)
        = ((1 + e + e') * (1 + e + e') - x * x) * (1 - x * x)
          + (e + e' + 2) * ((1 + e + e' + x) * ((1 + e + e' - x) * e) + (1 + e + e' - x) * ((1 + e + e' + x) * e')) := by constructive_ring
      _ = ((1 + e + e') * (1 + e + e') - x * x) * (1 - x * x) := by rw [a, b]; constructive_ring

theorem bump_nonneg (x : α) : 0 ≤ bump part x := (bump_part h x).nonneg

theorem bump_le_one (x : α) : bump part x ≤ 1 :=
  (bump_part h x).le_of (le_of_lt zero_lt_one) (le_of_eq_add (c := x * x) (by constructive_ring) (mul_self_nonneg x))

/-- From 1 on, both ways, it is 0. -/
theorem bump_far {L : α} (hL : 1 ≤ L) : bump part L = 0 ∧ bump part (-L) = 0 := by
  have out : 1 ≤ L * L := by
    have o := le_of_lt (zero_lt_one (α := α))
    have g := le_iff_sub_nonneg.mp hL
    exact le_of_eq_add (c := (L - 1) * (L - 1) + (1 + 1) * (L - 1)) (by constructive_ring)
      (add_nonneg (mul_self_nonneg _) (mul_nonneg (add_nonneg o o) g))
  have low : 1 - L * L ≤ 0 := le_of_eq_add (c := L * L - 1) (by constructive_ring) (le_iff_sub_nonneg.mp out)
  exact ⟨(bump_part h L).eq_zero low, (bump_part h (-L)).eq_zero (by rwa [show 1 - -L * -L = 1 - L * L by constructive_ring])⟩

/-- And up to −1. -/
theorem bump_before {x : α} (hx : x ≤ -1) : bump part x = 0 := by
  have k := (bump_far h (L := -x) (le_of_eq_add (c := -1 - x) (by constructive_ring) (le_iff_sub_nonneg.mp hx))).2
  rwa [show - -x = x by constructive_ring] at k

/-- Each power from the second on is the one before it times 1 − x². -/
theorem bump_power (x : α) (n : Nat) : bump part x ^ (n + 2) = bump part x ^ (n + 1) * (1 - x * x) := by
  have s := (bump_part h x).split
  rw [Semiring.pow_succ _ (n + 1), Semiring.pow_succ _ n]
  generalize bump part x = b at *; generalize b ^ n = p
  calc p * b * b = p * (b * b) := by constructive_ring
    _ = p * b * (1 - x * x) := by rw [s]; constructive_ring

/-! ## Its powers are smooth -/

/-- What is left of m·x + k above 0, squared, is tame, for m = 1 and m = −1 alike. -/
theorem tame_side {m k : α} (hm : m * m = 1) :
    Tame (fun x => part (m * x + k) * part (m * x + k)) (fun x => 2 * m * part (m * x + k)) := by
  intro L L0
  have o := le_of_lt (zero_lt_one (α := α))
  have two0 : (0 : α) ≤ 2 := le_of_lt two_pos
  obtain ⟨c, ec⟩ : ∃ c, c = L + (k * k + 1) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [ec]; exact add_nonneg L0 (add_nonneg (mul_self_nonneg k) o)
  have cc := mul_nonneg c0 c0
  have c2 := mul_nonneg two0 c0
  refine ⟨1 + c * c + 2 * c, add_nonneg (add_nonneg o cc) c2, fun x y _ _ _ => ?_, fun x lo hi => ?_⟩
  · have s := (h (m * x + k)).square_even (h (m * y + k))
    show Within (part (m * y + k) * part (m * y + k)) (part (m * x + k) * part (m * x + k) + (y - x) * (2 * m * part (m * x + k))) _
    generalize part (m * y + k) = V at *; generalize part (m * x + k) = U at *
    rw [show U * U + 2 * U * (m * y + k - (m * x + k)) = U * U + (y - x) * (2 * m * U) by constructive_ring,
      show (m * y + k - (m * x + k)) * (m * y + k - (m * x + k)) = m * m * ((y - x) * (y - x)) by constructive_ring, hm] at s
    exact s.wider (le_of_eq_add (c := (c * c + 2 * c) * ((y - x) * (y - x))) (by constructive_ring)
      (mul_nonneg (add_nonneg cc c2) (mul_self_nonneg _)))
  · have far : m * x ≤ L := by
      refine (within_of_mul_self_le L0 ?_).1
      rw [show m * x * (m * x) = m * m * (x * x) by constructive_ring, hm, show 1 * (x * x) = x * x by constructive_ring]
      exact mul_self_le_of_within hi lo
    have p0 := (h (m * x + k)).nonneg
    have pc := (h (m * x + k)).le_of c0 (by rw [ec]; exact add_le_add far (size_below k).1)
    show Within (part (m * x + k) * part (m * x + k)) 0 _ ∧ Within (2 * m * part (m * x + k)) 0 _
    generalize part (m * x + k) = U at *
    have sq : U * U ≤ c * c := mul_self_le_of_within pc (le_trans (le_of_eq_add (c := c) (by constructive_ring) c0) p0)
    refine ⟨within_zero_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact le_trans sq (le_of_eq_add (c := 1 + 2 * c) (by constructive_ring) (add_nonneg o c2))
    · exact le_trans (le_of_eq_add (c := 1 + c * c + 2 * c) (by constructive_ring) (add_nonneg (add_nonneg o cc) c2)) (mul_self_nonneg U)
    · have one := within_of_mul_self_le o (show m * m ≤ 1 * 1 by rw [hm]; exact le_of_eq (by constructive_ring))
      have u : Within U 0 c := within_zero_iff.mpr ⟨pc, le_trans (le_of_eq_add (c := c) (by constructive_ring) c0) p0⟩
      have two : (-2 : α) ≤ 2 := le_of_eq_add (c := 2 + 2) (by constructive_ring) (add_nonneg two0 two0)
      have k := (u.times one.1 one.2).times (le_refl (2 : α)) two
      rw [show 2 * (m * U) = 2 * m * U by constructive_ring, show 2 * (m * (0 : α)) = 0 by constructive_ring] at k
      exact k.wider (le_of_eq_add (c := 1 + c * c) (by constructive_ring) (add_nonneg o cc))

/-- The bump's square is tame, with slope −4x·B. -/
theorem tame_square : Tame (fun x => bump part x * bump part x) (fun x => -4 * (x * bump part x)) := by
  intro L L0
  have o := le_of_lt (zero_lt_one (α := α))
  have two0 : (0 : α) ≤ 2 := le_of_lt two_pos
  have four0 : (0 : α) ≤ 4 := le_of_lt four_pos
  have LL := mul_nonneg L0 L0
  have a := mul_nonneg four0 LL; have b := mul_nonneg four0 L0
  refine ⟨4 * (L * L) + 2 + 4 * L, add_nonneg (add_nonneg a two0) b, fun x y lx xy yl => ?_, fun x lo hi => ?_⟩
  · have s := (bump_part h x).square_even (bump_part h y)
    have U0 := bump_nonneg h x; have U1 := le_iff_sub_nonneg.mp (bump_le_one h x)
    show Within (bump part y * bump part y) (bump part x * bump part x + (y - x) * (-4 * (x * bump part x))) _
    generalize bump part y = V at *; generalize bump part x = U at *
    have hh := mul_self_nonneg (y - x)
    -- the slope's own bend: 2U times the step's square
    have bend : Within (U * U + 2 * U * (1 - y * y - (1 - x * x))) (U * U + (y - x) * (-4 * (x * U))) (2 * ((y - x) * (y - x))) := by
      constructor
      · exact le_of_eq_add (c := 2 * ((y - x) * (y - x)) + 2 * (U * ((y - x) * (y - x)))) (by constructive_ring)
          (add_nonneg (mul_nonneg two0 hh) (mul_nonneg two0 (mul_nonneg U0 hh)))
      · exact le_of_eq_add (c := 2 * ((1 - U) * ((y - x) * (y - x)))) (by constructive_ring)
          (mul_nonneg two0 (mul_nonneg U1 hh))
    have yl' := le_iff_sub_nonneg.mp yl; have xl' := le_iff_sub_nonneg.mp (le_trans xy yl)
    have ly' := le_iff_sub_nonneg.mp (le_trans lx xy); have lx' := le_iff_sub_nonneg.mp lx
    have wide : (x + y) * (x + y) ≤ (2 * L) * (2 * L) := mul_self_le_of_within
      (le_of_eq_add (c := (L - x) + (L - y)) (by constructive_ring) (add_nonneg xl' yl'))
      (le_of_eq_add (c := (x - -L) + (y - -L)) (by constructive_ring) (add_nonneg lx' ly'))
    refine (s.trans bend).wider (le_of_eq_add
      (c := ((2 * L) * (2 * L) - (x + y) * (x + y)) * ((y - x) * (y - x)) + 4 * L * ((y - x) * (y - x))) (by constructive_ring) ?_)
    exact add_nonneg (mul_nonneg (le_iff_sub_nonneg.mp wide) hh) (mul_nonneg b hh)
  · have U0 := bump_nonneg h x; have U1 := bump_le_one h x
    show Within (bump part x * bump part x) 0 _ ∧ Within (-4 * (x * bump part x)) 0 _
    generalize bump part x = U at *
    have u : Within U 0 1 := within_zero_iff.mpr ⟨U1, le_trans (le_of_eq_add (c := 1) (by constructive_ring) o) U0⟩
    have m1 : -(1 : α) ≤ U := (within_zero_iff.mp u).2
    have q := u.times U1 m1
    rw [show U * (0 : α) = 0 by constructive_ring] at q
    have d := (u.times hi lo).times (m := -4) (P := 4) (le_of_eq_add (c := 4 + 4) (by constructive_ring) (add_nonneg four0 four0)) (le_refl _)
    rw [show -4 * (x * (0 : α)) = 0 by constructive_ring] at d
    exact ⟨q.wider (le_of_eq_add (c := 4 * (L * L) + 1 + 4 * L) (by constructive_ring) (add_nonneg (add_nonneg a o) b)),
      d.wider (le_of_eq_add (c := 4 * (L * L) + 2) (by constructive_ring) (add_nonneg a two0))⟩

/-- **Every power of the bump from the second on is tame**: Bᵐ has slope −2m·x·Bᵐ⁻¹, with m = n + 2. -/
theorem tame_power (n : Nat) :
    Tame (fun x => bump part x ^ (n + 2)) (fun x => -(2 * ((n : α) + 2)) * (x * bump part x ^ (n + 1))) := by
  induction n with
  | zero =>
    refine (tame_square h).congr (fun x => ?_) (fun x => ?_)
    · rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero]; constructive_ring
    · rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.natCast_zero]; constructive_ring
  | succ n ih =>
    -- the next power is this one less x² of it
    refine (ih.add (ih.times_place.times_place.scaled (-1))).congr (fun x => ?_) (fun x => ?_)
    · have p := bump_power h x (n + 1)
      show bump part x ^ (n + 2) + -1 * (x * (x * bump part x ^ (n + 2))) = bump part x ^ (n + 1 + 2)
      rw [p]; constructive_ring
    · have p := bump_power h x n
      show -(2 * ((n : α) + 2)) * (x * bump part x ^ (n + 1)) + -1 * (x * bump part x ^ (n + 2) +
          x * (bump part x ^ (n + 2) + x * (-(2 * ((n : α) + 2)) * (x * bump part x ^ (n + 1)))))
        = -(2 * (((n + 1 : Nat) : α) + 2)) * (x * bump part x ^ (n + 2))
      rw [Semiring.natCast_succ, p]
      generalize bump part x ^ (n + 1) = z; generalize (n : α) = c
      constructive_ring

/-! ## Its areas, one from another -/

/-- **The area under the bump**, three times over: 4. -/
theorem area_bump : WholeArea (fun x => 3 * bump part x) 4 := by
  have m1 : (1 : α) * 1 = 1 := by constructive_ring
  have m2 : (-1 : α) * -1 = 1 := by constructive_ring
  have E := tame_side h (k := -1) m1; have E' := tame_side h (k := -1) m2
  have X := (tame_one (α := α)).times_place
  have t := ((X.scaled 3).add (X.times_place.times_place.scaled (-1))).add
    ((E.times_place.add (E.scaled 2)).add (E'.times_place.add (E'.scaled (-2))))
  -- 3x − x³ + e²(x + 2) + e'²(x − 2), with e and e' what is left of x − 1 and of −x − 1
  have whole : Tame (fun x => 3 * x - x * x * x + part (x - 1) * part (x - 1) * (x + 2) + part (-x - 1) * part (-x - 1) * (x - 2))
      (fun x => 3 * bump part x) := by
    refine t.congr (fun x => ?_) (fun x => ?_)
    · show 3 * (x * 1) + -1 * (x * (x * (x * 1))) + (x * (part (1 * x + -1) * part (1 * x + -1)) + 2 * (part (1 * x + -1) * part (1 * x + -1))
          + (x * (part (-1 * x + -1) * part (-1 * x + -1)) + -2 * (part (-1 * x + -1) * part (-1 * x + -1)))) = _
      rw [show 1 * x + -1 = x - 1 by constructive_ring, show -1 * x + -1 = -x - 1 by constructive_ring]
      constructive_ring
    · show 3 * (1 + x * 0) + -1 * (x * (x * 1) + x * (x * 1 + x * (1 + x * 0)))
          + (part (1 * x + -1) * part (1 * x + -1) + x * (2 * 1 * part (1 * x + -1)) + 2 * (2 * 1 * part (1 * x + -1))
          + (part (-1 * x + -1) * part (-1 * x + -1) + x * (2 * -1 * part (-1 * x + -1)) + -2 * (2 * -1 * part (-1 * x + -1)))) = _
      rw [show 1 * x + -1 = x - 1 by constructive_ring, show -1 * x + -1 = -x - 1 by constructive_ring]
      have he := h (x - 1); have he' := h (-x - 1); have z := one_side he he'
      unfold bump reach
      generalize part (x - 1) = e at *; generalize part (-x - 1) = e' at *
      have a : e * (x - 1) - e * e = 0 := by rw [he.split]; constructive_ring
      have b : e' * (-x - 1) - e' * e' = 0 := by rw [he'.split]; constructive_ring
      calc 3 * (1 + x * 0) + -1 * (x * (x * 1) + x * (x * 1 + x * (1 + x * 0)))
          + (e * e + x * (2 * 1 * e) + 2 * (2 * 1 * e) + (e' * e' + x * (2 * -1 * e') + -2 * (2 * -1 * e')))
          = 3 * ((1 + e + e') * (1 + e + e') - x * x) + 2 * (e * (x - 1) - e * e) + 2 * (e' * (-x - 1) - e' * e') - 6 * (e * e') := by
            constructive_ring
        _ = 3 * ((1 + e + e') * (1 + e + e') - x * x) := by rw [a, b, z]; constructive_ring
  have o := le_of_lt (zero_lt_one (α := α))
  -- it is level at 2 from 1 on, and at −2 up to −1
  have k := whole.whole_area (A₀ := -2) (A₁ := 2) (fun x hx => ?_) (fun x hx => ?_)
  · rwa [show (2 : α) - -2 = 4 by constructive_ring] at k
  · have g := le_iff_sub_nonneg.mp hx
    have low : -x - 1 ≤ 0 := le_of_eq_add (c := (x - 1) + (1 + 1)) (by constructive_ring) (add_nonneg g (add_nonneg o o))
    constructor
    · show 3 * x - x * x * x + part (x - 1) * part (x - 1) * (x + 2) + part (-x - 1) * part (-x - 1) * (x - 2) = 2
      rw [(h (x - 1)).eq_self g, (h (-x - 1)).eq_zero low]; constructive_ring
    · show 3 * bump part x = 0
      rw [(bump_far h hx).1]; constructive_ring
  · have g : 0 ≤ -x - 1 := le_of_eq_add (c := -1 - x) (by constructive_ring) (le_iff_sub_nonneg.mp hx)
    have low : x - 1 ≤ 0 := le_of_eq_add (c := (-x - 1) + (1 + 1)) (by constructive_ring) (add_nonneg g (add_nonneg o o))
    constructor
    · show 3 * x - x * x * x + part (x - 1) * part (x - 1) * (x + 2) + part (-x - 1) * part (-x - 1) * (x - 2) = -2
      rw [(h (x - 1)).eq_zero low, (h (-x - 1)).eq_self g]; constructive_ring
    · show 3 * bump part x = 0
      rw [bump_before h hx]; constructive_ring

/-- **Each power's area is 2m/(2m + 1) of the one before**, m = n + 2: x·Bᵐ is 0 at both ends, so there is no area under its slope,
(2m + 1)·Bᵐ − 2m·Bᵐ⁻¹. Said with r the reciprocal of 2m + 1. -/
theorem area_power (n : Nat) {A r : α} (before : WholeArea (fun x => bump part x ^ (n + 1)) A)
    (hr : r * (2 * ((n : α) + 2) + 1) = 1) : WholeArea (fun x => bump part x ^ (n + 2)) (r * (2 * ((n : α) + 2) * A)) := by
  have none : WholeArea (fun x => bump part x ^ (n + 2) + x * (-(2 * ((n : α) + 2)) * (x * bump part x ^ (n + 1)))) 0 := by
    have past : ∀ x, bump part x = 0 → x * bump part x ^ (n + 2) = 0 ∧
        bump part x ^ (n + 2) + x * (-(2 * ((n : α) + 2)) * (x * bump part x ^ (n + 1))) = 0 := fun x z => by
      have a : bump part x ^ (n + 1) = 0 := by rw [z, Semiring.pow_succ]; constructive_ring
      have b : bump part x ^ (n + 2) = 0 := by rw [z, Semiring.pow_succ]; constructive_ring
      rw [a, b]; exact ⟨by constructive_ring, by constructive_ring⟩
    have k := (tame_power h n).times_place.whole_area (A₀ := 0) (A₁ := 0) (fun x hx => past x (bump_far h hx).1)
      (fun x hx => past x (bump_before h hx))
    rwa [show (0 : α) - 0 = 0 by constructive_ring] at k
  have k := (none.add (before.scaled (2 * ((n : α) + 2)))).scaled r
  rw [show (0 : α) + 2 * ((n : α) + 2) * A = 2 * ((n : α) + 2) * A by constructive_ring] at k
  have e : (fun x => bump part x ^ (n + 2)) = fun x => r * (bump part x ^ (n + 2)
      + x * (-(2 * ((n : α) + 2)) * (x * bump part x ^ (n + 1))) + 2 * ((n : α) + 2) * bump part x ^ (n + 1)) := by
    funext x
    have p := bump_power h x n
    generalize bump part x ^ (n + 2) = q at *; generalize bump part x ^ (n + 1) = z at *; generalize (n : α) = c at *
    calc q = r * (2 * (c + 2) + 1) * q := by rw [hr]; constructive_ring
      _ = r * (q + x * (-(2 * (c + 2)) * (x * z)) + 2 * (c + 2) * z) + r * (2 * (c + 2)) * (q - z * (1 - x * x)) := by constructive_ring
      _ = _ := by rw [p]; constructive_ring
  rw [e]; exact k

end Bump

/-! ## The wave -/

/-- A single amplitude at each place, with ⟨s | t⟩ = s̄·t. -/
def amplitude : InnerProduct α (Cx α) where
  add s t := s + t
  smul a s := a * s
  inner s t := Cx.conj s * t
  inner_add s t u := by constructive_ring
  inner_smul s a t := by constructive_ring
  inner_conj s t := by rw [Cx.conj_mul, InnerProduct.conj_conj]; constructive_ring
  inner_nonneg s := by
    refine le_of_eq_add (c := s.re * s.re + s.im * s.im) ?_ (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    show s.re * s.re - -s.im * s.im = 0 + (s.re * s.re + s.im * s.im)
    constructive_ring

/-- The size of a plain number, as an amplitude, is its square. -/
theorem size_plain (r : α) : ((amplitude (α := α)).inner (Cx.ofScalar r) (Cx.ofScalar r)).re = r * r := by
  show r * r - -(0 : α) * 0 = r * r
  constructive_ring

/-- A step that misses by at most m, read as amplitudes. -/
theorem plain_step {h a b s m : α} (k : Within b (a + h * s) m) : ∃ e : Cx α,
    Cx.ofScalar b = amplitude.add (amplitude.add (Cx.ofScalar a) (amplitude.smul (Cx.ofScalar h) (Cx.ofScalar s))) e ∧
      (amplitude.inner e e).re ≤ m * m := by
  refine ⟨Cx.ofScalar (b - (a + h * s)), ?_, ?_⟩
  · refine Cx.ext' ?_ ?_
    · show b = a + (h * s - 0 * 0) + (b - (a + h * s))
      constructive_ring
    · show (0 : α) = 0 + (h * 0 + 0 * s) + 0
      constructive_ring
  · rw [size_plain]
    exact mul_self_le_of_within (le_of_eq_add (c := a + h * s + m - b) (by constructive_ring) (le_iff_sub_nonneg.mp k.1))
      (le_of_eq_add (c := b + m - (a + h * s)) (by constructive_ring) (le_iff_sub_nonneg.mp k.2))

/-- A tame curve that is 0 from 1 on, both ways, is a smooth wave that dies away. -/
theorem _root_.RealityCheck.TameCurve.Tame.smooth_wave {F f : α → α} (t : Tame F f) (far : ∀ L, 1 ≤ L → F L = 0 ∧ F (-L) = 0) :
    SmoothWave amplitude (fun x => Cx.ofScalar (F x)) (fun x => Cx.ofScalar (f x)) where
  even L L0 := by
    obtain ⟨M, M0, even, _⟩ := t L L0
    refine ⟨M * M, mul_nonneg M0 M0, fun x y lx xy yl => ?_⟩
    obtain ⟨e, step, small⟩ := plain_step (even x y lx xy yl)
    exact ⟨e, step, le_trans small (le_of_eq (by constructive_ring))⟩
  bounded L L0 := by
    obtain ⟨M, _, _, near⟩ := t L L0
    refine ⟨M * M, fun x lo hi => ?_⟩
    obtain ⟨a, b⟩ := near x lo hi
    have a := within_zero_iff.mp a; have b := within_zero_iff.mp b
    rw [size_plain, size_plain]
    exact ⟨mul_self_le_of_within a.1 a.2, mul_self_le_of_within b.1 b.2⟩
  fades ε hε := by
    refine ⟨1, le_of_lt zero_lt_one, fun L hL => ?_⟩
    obtain ⟨a, b⟩ := far L hL
    rw [size_plain, size_plain, a, b]
    have none : L * (0 * 0) ≤ ε := le_trans (le_of_eq (by constructive_ring)) (le_of_lt hε)
    exact ⟨none, none⟩

section Wave
variable {part : α → α} (h : ∀ v, IsPart v (part v))
include h

/-- **The bump's square is a smooth wave that dies away.** -/
theorem bump_wave : SmoothWave amplitude (fun x => Cx.ofScalar (bump part x * bump part x))
    (fun x => Cx.ofScalar (-4 * (x * bump part x))) :=
  (tame_square h).smooth_wave fun L hL => by
    obtain ⟨a, b⟩ := bump_far h hL
    rw [a, b]; exact ⟨by constructive_ring, by constructive_ring⟩

/-- **Its three areas**, from the areas A₂ to A₅ under the bump's powers: size A₄, spread in place A₄ − A₅ and spread in momentum
16·(A₂ − A₃), all about 0. What makes them so short is x²·Bᵐ⁻¹ = Bᵐ⁻¹ − Bᵐ. -/
theorem sizes {A₂ A₃ A₄ A₅ : α} (a₂ : WholeArea (fun x => bump part x ^ 2) A₂) (a₃ : WholeArea (fun x => bump part x ^ 3) A₃)
    (a₄ : WholeArea (fun x => bump part x ^ 4) A₄) (a₅ : WholeArea (fun x => bump part x ^ 5) A₅) :
    let f : α → Cx α := fun x => Cx.ofScalar (bump part x * bump part x)
    let f' : α → Cx α := fun x => Cx.ofScalar (-4 * (x * bump part x))
    WholeArea (fun x => (amplitude.inner (f x) (f x)).re) A₄ ∧
      WholeArea (fun x => (amplitude.inner (offPlace amplitude 0 f x) (offPlace amplitude 0 f x)).re) (A₄ + -1 * A₅) ∧
      WholeArea (fun x => (amplitude.inner (offMomentum amplitude 0 f f' x) (offMomentum amplitude 0 f f' x)).re)
        (16 * (A₂ + -1 * A₃)) := by
  intro f f'
  have two : ∀ b : α, b ^ 2 = b * b := fun b => by rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero]; constructive_ring
  have four : ∀ x, bump part x ^ 4 = bump part x * bump part x * (bump part x * bump part x) := fun x => by
    rw [Semiring.pow_succ, Semiring.pow_succ, two]; constructive_ring
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun x => (amplitude.inner (f x) (f x)).re) = fun x => bump part x ^ 4 from
      funext fun x => (size_plain _).trans (four x).symm]
    exact a₄
  · rw [show (fun x => (amplitude.inner (offPlace amplitude 0 f x) (offPlace amplitude 0 f x)).re)
        = fun x => bump part x ^ 4 + -1 * bump part x ^ 5 from funext fun x => ?_]
    · exact a₄.add (a₅.scaled (-1))
    · have place : offPlace amplitude 0 f x = Cx.ofScalar (x * (bump part x * bump part x)) := by
        refine Cx.ext' ?_ ?_
        · show x * (bump part x * bump part x) - 0 * 0 + (-0 * (bump part x * bump part x) - -0 * 0) = x * (bump part x * bump part x)
          constructive_ring
        · show x * 0 + 0 * (bump part x * bump part x) + (-0 * 0 + -0 * (bump part x * bump part x)) = (0 : α)
          constructive_ring
      rw [place, size_plain, bump_power h x 3, four]; constructive_ring
  · rw [show (fun x => (amplitude.inner (offMomentum amplitude 0 f f' x) (offMomentum amplitude 0 f f' x)).re)
        = fun x => 16 * (bump part x ^ 2 + -1 * bump part x ^ 3) from funext fun x => ?_]
    · exact (a₂.add (a₃.scaled (-1))).scaled 16
    · have momentum : (amplitude.inner (offMomentum amplitude 0 f f' x) (offMomentum amplitude 0 f f' x)).re
          = -4 * (x * bump part x) * (-4 * (x * bump part x)) := by
        have e : offMomentum amplitude 0 f f' x = ⟨0, -(-4 * (x * bump part x))⟩ := by
          refine Cx.ext' ?_ ?_
          · show -0 * (-4 * (x * bump part x)) - -1 * 0 + (-0 * (bump part x * bump part x) - -0 * 0) = (0 : α)
            constructive_ring
          · show -0 * 0 + -1 * (-4 * (x * bump part x)) + (-0 * 0 + -0 * (bump part x * bump part x)) = -(-4 * (x * bump part x))
            constructive_ring
        rw [e]
        show (0 : α) * 0 - - -(-4 * (x * bump part x)) * -(-4 * (x * bump part x)) = _
        constructive_ring
      rw [momentum, bump_power h x 1, two]; constructive_ring

end Wave

/-! ## On the constructive reals, as numbers -/

section Numbers
open ConstructiveReal
local notation "R" => ConstructiveReal

/-- What is left of a constructive real above 0: half of v and its size together, with the size as the root of v². -/
def aboveZero (v : R) : R := ofFraction (1 / 2) * (v + root 1 (v * v))

theorem aboveZero_part (v : R) : IsPart v (aboveZero v) := by
  have sq := mul_self_nonneg v
  have r0 : 0 ≤ root 1 (v * v) := root_nonneg _ _
  have rr := root_mul_self sq
  have b := within_of_mul_self_le r0 (le_of_eq rr.symm)
  have t : (2 : R) * ofFraction (1 / 2) = 1 := congrArg ofFraction (show (2 : Fraction) * (1 / 2) = 1 by decide +kernel)
  have h0 : (0 : R) ≤ ofFraction (1 / 2) := of_fractions (p := 0) (by decide +kernel)
  unfold aboveZero
  generalize root 1 (v * v) = r at *; generalize ofFraction (1 / 2) = k at *
  have up := le_iff_sub_nonneg.mp b.1; have dn := le_iff_sub_nonneg.mp b.2
  refine ⟨mul_nonneg h0 ?_, le_of_eq_add (c := k * (r - v)) ?_ (mul_nonneg h0 up), ?_⟩
  · rwa [show v - -r = v + r by constructive_ring] at dn
  · calc k * (v + r) = 2 * k * v + k * (r - v) := by constructive_ring
      _ = v + k * (r - v) := by rw [t]; constructive_ring
  · calc k * (v + r) * (k * (v + r)) = k * (v + r) * (2 * k * v) + k * k * (r * r - v * v) := by constructive_ring
      _ = k * (v + r) * v := by rw [t, rr]; constructive_ring

/-- The bump wave on the constructive reals. -/
def wave (x : R) : Cx R := Cx.ofScalar (bump aboveZero x * bump aboveZero x)
/-- Its slope. -/
def waveSlope (x : R) : Cx R := Cx.ofScalar (-4 * (x * bump aboveZero x))

theorem wave_smooth : SmoothWave amplitude wave waveSlope := bump_wave aboveZero_part

/-- **The wave's three areas as numbers**: size 256/315, squared spread in place 256/3465 and squared spread in momentum 256/105. -/
theorem wave_wholes : WholeArea (fun x => (amplitude.inner (wave x) (wave x)).re) (ofFraction (256 / 315)) ∧
    WholeArea (fun x => (amplitude.inner (offPlace amplitude 0 wave x) (offPlace amplitude 0 wave x)).re) (ofFraction (256 / 3465)) ∧
    WholeArea (fun x => (amplitude.inner (offMomentum amplitude 0 wave waveSlope x) (offMomentum amplitude 0 wave waveSlope x)).re)
      (ofFraction (256 / 105)) := by
  have p := aboveZero_part
  have a₁ : WholeArea (fun x => bump aboveZero x ^ (0 + 1)) (ofFraction (4 / 3)) := by
    have k := (area_bump p).scaled (ofFraction (1 / 3))
    have third : ofFraction (1 / 3) * 3 = 1 := congrArg ofFraction (show (1 / 3 : Fraction) * 3 = 1 by decide +kernel)
    rw [show (fun x => bump aboveZero x ^ (0 + 1)) = fun x => ofFraction (1 / 3) * (3 * bump aboveZero x) from funext fun x => by
      rw [Semiring.pow_succ, Semiring.pow_zero]
      calc 1 * bump aboveZero x = ofFraction (1 / 3) * 3 * bump aboveZero x := by rw [third]
        _ = _ := by constructive_ring,
      show ofFraction (4 / 3) = ofFraction (1 / 3) * 4 from congrArg ofFraction (show (4 / 3 : Fraction) = 1 / 3 * 4 by decide +kernel)]
    exact k
  -- each next power's area is its share of the one before
  have next : ∀ (n : Nat) (A r B : Fraction), WholeArea (fun x => bump aboveZero x ^ (n + 1)) (ofFraction A) →
      r * (2 * ((n : Fraction) + 2) + 1) = 1 → r * (2 * ((n : Fraction) + 2) * A) = B →
      WholeArea (fun x => bump aboveZero x ^ (n + 2)) (ofFraction B) := fun n A r B before hr hB => by
    have k := area_power p n (r := ofFraction r) before
      (show ofFraction (r * (2 * ((n : Fraction) + 2) + 1)) = ofFraction 1 from congrArg ofFraction hr)
    rw [← hB]; exact k
  have a₂ := next 0 _ (1 / 5) (16 / 15) a₁ (by decide +kernel) (by decide +kernel)
  have a₃ := next 1 _ (1 / 7) (32 / 35) a₂ (by decide +kernel) (by decide +kernel)
  have a₄ := next 2 _ (1 / 9) (256 / 315) a₃ (by decide +kernel) (by decide +kernel)
  have a₅ := next 3 _ (1 / 11) (512 / 693) a₄ (by decide +kernel) (by decide +kernel)
  obtain ⟨n, u, w⟩ := sizes p a₂ a₃ a₄ a₅
  rw [show ofFraction (256 / 315) + -1 * ofFraction (512 / 693) = ofFraction (256 / 3465) from
    congrArg ofFraction (show (256 / 315 : Fraction) + -1 * (512 / 693) = 256 / 3465 by decide +kernel)] at u
  rw [show 16 * (ofFraction (16 / 15) + -1 * ofFraction (32 / 35)) = ofFraction (256 / 105) from
    congrArg ofFraction (show (16 : Fraction) * (16 / 15 + -1 * (32 / 35)) = 256 / 105 by decide +kernel)] at w
  exact ⟨n, u, w⟩

/-- The bump wave's average place is 0: x times its size is the slope of a curve that is 0 at both ends. -/
theorem wave_average : WholeArea (fun x => x * (amplitude.inner (wave x) (wave x)).re) 0 := by
  have t := tame_power aboveZero_part 3
  have k := ((t.whole_area (A₀ := 0) (A₁ := 0)
    (fun x hx => by
      have z := (bump_far aboveZero_part hx).1
      constructor
      · show bump aboveZero x ^ (4 + 1) = 0
        rw [z, Semiring.pow_succ]; constructive_ring
      · show -(2 * (((3 : Nat) : R) + 2)) * (x * bump aboveZero x ^ (3 + 1)) = 0
        rw [z, Semiring.pow_succ]; constructive_ring)
    (fun x hx => by
      have z := bump_before aboveZero_part hx
      constructor
      · show bump aboveZero x ^ (4 + 1) = 0
        rw [z, Semiring.pow_succ]; constructive_ring
      · show -(2 * (((3 : Nat) : R) + 2)) * (x * bump aboveZero x ^ (3 + 1)) = 0
        rw [z, Semiring.pow_succ]; constructive_ring))).scaled (-ofFraction (1 / 10))
  rw [show -ofFraction (1 / 10) * ((0 : R) - 0) = 0 by constructive_ring] at k
  refine k.congr fun x => ?_
  have tenth : ofFraction (1 / 10) * (2 * (((3 : Nat) : R) + 2)) = 1 :=
    congrArg ofFraction (show (1 / 10 : Fraction) * (2 * (((3 : Nat) : Fraction) + 2)) = 1 by decide +kernel)
  show -ofFraction (1 / 10) * (-(2 * (((3 : Nat) : R) + 2)) * (x * bump aboveZero x ^ (3 + 1)))
    = x * (amplitude.inner (Cx.ofScalar (bump aboveZero x * bump aboveZero x)) (Cx.ofScalar (bump aboveZero x * bump aboveZero x))).re
  rw [size_plain]
  calc -ofFraction (1 / 10) * (-(2 * (((3 : Nat) : R) + 2)) * (x * bump aboveZero x ^ (3 + 1)))
      = ofFraction (1 / 10) * (2 * (((3 : Nat) : R) + 2)) * (x * bump aboveZero x ^ (3 + 1)) := by constructive_ring
    _ = x * (bump aboveZero x * bump aboveZero x * (bump aboveZero x * bump aboveZero x)) := by
      rw [tenth, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero]; constructive_ring

/-- The same three numbers as areas over the line, the kind that `wave_uncertainty` and the rules for waves take. -/
theorem wave_areas : LineArea (fun x => (amplitude.inner (wave x) (wave x)).re) (ofFraction (256 / 315)) ∧
    LineArea (fun x => (amplitude.inner (offPlace amplitude 0 wave x) (offPlace amplitude 0 wave x)).re) (ofFraction (256 / 3465)) ∧
    LineArea (fun x => (amplitude.inner (offMomentum amplitude 0 wave waveSlope x) (offMomentum amplitude 0 wave waveSlope x)).re)
      (ofFraction (256 / 105)) :=
  ⟨wave_wholes.1.1, wave_wholes.2.1.1, wave_wholes.2.2.1⟩

/-- The uncertainty bound on this wave, N² ≤ 4·U·W: `wave_uncertainty` with the three areas put in. -/
theorem wave_bound : ofFraction (256 / 315) * ofFraction (256 / 315) ≤ 4 * (ofFraction (256 / 3465) * ofFraction (256 / 105)) :=
  wave_uncertainty amplitude exists_whole_above wave_smooth wave_areas.1 wave_areas.2.1 wave_areas.2.2

/-- **How near the bound it comes**, on those same fractions: 4·U·W is twelve elevenths of N². With the roots taken, 2·√U·√W is about
1.044 of N. -/
theorem near_bound : 11 * (4 * ((256 / 3465 : Fraction) * (256 / 105))) = 12 * (256 / 315 * (256 / 315)) := by decide +kernel

end Numbers

end RealityCheck.BumpWave
