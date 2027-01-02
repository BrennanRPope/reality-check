import RealityCheck.ConstructiveFunctions
import RealityCheck.Goals
import RealityCheck.Logarithm
import RealityCheck.SeriesProduct
import RealityCheck.Slope

/-!
# The expansion of a flat universe of matter and a cosmological constant, on the constructive reals

The curve is the textbook one (Peebles, Principles of Physical Cosmology, 1993, §13): with u the time since the start,
in units of 2/(3√Ω_Λ·H₀), the scale factor is (sinh u / sinh u₀)^(2/3), which is 1 now, at u₀ with tanh u₀ = √Ω_Λ.

Read from now instead, at t = u − u₀, the same curve needs neither u₀ nor a division:

  sinh(u₀ + t)/sinh u₀ = cosh t + coth u₀·sinh t = ((1 + μ)eᵗ + (1 − μ)e⁻ᵗ)/2 =: g(t),   μ = coth u₀ = 1/√Ω_Λ,

and the scale factor a(t) is the cube root of g(t)². So it takes the exponential, one square root (μ) and one cube root,
all of which `ConstructiveFunctions` has. (`Theories/LambdaCDM.lean` checks on Mathlib's reals that its own scale factor
is this curve.)

**The rate now** (`near_rate`). Near t = 0, eᵗ is 1 + t to within t², so g(t) is 1 + μt to within μt². The cube of
1 + z is at least 1 + 3z, and at most 1 + 3z + 4z² for small z. Squeezing g² between two cubes gives
a(t) = 1 + Ht to within any share ε of He, for |t| ≤ e and e small enough, with H = 2μ/3. This is the derivative worked
out by hand, one argument for both directions of time.

**The matter era** (`scale_rises`, `scale_at_start`, `scale_at_end`). g(t) is a rising curve plus a rising curve, so the scale factor
grows at every time after the start. Each height y of g up to today's 1 has its time, by one root and one logarithm (`timeAt`,
`growth_at_time`), and two of them are where the scale factor is exactly 1/100 and exactly 1/4: redshift 99 to 3, the stretch over which
K5 asks a ripple to keep step.

**The start** (`start`). The curve is 0 at one time before now, t = −u₀, with e^(2u₀) = (μ + 1)/(μ − 1), so u₀ is half a logarithm. Counted
from there the curve is the textbook one, sinh u / sinh u₀ (`growth_from_start`, `start_gap_pos`), with tanh u₀ = 1/μ (`start_ratio`), and the scale
factor is above 0 and grows at every later time (`scale_pos`, `scale_rises_from_start`).

Known physics and known mathematics; what this file adds is that no step chooses. Core Lean only.
-/

namespace RealityCheck.Expansion

open Lean.Grind Constructive ConstructiveOrderedField ConstructiveReal
open Slope (le_of_eq_add lt_of_eq_add le_of_mul_self_le mul_self_le_of_within neg_le_neg lt_of_cube_lt)

local notation "R" => ConstructiveReal

/-! ## Order facts used throughout -/

theorem mul_le_mul_right {a b c : R} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  have := mul_nonneg (le_iff_sub_nonneg.mp h) hc
  exact le_of_eq_add (c := (b - a) * c) (by constructive_ring) this

theorem num_nonneg (n : Nat) : (0 : R) ≤ ofFraction n := of_fractions OrderedFieldFacts.natCast_nonneg

/-- `num% n`: the numeral n is not below 0. -/
local macro "num% " n:num : term => `(show (0 : ConstructiveReal) ≤ $n from num_nonneg $n)

/-- A cube's root is at most another's when the cubes are in order. -/
theorem le_of_cube_le {a b : R} (hb : 0 ≤ b) (h : a * a * a ≤ b * b * b) : a ≤ b := by
  refine le_iff_not_lt.mpr fun k => ?_
  have hp := lt_of_le_of_lt hb k
  have s : b * b ≤ a * a := le_of_lt (lt_of_le_of_lt (mul_le_mul_right hb (le_of_lt k)) ((mul_lt_mul_left hp).mpr k))
  exact le_iff_not_lt.mp h (lt_of_le_of_lt (mul_le_mul_right hb s) ((mul_lt_mul_left (mul_pos hp hp)).mpr k))

/-! ## The curve -/

/-- μ = coth u₀ = 1/√Ω_Λ, the positive root of 1000/685 = 200/137 (Ω_Λ = 0.685). -/
def mu : R := root 1 (ofFraction (200 / 137))

theorem mu_sq : mu * mu = ofFraction (200 / 137) := root_mul_self (of_fractions (p := 0) (by decide +kernel))

theorem mu_nonneg : 0 ≤ mu := root_nonneg _ _
theorem one_le_mu : 1 ≤ mu := by
  refine le_of_mul_self_le mu_nonneg ?_
  rw [mu_sq]; exact of_fractions (p := 1 * 1) (by decide +kernel)
theorem mu_le_two : mu ≤ 2 := by
  refine le_of_mul_self_le (num_nonneg 2) ?_
  rw [mu_sq]; exact of_fractions (q := 2 * 2) (by decide +kernel)
theorem mu_pos : 0 < mu := lt_of_lt_of_le zero_lt_one one_le_mu

/-- g(t) = sinh(u₀ + t)/sinh u₀. -/
def growth (t : R) : R := ofFraction (1 / 2) * ((1 + mu) * exp t + (1 - mu) * exp (-t))

/-- The scale factor at time t from now: the cube root of g(t)². -/
def scale (t : R) : R := root 2 (growth t * growth t)

/-- The rate of expansion now, 2μ/3, in the curve's unit of time. -/
def rate : R := ofFraction (1 / 3) * (2 * mu)

theorem two_half : 2 * ofFraction (1 / 2) = 1 := by
  refine eq_of (x := SettlingRun.mul (SettlingRun.const 2) (SettlingRun.const (1 / 2))) (y := SettlingRun.const 1) fun _ => ?_
  show (2 : Fraction) * (1 / 2) = 1; decide +kernel
theorem three_third : 3 * ofFraction (1 / 3) = 1 := by
  refine eq_of (x := SettlingRun.mul (SettlingRun.const 3) (SettlingRun.const (1 / 3))) (y := SettlingRun.const 1) fun _ => ?_
  show (3 : Fraction) * (1 / 3) = 1; decide +kernel

theorem three_rate : 3 * rate = 2 * mu := by
  show 3 * (ofFraction (1 / 3) * (2 * mu)) = _
  rw [show 3 * (ofFraction (1 / 3) * (2 * mu)) = 3 * ofFraction (1 / 3) * (2 * mu) by constructive_ring, three_third,
    Semiring.one_mul]

theorem rate_pos : 0 < rate :=
  mul_pos (show (0 : R) < ofFraction (1 / 3) from lt_of_fractions (by decide +kernel)) (mul_pos (natCast_pos 1) mu_pos)

theorem scale_nonneg (t : R) : 0 ≤ scale t := root_nonneg _ _

theorem scale_cube (t : R) : scale t * scale t * scale t = growth t * growth t := by
  have := root_pow 2 (mul_self_nonneg (growth t))
  rwa [show root 2 (growth t * growth t) ^ (2 + 1) = scale t * scale t * scale t by
    show 1 * scale t * scale t * scale t = _; constructive_ring] at this

theorem growth_now : growth 0 = 1 := by
  show ofFraction (1 / 2) * ((1 + mu) * exp 0 + (1 - mu) * exp (-0)) = 1
  rw [show (-0 : R) = 0 by constructive_ring, exp_zero,
    show ofFraction (1 / 2) * ((1 + mu) * 1 + (1 - mu) * 1) = 2 * ofFraction (1 / 2) by constructive_ring, two_half]

theorem scale_now : scale 0 = 1 := by
  have c := scale_cube 0
  rw [growth_now] at c
  have e : (1 : R) * 1 = 1 * 1 * 1 := by constructive_ring
  rw [e] at c
  exact le_antisymm (le_of_cube_le (num_nonneg 1) (le_of_eq c))
    (le_of_cube_le (scale_nonneg 0) (le_of_eq c.symm))

/-- g(t) is 1 + μt to within μe², for |t| ≤ e ≤ 1. -/
theorem growth_near {t e : R} (he : 0 ≤ e) (he1 : e ≤ 1) (ht : t ≤ e) (ht' : -e ≤ t) :
    growth t ≤ 1 + mu * t + mu * (e * e) ∧ 1 + mu * t - mu * (e * e) ≤ growth t := by
  obtain ⟨a1, a2⟩ := exp_near_zero he he1 ht ht'
  have nt : -t ≤ e := le_iff_sub_nonneg.mpr (by
    have := le_iff_sub_nonneg.mp ht'; rwa [show t - -e = e - -t by constructive_ring] at this)
  have nt' : -e ≤ -t := le_iff_sub_nonneg.mpr (by
    have := le_iff_sub_nonneg.mp ht; rwa [show e - t = -t - -e by constructive_ring] at this)
  obtain ⟨b1, b2⟩ := exp_near_zero he he1 nt nt'
  have hm := le_iff_sub_nonneg.mp one_le_mu
  have hp : 0 ≤ 1 + mu := add_nonneg (num_nonneg 1) mu_nonneg
  have hh : (0 : R) ≤ ofFraction (1 / 2) := of_fractions (by decide +kernel)
  have two := two_half
  unfold growth
  generalize exp t = p at *; generalize exp (-t) = q at *; generalize ofFraction (1 / 2) = h at *
  have c1 := mul_nonneg hh (mul_nonneg hp (le_iff_sub_nonneg.mp a1))
  have c2 := mul_nonneg hh (mul_nonneg hp (le_iff_sub_nonneg.mp a2))
  have d1 := mul_nonneg hh (mul_nonneg hm (le_iff_sub_nonneg.mp b1))
  have d2 := mul_nonneg hh (mul_nonneg hm (le_iff_sub_nonneg.mp b2))
  constructor
  · refine le_of_eq_add ?_ (add_nonneg c1 d2)
    calc 1 + mu * t + mu * (e * e) = 2 * h * (1 + mu * t + mu * (e * e)) := by rw [two, Semiring.one_mul]
      _ = _ := by constructive_ring
  · refine le_of_eq_add ?_ (add_nonneg c2 d1)
    calc _ = 2 * h * (1 + mu * t - mu * (e * e)) + (h * ((1 + mu) * (p - (1 + t + -(e * e))))
          + h * ((mu - 1) * (1 + -t + e * e - q))) := by constructive_ring
      _ = _ := by rw [two, Semiring.one_mul]

/-! ## The rate now -/

/-- **Near now the scale factor is 1 + Ht**, to within any share ε of He, for every time t within e of now, when e is at
most a 21st of ε. -/
theorem near_rate {t e ε : R} (he : 0 < e) (hε : ε ≤ 1) (small : 21 * e ≤ ε) (ht : t ≤ e) (ht' : -e ≤ t) :
    scale t ≤ 1 + rate * t + ε * (rate * e) ∧ 1 + rate * t - ε * (rate * e) ≤ scale t := by
  have e0 := le_of_lt he
  have m0 := mu_nonneg; have H0 := le_of_lt rate_pos
  have m2 := le_iff_sub_nonneg.mp mu_le_two
  have s0 := le_iff_sub_nonneg.mp small; have ε1 := le_iff_sub_nonneg.mp hε
  have t1 := le_iff_sub_nonneg.mp ht; have t2 := le_iff_sub_nonneg.mp ht'
  have e21 : 0 ≤ 1 - 21 * e := by
    have := add_nonneg s0 ε1; rwa [show ε - 21 * e + (1 - ε) = 1 - 21 * e by constructive_ring] at this
  have he1 : e ≤ 1 := le_iff_sub_nonneg.mpr (by
    have := add_nonneg e21 (mul_nonneg (num% 20) e0)
    rwa [show 1 - 21 * e + 20 * e = 1 - e by constructive_ring] at this)
  have hε0 : 0 ≤ ε := by
    have := add_nonneg s0 (mul_nonneg (num% 21) e0); rwa [show ε - 21 * e + 21 * e = ε by constructive_ring] at this
  have ee := mul_nonneg e0 e0
  have me := mul_nonneg m0 e0; have mee := mul_nonneg m0 ee
  have r3 := three_rate
  obtain ⟨g1, g2⟩ := growth_near e0 he1 ht ht'
  -- 1 + μt − μe² is not below 0
  have v0 : 0 ≤ 1 + mu * t - mu * (e * e) := by
    have a := mul_nonneg m0 t2
    have b := mul_nonneg m2 (add_nonneg e0 ee)
    have c := mul_nonneg e0 (le_iff_sub_nonneg.mp he1)
    have := add_nonneg (add_nonneg (add_nonneg a b) (mul_nonneg (num% 2) c)) (add_nonneg e21 (mul_nonneg (num% 17) e0))
    rwa [show mu * (t - -e) + (2 - mu) * (e + e * e) + 2 * (e * (1 - e)) + (1 - 21 * e + 17 * e)
      = 1 + mu * t - mu * (e * e) by constructive_ring] at this
  have g0 := le_trans v0 g2
  -- μe² is at most a 21st of μεe
  have key : 0 ≤ mu * (ε * e) - 21 * (mu * (e * e)) := by
    have := mul_nonneg me s0; rwa [show mu * e * (ε - 21 * e) = mu * (ε * e) - 21 * (mu * (e * e)) by constructive_ring] at this
  have cube := scale_cube t
  constructor
  · -- g² ≤ (1 + μt + μe²)² ≤ 1 + 3z ≤ (1 + z)³ with z = Ht + εHe
    have He := mul_nonneg H0 e0
    have z3 : 0 ≤ 1 + rate * t + ε * (rate * e) := by
      have a := mul_nonneg H0 t2
      have b : 0 ≤ 1 - rate * e := by
        have := mul_nonneg (show (0 : R) ≤ ofFraction (1 / 3) from of_fractions (by decide +kernel))
          (add_nonneg (add_nonneg (mul_nonneg m2 (mul_nonneg (num% 2) e0)) e21) (add_nonneg (num% 2) (mul_nonneg (num% 17) e0)))
        rw [show (2 - mu) * (2 * e) + (1 - 21 * e) + (2 + 17 * e) = 3 * 1 - 2 * mu * e by constructive_ring, ← r3,
          show ofFraction (1 / 3) * (3 * 1 - 3 * rate * e) = 3 * ofFraction (1 / 3) * (1 - rate * e) by constructive_ring,
          three_third, Semiring.one_mul] at this
        exact this
      have := add_nonneg (add_nonneg a b) (mul_nonneg hε0 He)
      rwa [show rate * (t - -e) + (1 - rate * e) + ε * (rate * e) = 1 + rate * t + ε * (rate * e) by constructive_ring] at this
    refine le_of_cube_le z3 ?_
    rw [cube]
    have sq1 : growth t * growth t ≤ (1 + mu * t + mu * (e * e)) * (1 + mu * t + mu * (e * e)) :=
      mul_self_le_of_within g1 (le_trans (le_iff_sub_nonneg.mpr (by
        rw [show 0 - -(1 + mu * t + mu * (e * e)) = 1 + mu * t - mu * (e * e) + 2 * (mu * (e * e)) by constructive_ring]
        exact add_nonneg v0 (mul_nonneg (num% 2) mee))) g0)
    refine le_trans sq1 ?_
    have x : (t + e * e) * (t + e * e) ≤ (2 * e) * (2 * e) := by
      have c := mul_nonneg e0 (le_iff_sub_nonneg.mp he1)
      refine mul_self_le_of_within (le_iff_sub_nonneg.mpr ?_) (le_iff_sub_nonneg.mpr ?_)
      · rw [show 2 * e - (t + e * e) = (e - t) + e * (1 - e) by constructive_ring]; exact add_nonneg t1 c
      · rw [show t + e * e - -(2 * e) = (t - -e) + (e + e * e) by constructive_ring]
        exact add_nonneg t2 (add_nonneg e0 ee)
    have y := mul_nonneg (mul_nonneg m0 m0) (le_iff_sub_nonneg.mp x)
    have w := mul_nonneg (mul_nonneg (num% 4) mee) m2
    have zz := mul_nonneg (mul_self_nonneg (rate * t + ε * (rate * e))) (add_nonneg (num% 2) z3)
    refine le_of_eq_add ?_ (add_nonneg (add_nonneg (add_nonneg y w) zz)
      (add_nonneg (mul_nonneg (num% 2) key) (mul_nonneg (num% 32) mee)))
    calc _ = 1 + 3 * rate * t + 3 * rate * (ε * e)
          + (rate * t + ε * (rate * e)) * (rate * t + ε * (rate * e)) * (2 + (1 + rate * t + ε * (rate * e))) := by
          constructive_ring
      _ = _ := by rw [r3]; constructive_ring
  · -- (1 + z)³ ≤ 1 + 3z + 4z² ≤ (1 + μt − μe²)² ≤ g² with z = Ht − εHe
    refine le_of_cube_le (scale_nonneg t) ?_
    rw [cube]
    have sq1 : (1 + mu * t - mu * (e * e)) * (1 + mu * t - mu * (e * e)) ≤ growth t * growth t :=
      mul_self_le_of_within g2 (le_trans (le_iff_sub_nonneg.mpr (by
        rw [show 0 - -growth t = growth t by constructive_ring]; exact g0)) v0)
    refine le_trans ?_ sq1
    have Hm : 0 ≤ mu - rate := by
      have := mul_nonneg (show (0 : R) ≤ ofFraction (1 / 3) from of_fractions (by decide +kernel)) m0
      rwa [show ofFraction (1 / 3) * mu = 3 * ofFraction (1 / 3) * mu - ofFraction (1 / 3) * (2 * mu) by constructive_ring,
        three_third, Semiring.one_mul] at this
    -- |t − εe| ≤ 2e
    have x : (t - ε * e) * (t - ε * e) ≤ (2 * e) * (2 * e) := by
      have a := mul_nonneg hε0 e0; have b := mul_nonneg ε1 e0
      refine mul_self_le_of_within (le_iff_sub_nonneg.mpr ?_) (le_iff_sub_nonneg.mpr ?_)
      · rw [show 2 * e - (t - ε * e) = (e - t) + (e + ε * e) by constructive_ring]; exact add_nonneg t1 (add_nonneg e0 a)
      · rw [show t - ε * e - -(2 * e) = (t - -e) + (1 - ε) * e by constructive_ring]; exact add_nonneg t2 b
    have HH := mul_self_nonneg rate
    -- H² ≤ μ² ≤ 2μ
    have h2 : 0 ≤ 2 * mu - rate * rate := by
      have := add_nonneg (mul_nonneg Hm (add_nonneg m0 H0)) (mul_nonneg m0 m2)
      rwa [show (mu - rate) * (mu + rate) + mu * (2 - mu) = 2 * mu - rate * rate by constructive_ring] at this
    have z1 : 0 ≤ 1 - (rate * t - ε * (rate * e)) := by
      have a := mul_nonneg H0 t1; have b := mul_nonneg hε0 (mul_nonneg H0 e0)
      have c := mul_nonneg Hm e0; have d := mul_nonneg m2 e0
      have := add_nonneg (add_nonneg (add_nonneg a b) (add_nonneg c d)) (add_nonneg e21 (mul_nonneg (num% 19) e0))
      rwa [show rate * (e - t) + ε * (rate * e) + ((mu - rate) * e + (2 - mu) * e) + (1 - 21 * e + 19 * e)
        = 1 - (rate * t - ε * (rate * e)) by constructive_ring] at this
    have p1 := mul_nonneg (mul_self_nonneg (rate * t - ε * (rate * e))) z1
    have p2 := mul_nonneg (mul_nonneg (num% 4) HH) (le_iff_sub_nonneg.mp x)
    have p3 := mul_nonneg (mul_nonneg (num% 16) ee) h2
    have p4 := mul_self_nonneg (mu * t - mu * (e * e))
    refine le_of_eq_add ?_ (add_nonneg (add_nonneg (add_nonneg p1 p2) (add_nonneg p3 p4))
      (add_nonneg (mul_nonneg (num% 2) key) (mul_nonneg (num% 8) mee)))
    calc _ = (1 + 2 * mu * t + (mu * t - mu * (e * e)) * (mu * t - mu * (e * e)) - 2 * (mu * (e * e))) := by constructive_ring
      _ = 1 + 3 * rate * t - 3 * rate * (ε * e) + 2 * (mu * (ε * e)) + (mu * t - mu * (e * e)) * (mu * t - mu * (e * e))
          - 2 * (mu * (e * e)) := by rw [r3]; constructive_ring
      _ = _ := by constructive_ring

/-! ## The scale factor grows -/

/-- What g grows by between two times: each of its two parts gives something not below 0. -/
theorem growth_gain (t t' : R) : growth t' = growth t +
    ofFraction (1 / 2) * ((1 + mu) * (exp t' - exp t) + (mu - 1) * (exp (-t) - exp (-t'))) := by
  unfold growth; constructive_ring

theorem half_pos : (0 : R) < ofFraction (1 / 2) := lt_of_fractions (p := 0) (by decide +kernel)
theorem one_add_mu_pos : 0 < 1 + mu := add_pos zero_lt_one mu_pos

/-- g's second part gains too: μ is at least 1 and e⁻ᵗ falls, so its share of the gain is not below 0. -/
theorem growth_falls_back {t t' : R} (h : t ≤ t') : 0 ≤ (mu - 1) * (exp (-t) - exp (-t')) :=
  mul_nonneg (le_iff_sub_nonneg.mp one_le_mu) (le_iff_sub_nonneg.mp (exp_le_exp (neg_le_neg h)))

/-- g never falls. -/
theorem growth_le {t t' : R} (h : t ≤ t') : growth t ≤ growth t' :=
  le_of_eq_add (growth_gain t t') (mul_nonneg (le_of_lt half_pos) (add_nonneg
    (mul_nonneg (le_of_lt one_add_mu_pos) (le_iff_sub_nonneg.mp (exp_le_exp h))) (growth_falls_back h)))

/-- g rises. -/
theorem growth_rises {t t' : R} (h : t < t') : growth t < growth t' :=
  Slope.lt_of_eq_add (growth_gain t t') (mul_pos half_pos (lt_of_lt_of_le
    (mul_pos one_add_mu_pos (lt_iff_sub_pos.mp (exp_lt_exp h))) (le_of_eq_add rfl (growth_falls_back (le_of_lt h)))))

/-- **The scale factor grows** from any time at which g is not below 0, that is, at every time after the start. -/
theorem scale_rises {t t' : R} (start : 0 ≤ growth t) (h : t < t') : scale t < scale t' := by
  refine lt_of_cube_lt (scale_nonneg t) (scale_nonneg t') ?_
  rw [scale_cube, scale_cube]
  exact Slope.mul_self_lt start (growth_rises h)

/-! ## The matter era: from a hundredth of today's size to a quarter -/

theorem mu_between : ofFraction (1208244 / 1000000) ≤ mu ∧ mu ≤ ofFraction (1208245 / 1000000) := by
  constructor
  · refine le_of_mul_self_le mu_nonneg ?_
    rw [mu_sq]; exact of_fractions (p := 1208244 / 1000000 * (1208244 / 1000000)) (by decide +kernel)
  · refine le_of_mul_self_le (of_fractions (p := 0) (by decide +kernel)) ?_
    rw [mu_sq]; exact of_fractions (q := 1208245 / 1000000 * (1208245 / 1000000)) (by decide +kernel)

theorem mu_sub_one_pos : 0 < mu - 1 :=
  lt_iff_sub_pos.mp (lt_of_lt_of_le (show ofFraction 1 < ofFraction (1208244 / 1000000) from lt_of_fractions (by decide +kernel))
    mu_between.1)

/-! ## The time at which the curve has a given height -/

/-- **The time at which g is y**, for any y up to 1: −log((√(y² + μ² − 1) − y)/(μ − 1)). It is where (1 + μ)eᵗ and (μ − 1)e⁻ᵗ, whose product never
changes, are 2y apart. Familiar form: t = arsinh(y·sinh u₀) − u₀. -/
def timeAt (y : R) : R := -log ((root 1 (y * y + (mu * mu - 1)) - y) * reciprocal (mu - 1) mu_sub_one_pos)

theorem growth_at_time {y : R} (y1 : y ≤ 1) : growth (timeAt y) = y := by
  have inv : (mu - 1) * reciprocal (mu - 1) mu_sub_one_pos = 1 := mul_recip _ mu_sub_one_pos
  have r0 : 0 ≤ reciprocal (mu - 1) mu_sub_one_pos := le_of_lt (recip_pos _ mu_sub_one_pos)
  have m0 := le_of_lt mu_sub_one_pos
  have under : 0 ≤ y * y + (mu * mu - 1) := by
    rw [show mu * mu - 1 = (mu - 1) * (1 + mu) by constructive_ring]
    exact add_nonneg (mul_self_nonneg y) (mul_nonneg m0 (le_of_lt one_add_mu_pos))
  have s0 := root_nonneg 1 (y * y + (mu * mu - 1)); have ss := root_mul_self under
  have i := exp_mul_exp_neg (timeAt y)
  have back : ∀ a : R, - -a = a := fun a => by constructive_ring
  have top : ∀ a : R, a = (root 1 (y * y + (mu * mu - 1)) - y) * reciprocal (mu - 1) mu_sub_one_pos → -timeAt y = log a := fun a e => by
    rw [e]; exact back _
  generalize root 1 (y * y + (mu * mu - 1)) = s at *
  generalize reciprocal (mu - 1) mu_sub_one_pos = r at *
  have top := top _ rfl
  have far : 0 ≤ s - y - (mu - 1) := by
    refine le_trans (le_iff_sub_nonneg.mp (le_of_mul_self_le (a := y + (mu - 1)) s0 ?_)) (le_of_eq (by constructive_ring))
    rw [ss]
    exact le_of_eq_add (c := 2 * ((mu - 1) * (1 - y))) (by constructive_ring) (mul_nonneg (num% 2) (mul_nonneg m0 (le_iff_sub_nonneg.mp y1)))
  have one : 1 ≤ (s - y) * r := by
    refine le_of_eq_add (c := (s - y - (mu - 1)) * r) ?_ (mul_nonneg far r0)
    calc (s - y) * r = (mu - 1) * r + (s - y - (mu - 1)) * r := by constructive_ring
      _ = 1 + (s - y - (mu - 1)) * r := by rw [inv]
  unfold growth
  rw [top, exp_log one] at i ⊢
  generalize exp (timeAt y) = E at *
  have rise : (1 + mu) * E = s + y := by
    calc (1 + mu) * E = (mu - 1) * r * ((1 + mu) * E) := by rw [inv]; constructive_ring
      _ = (y * y + (mu * mu - 1) - y * y) * r * E := by constructive_ring
      _ = (s * s - y * y) * r * E := by rw [ss]
      _ = (s + y) * (E * ((s - y) * r)) := by constructive_ring
      _ = s + y := by rw [i]; constructive_ring
  calc ofFraction (1 / 2) * ((1 + mu) * E + (1 - mu) * ((s - y) * r))
      = ofFraction (1 / 2) * ((1 + mu) * E - (mu - 1) * r * (s - y)) := by constructive_ring
    _ = 2 * ofFraction (1 / 2) * y := by rw [rise, inv]; constructive_ring
    _ = y := by rw [two_half]; constructive_ring

/-- Of two times the one at which the curve is higher is later. -/
theorem lt_of_growth_lt {t t' : R} (h : growth t < growth t') : t < t' := by
  have gain := lt_iff_sub_pos.mp h
  have i := exp_mul_exp_neg t; have i' := exp_mul_exp_neg t'
  have p := exp_pos (-t); have p' := exp_pos (-t')
  rw [growth_gain t t'] at gain
  refine lt_of_exp_lt (lt_iff_sub_pos.mpr ?_)
  have whole : ofFraction (1 / 2) * ((1 + mu) * (exp t' - exp t) + (mu - 1) * (exp (-t) - exp (-t')))
      = ofFraction (1 / 2) * (1 + mu + (mu - 1) * (exp (-t) * exp (-t'))) * (exp t' - exp t) := by
    generalize exp t = a at *; generalize exp t' = b at *; generalize exp (-t) = c at *; generalize exp (-t') = d at *
    calc ofFraction (1 / 2) * ((1 + mu) * (b - a) + (mu - 1) * (c - d))
        = ofFraction (1 / 2) * ((1 + mu) * (b - a) + (mu - 1) * (c * 1 - d * 1)) := by constructive_ring
      _ = ofFraction (1 / 2) * ((1 + mu) * (b - a) + (mu - 1) * (c * (b * d) - d * (a * c))) := by rw [i, i']
      _ = ofFraction (1 / 2) * (1 + mu + (mu - 1) * (c * d)) * (b - a) := by constructive_ring
  have steep : 0 < ofFraction (1 / 2) * (1 + mu + (mu - 1) * (exp (-t) * exp (-t'))) :=
    mul_pos half_pos (add_pos one_add_mu_pos (mul_pos mu_sub_one_pos (mul_pos p p')))
  refine pos_of_mul_pos steep ?_
  rw [← whole]
  exact lt_of_lt_of_le gain (le_of_eq (by constructive_ring))

/-- The scale factor is b when b³ = g². -/
theorem scale_eq {t b : R} (b0 : 0 ≤ b) (h : b * b * b = growth t * growth t) : scale t = b := by
  have c := (scale_cube t).trans h.symm
  exact le_antisymm (le_of_cube_le b0 (le_of_eq c)) (le_of_cube_le (scale_nonneg t) (le_of_eq c.symm))

/-- When the matter era is taken to start, in the curve's unit of time from now: redshift 99 (`scale_at_start`). -/
def matterStart : R := timeAt (ofFraction (1 / 1000))

/-- And to end: redshift 3 (`scale_at_end`). -/
def matterEnd : R := timeAt (ofFraction (1 / 8))

theorem growth_at_start : growth matterStart = ofFraction (1 / 1000) :=
  growth_at_time (of_fractions (q := 1) (by decide +kernel))

theorem growth_at_end : growth matterEnd = ofFraction (1 / 8) :=
  growth_at_time (of_fractions (q := 1) (by decide +kernel))

/-- **The scale factor is exactly 1/100 at the start of the matter era.** -/
theorem scale_at_start : scale matterStart = ofFraction (1 / 100) :=
  scale_eq (of_fractions (p := 0) (by decide +kernel)) (by
    rw [growth_at_start]
    exact congrArg ofFraction (show (1 / 100 : Fraction) * (1 / 100) * (1 / 100) = 1 / 1000 * (1 / 1000) by decide +kernel))

/-- **And exactly 1/4 at its end.** -/
theorem scale_at_end : scale matterEnd = ofFraction (1 / 4) :=
  scale_eq (of_fractions (p := 0) (by decide +kernel)) (by
    rw [growth_at_end]
    exact congrArg ofFraction (show (1 / 4 : Fraction) * (1 / 4) * (1 / 4) = 1 / 8 * (1 / 8) by decide +kernel))

theorem start_before_end : matterStart < matterEnd :=
  lt_of_growth_lt (by rw [growth_at_start, growth_at_end]; exact lt_of_fractions (by decide +kernel))

/-- g is above 0 through the whole era. -/
theorem growth_in_era {t : R} (h : matterStart ≤ t) : 0 ≤ growth t := by
  refine le_trans ?_ (growth_le h)
  rw [growth_at_start]; exact of_fractions (p := 0) (by decide +kernel)

/-! ## The start -/

/-- **The start of the universe**, in the curve's unit of time from now: −u₀, with u₀ half the logarithm of
(μ + 1)/(μ − 1) = 1 + 2/(μ − 1). -/
def start : R := -(ofFraction (1 / 2) * log (1 + 2 * reciprocal (mu - 1) mu_sub_one_pos))

/-- (μ − 1)·e^(2u₀) = 1 + μ. -/
theorem start_square : (mu - 1) * (exp (-start) * exp (-start)) = 1 + mu := by
  have inv : (mu - 1) * reciprocal (mu - 1) mu_sub_one_pos = 1 := mul_recip _ mu_sub_one_pos
  have r0 : 0 < reciprocal (mu - 1) mu_sub_one_pos := recip_pos _ mu_sub_one_pos
  have one : (1 : R) ≤ 1 + 2 * reciprocal (mu - 1) mu_sub_one_pos := le_of_eq_add rfl (mul_nonneg (num% 2) (le_of_lt r0))
  have twice : -start + -start = log (1 + 2 * reciprocal (mu - 1) mu_sub_one_pos) := by
    unfold start
    generalize log (1 + 2 * reciprocal (mu - 1) mu_sub_one_pos) = l
    calc - -(ofFraction (1 / 2) * l) + - -(ofFraction (1 / 2) * l) = 2 * ofFraction (1 / 2) * l := by constructive_ring
      _ = l := by rw [two_half]; constructive_ring
  rw [← exp_add, twice, exp_log one]
  calc (mu - 1) * (1 + 2 * reciprocal (mu - 1) mu_sub_one_pos)
      = mu - 1 + 2 * ((mu - 1) * reciprocal (mu - 1) mu_sub_one_pos) := by constructive_ring
    _ = 1 + mu := by rw [inv]; constructive_ring

/-- At the start the curve's two parts are equal and opposite: (1 + μ)·e^(−u₀) = (μ − 1)·e^(u₀). -/
theorem start_balance : (1 + mu) * exp start = (mu - 1) * exp (-start) := by
  calc (1 + mu) * exp start = (mu - 1) * (exp (-start) * exp (-start)) * exp start := by rw [start_square]
    _ = (mu - 1) * exp (-start) * (exp start * exp (-start)) := by constructive_ring
    _ = (mu - 1) * exp (-start) := by rw [exp_mul_exp_neg]; constructive_ring

/-- **The curve is 0 at the start.** -/
theorem growth_start : growth start = 0 := by
  unfold growth
  calc ofFraction (1 / 2) * ((1 + mu) * exp start + (1 - mu) * exp (-start))
      = ofFraction (1 / 2) * ((mu - 1) * exp (-start) + (1 - mu) * exp (-start)) := by rw [start_balance]
    _ = 0 := by constructive_ring

/-- **Counted from the start the curve is the textbook one**: g·(e^(u₀) − e^(−u₀)) = eᵘ − e⁻ᵘ a time u after the start. Familiar form:
sinh u / sinh u₀. -/
theorem growth_from_start (u : R) : growth (start + u) * (exp (-start) - exp start) = exp u - exp (-u) := by
  have b := start_balance; have s := start_square; have i := exp_mul_exp_neg start
  unfold growth
  rw [show -(start + u) = -start + -u by constructive_ring, exp_add, exp_add]
  generalize exp start = l at *; generalize exp (-start) = h at *; generalize exp u = E; generalize exp (-u) = F
  calc ofFraction (1 / 2) * ((1 + mu) * (l * E) + (1 - mu) * (h * F)) * (h - l)
      = ofFraction (1 / 2) * ((1 + mu) * l * E - (mu - 1) * h * F) * (h - l) := by constructive_ring
    _ = ofFraction (1 / 2) * ((mu - 1) * h * E - (mu - 1) * h * F) * (h - l) := by rw [b]
    _ = ofFraction (1 / 2) * ((mu - 1) * (h * h) - (mu - 1) * (l * h)) * (E - F) := by constructive_ring
    _ = 2 * ofFraction (1 / 2) * (E - F) := by rw [s, i]; constructive_ring
    _ = E - F := by rw [two_half]; constructive_ring

/-- μ·(e^(u₀) − e^(−u₀)) = e^(u₀) + e^(−u₀). Familiar form: tanh u₀ = 1/μ = √Ω_Λ, so u₀ is the textbook's. -/
theorem start_ratio : mu * (exp (-start) - exp start) = exp (-start) + exp start := by
  calc mu * (exp (-start) - exp start)
      = exp (-start) + exp start + ((mu - 1) * exp (-start) - (1 + mu) * exp start) := by constructive_ring
    _ = exp (-start) + exp start := by rw [start_balance]; constructive_ring

/-- The start is before the matter era, and so before now. -/
theorem start_before_era : start ≤ matterStart := by
  have up : growth start < growth matterStart := by
    rw [growth_start, growth_at_start]; exact lt_of_fractions (p := 0) (by decide +kernel)
  exact le_iff_not_lt.mpr fun k => le_iff_not_lt.mp (growth_le (le_of_lt k)) up

/-- **There is only one such time**: wherever the curve is 0 is the start. -/
theorem start_unique {t : R} (h : growth t = 0) : t = start :=
  le_antisymm (le_iff_not_lt.mpr fun k => ConstructiveOrderedField.lt_irrefl (0 : R) (by
      have g := growth_rises k; rwa [growth_start, h] at g))
    (le_iff_not_lt.mpr fun k => ConstructiveOrderedField.lt_irrefl (0 : R) (by
      have g := growth_rises k; rwa [growth_start, h] at g))

/-- The start is before now, so e^(u₀) − e^(−u₀) is above 0 and `growth_from_start` may be divided by it. -/
theorem start_gap_pos : 0 < exp (-start) - exp start := by
  have early : start < 0 := lt_of_growth_lt (by rw [growth_start, growth_now]; exact zero_lt_one)
  exact lt_iff_sub_pos.mp (exp_lt_exp (lt_trans early (lt_of_eq_add (a := 0) (c := -start) (by constructive_ring)
    (lt_of_lt_of_le (lt_iff_sub_pos.mp early) (le_of_eq (by constructive_ring))))))

/-- The scale factor is 0 at the start. -/
theorem scale_start : scale start = 0 := by
  refine le_antisymm (le_of_cube_le (le_refl 0) ?_) (scale_nonneg _)
  rw [scale_cube, growth_start]; exact le_of_eq (by constructive_ring)

/-- And only there. -/
theorem scale_start_unique {t : R} (h : scale t = 0) : t = start := by
  have c := scale_cube t
  rw [h] at c
  have sq : growth t * growth t ≤ 0 * 0 := by rw [← c]; exact le_of_eq (by constructive_ring)
  obtain ⟨up, down⟩ := Slope.within_of_mul_self_le (le_refl (0 : R)) sq
  exact start_unique (le_antisymm up (le_trans (le_of_eq (by constructive_ring)) down))

/-- **The scale factor grows at every time from the start on.** -/
theorem scale_rises_from_start {t t' : R} (h0 : start ≤ t) (h : t < t') : scale t < scale t' :=
  scale_rises (by rw [← growth_start]; exact growth_le h0) h

/-- **And it is above 0 at every time after the start.** -/
theorem scale_pos {t : R} (h : start < t) : 0 < scale t := by
  have k := scale_rises_from_start (le_refl start) h
  rwa [scale_start] at k

/-! ## K1 on the constructive reals -/

/-- The universe with this curve: nearby galaxies recede at H times their distance, and an event at time t is seen slowed
by the factor the universe has grown since, 1/a(t). Only K1 is claimed from it; the other pieces (the heat radiation, the
ripples, the angles) are left at zero or even. -/
def cosmos : Cosmos constructiveRealScalars :=
  { scale := scale, now := 0,
    recession := fun d => rate * d,
    stretch := fun t h => reciprocal (scale t) h * scale 0,
    occupancyT := fun _ _ _ _ => (0 : R),
    Dir := Unit, afterglowTemp := fun _ => (1 : R),
    contrast := fun _ => (0 : R), matterStart := (0 : R), matterEnd := (0 : R),
    angleExcess := fun _ => (0 : R) }

theorem grows : cosmos.growsAt rate := by
  -- a share of at most 1 is enough: ε itself, or a half
  have cap : ∀ ε : R, 0 < ε → ∃ η, 0 < η ∧ η ≤ 1 ∧ η ≤ ε := by
    intro ε hε
    have h : (ofFraction (1 / 2) : R) < 1 := lt_iff_sub_pos.mpr (by
      have : (0 : R) < ofFraction (1 / 2) := lt_of_fractions (by decide +kernel)
      rwa [show 1 - ofFraction (1 / 2) = ofFraction (1 / 2) from by rw [← two_half]; constructive_ring])
    cases lt_or_lt h ε with
    | inl k => exact ⟨_, lt_of_fractions (p := 0) (by decide +kernel), le_of_lt h, le_of_lt k⟩
    | inr k => exact ⟨ε, hε, le_of_lt k, le_refl ε⟩
  intro (ε : R) hε
  obtain ⟨η, hη, η1, ηε⟩ := cap ε hε
  have c : 21 * ofFraction (1 / 21) = 1 := by
    refine eq_of (x := SettlingRun.mul (SettlingRun.const 21) (SettlingRun.const (1 / 21))) (y := SettlingRun.const 1) fun _ => ?_
    show (21 : Fraction) * (1 / 21) = 1; decide +kernel
  refine ⟨ofFraction (1 / 21) * η, mul_pos (lt_of_fractions (p := 0) (by decide +kernel)) hη, fun (e : R) (he : 0 < e) heδ => ?_⟩
  have small : 21 * e ≤ η := by
    have : 21 * e ≤ 21 * (ofFraction (1 / 21) * η) := le_of_lt ((mul_lt_mul_left (natCast_pos 20)).mpr heδ)
    rwa [show 21 * (ofFraction (1 / 21) * η) = 21 * ofFraction (1 / 21) * η by constructive_ring, c, Semiring.one_mul] at this
  have e0 := le_of_lt he
  have ne : -e ≤ e := le_of_eq_add (c := 2 * e) (by constructive_ring) (mul_nonneg (num% 2) e0)
  obtain ⟨a1, a2⟩ := near_rate he η1 small (le_refl e) ne
  obtain ⟨b1, b2⟩ := near_rate he η1 small ne (le_refl (-e))
  have room : 0 ≤ (ε - η) * (rate * e) := mul_nonneg (le_iff_sub_nonneg.mp ηε) (mul_nonneg (le_of_lt rate_pos) e0)
  have fwd : (0 : R) + e = e := by constructive_ring
  have bwd : (0 : R) - e = -e := by constructive_ring
  show ((scale (0 + e) - scale 0) - rate * scale 0 * e ≤ ε * rate * scale 0 * e ∧
      rate * scale 0 * e - (scale (0 + e) - scale 0) ≤ ε * rate * scale 0 * e) ∧
    ((scale 0 - scale (0 - e)) - rate * scale 0 * e ≤ ε * rate * scale 0 * e ∧
      rate * scale 0 * e - (scale 0 - scale (0 - e)) ≤ ε * rate * scale 0 * e)
  rw [fwd, bwd, scale_now]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_of_eq_add (by constructive_ring) (add_nonneg (le_iff_sub_nonneg.mp a1) room)
  · exact le_of_eq_add (by constructive_ring) (add_nonneg (le_iff_sub_nonneg.mp a2) room)
  · exact le_of_eq_add (by constructive_ring) (add_nonneg (le_iff_sub_nonneg.mp b2) room)
  · exact le_of_eq_add (by constructive_ring) (add_nonneg (le_iff_sub_nonneg.mp b1) room)

/-- **K1 without choice**: the scale factor grows now at the rate H at which nearby galaxies recede, and earlier events
are seen slowed by the factor the universe has grown since. -/
theorem k1 : Goals.K1 cosmos := by
  refine ⟨show 0 < scale 0 by rw [scale_now]; exact zero_lt_one, ⟨rate, rate_pos, grows, ?_⟩, ?_⟩
  · intro (ε : R) hε
    refine ⟨(1 : R), zero_lt_one, fun (d : R) hd _ => Near.of_eq rfl ?_⟩
    exact mul_nonneg (mul_nonneg (le_of_lt hε) (le_of_lt rate_pos)) (le_of_lt hd)
  · intro (t : R) h _ _
    refine NearPart.of_eq ?_ (mul_nonneg (num% 2) (scale_nonneg 0))
    show reciprocal (scale t) h * scale 0 * scale t = scale 0
    rw [show reciprocal (scale t) h * scale 0 * scale t = scale t * reciprocal (scale t) h * scale 0 by constructive_ring,
      show scale t * reciprocal (scale t) h = 1 from mul_recip _ h, Semiring.one_mul]

end RealityCheck.Expansion
