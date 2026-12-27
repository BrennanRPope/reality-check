import RealityCheck.ConstructiveFunctions
import RealityCheck.Goals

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

Known physics and known mathematics; what this file adds is that no step chooses. Core Lean only.
-/

namespace RealityCheck.Expansion

open Lean.Grind Constructive ConstructiveOrderedField ConstructiveReal

local notation "R" => ConstructiveReal

/-! ## Two order facts used throughout -/

/-- a ≤ b, from b − a written as something not below 0. -/
theorem le_of_eq_add {a b c : R} (e : b = a + c) (h : 0 ≤ c) : a ≤ b := by
  have := add_le_add (le_refl a) h
  rw [show a + 0 = a by constructive_ring] at this; rwa [e]

theorem mul_le_mul_right {a b c : R} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  have := mul_nonneg (le_iff_sub_nonneg.mp h) hc
  exact le_of_eq_add (c := (b - a) * c) (by constructive_ring) this

theorem of_fractions {p q : Fraction} (h : p ≤ q) : ofFraction p ≤ ofFraction q := mk_le_mk ⟨0, fun _ _ => h⟩
theorem lt_of_fractions {p q : Fraction} (h : p < q) : ofFraction p < ofFraction q := ⟨q - p, OrderedFieldFacts.sub_pos_of_lt h,
  0, fun _ _ => by show p + (q - p) ≤ q; constructive_linarith⟩
theorem num_nonneg (n : Nat) : (0 : R) ≤ ofFraction n := of_fractions OrderedFieldFacts.natCast_nonneg

/-- `num% n`: the numeral n is not below 0. -/
local macro "num% " n:num : term => `(show (0 : ConstructiveReal) ≤ $n from num_nonneg $n)

/-- A square's root is at most another's when the squares are in order. -/
theorem le_of_sq_le {a b : R} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  refine le_iff_not_lt.mpr fun k => ?_
  have hp := lt_of_le_of_lt hb k
  exact le_iff_not_lt.mp h (lt_of_le_of_lt (mul_le_mul_right hb (le_of_lt k)) ((mul_lt_mul_left hp).mpr k))

/-- The same for cubes. -/
theorem le_of_cube_le {a b : R} (hb : 0 ≤ b) (h : a * a * a ≤ b * b * b) : a ≤ b := by
  refine le_iff_not_lt.mpr fun k => ?_
  have hp := lt_of_le_of_lt hb k
  have s : b * b ≤ a * a := le_of_lt (lt_of_le_of_lt (mul_le_mul_right hb (le_of_lt k)) ((mul_lt_mul_left hp).mpr k))
  exact le_iff_not_lt.mp h (lt_of_le_of_lt (mul_le_mul_right hb s) ((mul_lt_mul_left (mul_pos hp hp)).mpr k))

/-! ## The curve -/

/-- μ = coth u₀ = 1/√Ω_Λ, the positive root of 1000/685 = 200/137 (Ω_Λ = 0.685). -/
def mu : R := root 1 (ofFraction (200 / 137))

theorem mu_sq : mu * mu = ofFraction (200 / 137) := by
  have h : (0 : R) ≤ ofFraction (200 / 137) := of_fractions (by decide +kernel)
  have := root_pow 1 h
  rwa [show root 1 (ofFraction (200 / 137)) ^ (1 + 1) = mu * mu by
    show 1 * mu * mu = _; constructive_ring] at this

theorem mu_nonneg : 0 ≤ mu := root_nonneg _ _
theorem one_le_mu : 1 ≤ mu := by
  refine le_of_sq_le mu_nonneg ?_
  rw [mu_sq]; exact of_fractions (p := 1 * 1) (by decide +kernel)
theorem mu_le_two : mu ≤ 2 := by
  refine le_of_sq_le (num_nonneg 2) ?_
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

theorem sq_le {x y : R} (h : x ≤ y) (h' : -y ≤ x) : x * x ≤ y * y :=
  le_of_eq_add (c := (y - x) * (x - -y)) (by constructive_ring)
    (mul_nonneg (le_iff_sub_nonneg.mp h) (le_iff_sub_nonneg.mp h'))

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
      sq_le g1 (le_trans (le_iff_sub_nonneg.mpr (by
        rw [show 0 - -(1 + mu * t + mu * (e * e)) = 1 + mu * t - mu * (e * e) + 2 * (mu * (e * e)) by constructive_ring]
        exact add_nonneg v0 (mul_nonneg (num% 2) mee))) g0)
    refine le_trans sq1 ?_
    have x : (t + e * e) * (t + e * e) ≤ (2 * e) * (2 * e) := by
      have c := mul_nonneg e0 (le_iff_sub_nonneg.mp he1)
      refine sq_le (le_iff_sub_nonneg.mpr ?_) (le_iff_sub_nonneg.mpr ?_)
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
      sq_le g2 (le_trans (le_iff_sub_nonneg.mpr (by
        rw [show 0 - -growth t = growth t by constructive_ring]; exact g0)) v0)
    refine le_trans ?_ sq1
    have Hm : 0 ≤ mu - rate := by
      have := mul_nonneg (show (0 : R) ≤ ofFraction (1 / 3) from of_fractions (by decide +kernel)) m0
      rwa [show ofFraction (1 / 3) * mu = 3 * ofFraction (1 / 3) * mu - ofFraction (1 / 3) * (2 * mu) by constructive_ring,
        three_third, Semiring.one_mul] at this
    -- |t − εe| ≤ 2e
    have x : (t - ε * e) * (t - ε * e) ≤ (2 * e) * (2 * e) := by
      have a := mul_nonneg hε0 e0; have b := mul_nonneg ε1 e0
      refine sq_le (le_iff_sub_nonneg.mpr ?_) (le_iff_sub_nonneg.mpr ?_)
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

theorem share_pos {q : Fraction} (h : 0 < q) : 0 < ofFraction q := lt_of_fractions h

theorem grows : cosmos.growsAt rate := by
  -- a share of at most 1 is enough: ε itself, or a half
  have cap : ∀ ε : R, 0 < ε → ∃ η, 0 < η ∧ η ≤ 1 ∧ η ≤ ε := by
    intro ε hε
    have h : (ofFraction (1 / 2) : R) < 1 := lt_iff_sub_pos.mpr (by
      have := share_pos (q := 1 / 2) (by decide +kernel)
      rwa [show 1 - ofFraction (1 / 2) = ofFraction (1 / 2) from by rw [← two_half]; constructive_ring])
    cases lt_or_lt h ε with
    | inl k => exact ⟨_, share_pos (by decide +kernel), le_of_lt h, le_of_lt k⟩
    | inr k => exact ⟨ε, hε, le_of_lt k, le_refl ε⟩
  intro (ε : R) hε
  obtain ⟨η, hη, η1, ηε⟩ := cap ε hε
  have c : 21 * ofFraction (1 / 21) = 1 := by
    refine eq_of (x := SettlingRun.mul (SettlingRun.const 21) (SettlingRun.const (1 / 21))) (y := SettlingRun.const 1) fun _ => ?_
    show (21 : Fraction) * (1 / 21) = 1; decide +kernel
  refine ⟨ofFraction (1 / 21) * η, mul_pos (share_pos (by decide +kernel)) hη, fun (e : R) (he : 0 < e) heδ => ?_⟩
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
