import RealityCheck.SeriesProduct

/-!
# Heat radiation: one photon more is a factor of e^(ν/T)

Planck's spectrum says how many photons each mode of a hot, dark box holds on average: n = 1/(eˣ − 1), where x = hν/(k_B·T)
is the photon's energy against the heat, written ν/T here with the units taken in. The picture: multiply n by eˣ and you get
one more, n·eˣ = n + 1 (`occupancy_add_one`). Everything asked of a blackbody follows from that and from the exponential
turning sums into products (`ConstructiveReal.exp_add`):

- it is above zero, and falls as the frequency goes up, since eˣ rises (`photons_pos`, `photons_falls`);
- (n + 1)/n multiplies when frequencies add (`photons_steps`), which is how the exponential shows in measured numbers;
- only the frequency against the temperature matters (`photons_scale`).

**What is put in by hand:** Planck's formula itself. That heat in a box spreads itself this way is not derived here.

Known physics (Planck 1900). It hands over no model and meets no target. On the constructive reals; core Lean only, no
choice. The calculus layer's `Planck` says the same with Mathlib's exponential.
-/

namespace RealityCheck.HeatRadiation

open Lean.Grind Constructive ConstructiveOrderedField ConstructiveReal

local notation "R" => ConstructiveReal

/-- Photons per mode at x = ν/T above zero: one over eˣ − 1. Familiar name: the Bose–Einstein occupation number, or Planck's
spectrum per mode. -/
def occupancy (x : R) (hx : 0 < x) : R := ConstructiveOrderedField.recip (exp x - 1) (lt_iff_sub_pos.mp (one_lt_exp hx))

theorem occupancy_pos (x : R) (hx : 0 < x) : 0 < occupancy x hx := recip_pos _ _

theorem mul_occupancy (x : R) (hx : 0 < x) : (exp x - 1) * occupancy x hx = 1 := mul_recip _ _

/-- **One photon more is a factor of eˣ**: n + 1 = n·eˣ. -/
theorem occupancy_add_one (x : R) (hx : 0 < x) : occupancy x hx + 1 = occupancy x hx * exp x := by
  calc occupancy x hx + 1 = occupancy x hx + (exp x - 1) * occupancy x hx := by rw [mul_occupancy]
    _ = occupancy x hx * exp x := by constructive_ring

theorem occupancy_congr {x y : R} (h : x = y) (hx : 0 < x) (hy : 0 < y) : occupancy x hx = occupancy y hy := by
  subst h; rfl

/-- Two occupancies part by their product times what the exponential gains, so the one further out is no larger. -/
theorem occupancy_falls {x y : R} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y) : occupancy y hy ≤ occupancy x hx := by
  have ex := mul_occupancy x hx; have ey := mul_occupancy y hy
  refine Slope.le_of_eq_add ?_ (mul_nonneg (mul_nonneg (le_of_lt (occupancy_pos x hx)) (le_of_lt (occupancy_pos y hy)))
    (le_iff_sub_nonneg.mp (exp_le_exp h)))
  calc occupancy x hx = occupancy x hx * ((exp y - 1) * occupancy y hy) := by rw [ey]; constructive_ring
    _ = occupancy y hy * ((exp x - 1) * occupancy x hx) + occupancy x hx * occupancy y hy * (exp y - exp x) := by
      constructive_ring
    _ = occupancy y hy + occupancy x hx * occupancy y hy * (exp y - exp x) := by rw [ex]; constructive_ring

/-- (n + 1)/n multiplies when the x's add, said without dividing. -/
theorem occupancy_steps {x y z : R} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : z = x + y) :
    occupancy y hy * occupancy x hx * (occupancy z hz + 1)
      = occupancy z hz * (occupancy y hy + 1) * (occupancy x hx + 1) := by
  have e : exp z = exp x * exp y := by rw [h, exp_add]
  rw [occupancy_add_one z hz, occupancy_add_one y hy, occupancy_add_one x hx, e]; constructive_ring

/-! ## By temperature and frequency -/

/-- Photons per mode at temperature T and frequency ν, both above zero, with ν in units of k_B·T's: Planck's 1/(e^(ν/T) − 1). -/
def photons (T ν : R) (hT : 0 < T) (hν : 0 < ν) : R :=
  occupancy (ν * ConstructiveOrderedField.recip T hT) (mul_pos hν (recip_pos T hT))

theorem photons_pos (T ν : R) (hT : 0 < T) (hν : 0 < ν) : 0 < photons T ν hT hν := occupancy_pos _ _

/-- Fewer photons per mode at higher frequency. -/
theorem photons_falls (T ν ν' : R) (hT : 0 < T) (hν : 0 < ν) (hν' : 0 < ν') (h : ν ≤ ν') :
    photons T ν' hT hν' ≤ photons T ν hT hν :=
  occupancy_falls _ _ (Slope.le_of_eq_add (c := (ν' - ν) * ConstructiveOrderedField.recip T hT) (by constructive_ring)
    (mul_nonneg (le_iff_sub_nonneg.mp h) (le_of_lt (recip_pos T hT))))

/-- **The exponential, as it shows in measured numbers**: (n + 1)/n at the sum of two frequencies is the product of the two. -/
theorem photons_steps (T ν₀ ν : R) (hT : 0 < T) (h₀ : 0 < ν₀) (hν : 0 < ν) (h : 0 < ν + ν₀) :
    photons T ν₀ hT h₀ * photons T ν hT hν * (photons T (ν + ν₀) hT h + 1)
      = photons T (ν + ν₀) hT h * (photons T ν₀ hT h₀ + 1) * (photons T ν hT hν + 1) :=
  occupancy_steps _ _ _ (by constructive_ring)

/-- Only the frequency against the temperature matters: stretch both by l and nothing changes. -/
theorem photons_scale (l T ν : R) (hT : 0 < T) (hν : 0 < ν) (hT' : 0 < l * T) (hν' : 0 < l * ν) :
    photons (l * T) (l * ν) hT' hν' = photons T ν hT hν := by
  refine occupancy_congr ?_ _ _
  have e := mul_recip T hT; have e' := mul_recip (l * T) hT'
  generalize ConstructiveOrderedField.recip T hT = r at *
  generalize ConstructiveOrderedField.recip (l * T) hT' = s at *
  calc l * ν * s = l * ν * s * (T * r) := by rw [e]; constructive_ring
    _ = ν * r * (l * T * s) := by constructive_ring
    _ = ν * r := by rw [e']; constructive_ring

end RealityCheck.HeatRadiation
