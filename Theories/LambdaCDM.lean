import RealityCheck.Basic
import RealityCheck.Provers
import RealityCheck.Expansion
import RealityCheck.MatterEra
import RealityCheck.HeatRadiation
import RealityCheckCalculus.Planck
import RealityCheckCalculus.Growth
import RealityCheckCalculus.Lift
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# ΛCDM, the standard model of cosmology: a first-pass answer sheet

General relativity applied to an even, expanding universe filled with ordinary matter, light, cold dark matter and
a cosmological constant, starting hot and nearly smooth, with six numbers fitted to the sky. Sources: Planck
Collaboration, 2018 results VI (2020); Peebles, Principles of Physical Cosmology (1993); Dodelson, Modern
Cosmology (2003); Weinberg, Cosmology (2008).

A first pass, written Dec 5, 2026. Corrections welcome.
This sheet proves four targets in Lean; one counts as met, and the others have pieces written in. Since Dec 7, 2026
its numbers are Mathlib's reals (the run reads only its predicted numbers, `Model.runPart`), so its scale factor is
ΛCDM's own for matter and the cosmological constant, `a ∝ sinh^(2/3)`. It proves: the expansion now at the rate
galaxies recede (K1), with Mathlib's derivatives; Planck's spectrum (K3), with Mathlib's exponential; the growth of
ripples in step with the scale factor from redshift 99 to 3 (K5), with the matter era's growing mode (the
cosmological constant's small correction to the ripple left out); and the afterglow's temperature at redshift 0.89
(K7), worked out in Lean as today's temperature times 1 + z from declared inputs (that formula is the model's own
result for light in an expanding universe, written in and not derived in Lean). ΛCDM is a model built on two other
theories, so most of what it leans on is marked unproven here (taken as given from general relativity or the
Standard Model), and its own six numbers are forced fits. What it derives itself, the expansion history, the
afterglow and the light elements, is worked out with differential equations and simulations, not in Lean, so those
are marked checked. Dark matter and the cosmological constant are named but not explained.

Domain: cosmology. It claims the universe as a whole and leans on general relativity and the Standard Model
for everything else, so the other targets are outside its domain.
-/

namespace Theories

open RealityCheck Constructive

namespace LCDM

/-- The measured constants K7's number is worked out from. Neither is a measurement of the afterglow's
temperature at an earlier time: one is its temperature today, the other is the redshift of the galaxy where the
gas sits, which the target gives as data. -/
def inputs : List Input := [
  { name := "T0", quantity := "T_CMB_today", num := 272548, den := 100, unit := "mK", sigmaNum := 57,
    source := "The afterglow's temperature today, 2.72548 ± 0.00057 K (COBE FIRAS and others; Fixsen 2009)" },
  { name := "z", quantity := "z_PKS1830_absorber", num := 89, den := 100,
    source := "Redshift of the galaxy in front of PKS 1830−211, 0.89 as Muller et al. (2013) give it" } ]

/-- The universe in the matter era, between the time radiation stops mattering and the time the cosmological
constant starts to, with time read as conformal time `η` (`a = 1` at `η = 1`, today). There ΛCDM's expansion is
matter's alone (Einstein and de Sitter 1932): `a(η) = η²`, which `scale_from_friedmann` checks
against Friedmann's equation, and a ripple grows in step with it, `δ = δ₀·a`, which
`contrast_from_growth` checks against the growth equation. The era is taken from `η = 1/10`
to `η = 1/2`, so `a` from 1/100 to 1/4 (redshift 99 to 3), where radiation (about 3% of matter at the start) and
the cosmological constant (about 3% at the end) are left out. `δ₀ = 10⁻⁵`, the ripples' size, is one of the model's
fitted numbers.

This kit is on the library's fractions and is no longer the sheet's own model (that is `model`, on the reals, below); the
combined Standard Model and gravity sheet, whose numbers are those fractions, hands it over for K5. Only K5 is
claimed from it. The scale factor is matter's alone at every time, so it is not ΛCDM's today, when the
cosmological constant dominates, and K1 and K2 are not claimed from it. The occupancy is left at 0 and the
afterglow at one even temperature, 2.725 K, so K3 is not claimed from it either. -/
def matterEra : Cosmos fractionScalars :=
  { scale := fun η => η * η, now := 1,
    recession := fun d => 2 * d,
    stretch := fun t _ => 1 / (t * t),
    occupancyT := fun _ _ _ _ => 0,
    Dir := Unit, afterglowTemp := fun _ => 2725 / 1000,
    contrast := fun η => η * η / 100000,
    matterStart := 1 / 10, matterEnd := 1 / 2,
    angleExcess := fun _ => 0 }

/-- The one number this sheet predicts: K7's, in millikelvin. -/
def predictLCDM : String → Option Int := fun k => if k = "K7" then some 5151 else none

/-- The matter era alone, on the library's fractions. The combined Standard Model and gravity sheet hands this over
(its numbers are those fractions); this sheet's own model, below, is on the reals. -/
def matterModel : Model := { cosmos := some matterEra, predict := predictLCDM }

/-- The sheet's scale factor solves Friedmann's equation for matter alone, at every fraction: its slope squared is four
times its height. -/
theorem scale_from_friedmann (q : Fraction) : MatterEra.SolvesFriedmann (α := Fraction) matterEra.scale q :=
  MatterEra.friedmann q

/-- The sheet's ripple solves the growth equation in the sheet's own universe, at every fraction but 0. -/
theorem contrast_from_growth (q : Fraction) (hq : q ≠ 0) :
    MatterEra.GrowsAt (α := Fraction) matterEra.scale matterEra.contrast q :=
  MatterEra.growing_mode (c := (100000 : Fraction)⁻¹)
    (fun (y : Fraction) => (OrderedFieldFacts.div_def (y * y) 100000 : y * y / 100000 = y * y * (100000 : Fraction)⁻¹))
    (apart_iff_ne.mpr hq)

/-! Both equations say something. At η = 1/2 the universe is a quarter of its size today and is 1 steep, and 1² = 4 × 1/4. A
universe whose size grows as η, as it does while radiation rules, is refused by both, here at time 1, with the same ripple. -/

example : 2 * (1 / 2 : Fraction) = 1 ∧ (1 : Fraction) * 1 = 4 * (1 / 2 * (1 / 2)) := by decide +kernel
example : ¬ MatterEra.SolvesFriedmann (fun y : Fraction => 1 * y) 1 := by
  intro ⟨s, h, e⟩
  obtain rfl := h.unique (Slope.hasSlope_line 1 1)
  exact absurd e (by decide +kernel)
example : ¬ MatterEra.GrowsAt (fun y : Fraction => 1 * y) (fun y => y * y) 1 := by
  intro ⟨a', H, d, dd, ha, hd, hb, e, growth⟩
  obtain rfl := ha.unique (Slope.hasSlope_line 1 1)
  obtain rfl := hd.unique (Slope.hasSlope_square 1)
  obtain rfl := hb.unique (Slope.bends_square 1)
  have eH : H = 1 := by
    calc H = 1 * 1 * H := by constructive_ring
      _ = 1 := e
  subst eH
  exact absurd growth (by decide +kernel)

/-- K5 for the matter era alone: from redshift 99 to 3 the ripple keeps growing, in step with the scale factor. -/
theorem k5_matter : Statement .K5 matterModel := by
  refine (Agreement.K5_iff (α := Fraction) matterEra).mpr ?_
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro (t : Fraction) (t' : Fraction) h1 h2 _
    have h1' : (1 / 10 : Fraction) ≤ t := h1
    have h2' : t < t' := h2
    have h0 : (0 : Fraction) < 1 / 10 := by decide +kernel
    have ht : (0 : Fraction) ≤ t := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_lt_of_le h0 h1')
    have h := OrderedFieldFacts.mul_lt_mul_of_pos_right (OrderedFieldFacts.mul_self_lt_mul_self ht h2')
      (show (0 : Fraction) < (100000 : Fraction)⁻¹ by decide +kernel)
    rw [← OrderedFieldFacts.div_def, ← OrderedFieldFacts.div_def] at h
    exact h
  · intro (t : Fraction) h1 _
    refine Near.of_eq ?_ ?_
    · show t * t / 100000 * (1 / 10 * (1 / 10)) = 1 / 10 * (1 / 10) / 100000 * (t * t)
      constructive_field
    · show (0 : Fraction) ≤ 1 / 10 * (1 / 10) / 100000 * (t * t) / 10
      have := OrderedFieldFacts.mul_self_nonneg t
      constructive_arith

open Formula in
/-- T₀·(1 + z), in millikelvin: radiation in an expanding universe cools in step with the stretch of its
wavelengths. -/
def earlierTemp : Formula := .mul (.input "T0") (.add (.nat 1) (.input "z"))


theorem k7_value :
    ∃ x : Fraction, Formula.Eval (inputEnv fractionScalars inputs) earlierTemp x ∧ InRange (sc := fractionScalars) "K7" x := by
  refine ⟨_, .mul (.input rfl) (.add .nat (.input rfl)), ?_⟩
  exact InRange.of (4880, 5280) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))

/-! ### The sheet's model, on the reals

With matter and the cosmological constant (radiation left out, as it is after redshift a few thousand) and space
flat, Friedmann's equation has the solution `a(t) ∝ sinh^(2/3)(3√Ω_Λ·H₀t/2)` (Peebles 1993, §13). Time is read
here in units of `2/(3√Ω_Λ·H₀)`, about 11.6 billion years, so `a(u) = (sinh u / sinh u₀)^(2/3)`, with `a = 1`
now. Now is the time `u₀` at which the rate is today's: `tanh u₀ = √Ω_Λ`, so `u₀ = ½·ln((1 + √Ω_Λ)/(1 − √Ω_Λ))`,
with Ω_Λ = 0.685, one of the model's fitted numbers (Planck 2018: 0.6847 ± 0.0073). That `a` solves Friedmann's
equation is general relativity's result, taken as given here and not checked in Lean. -/

/-- √Ω_Λ. -/
noncomputable def lam : ℝ := Real.sqrt (685 / 1000)

/-- Now, in the sheet's unit of time. -/
noncomputable def u0 : ℝ := Real.log ((1 + lam) / (1 - lam)) / 2

/-- The scale factor, 1 now. -/
noncomputable def scaleR (u : ℝ) : ℝ := (Real.sinh u / Real.sinh u0) ^ (2 / 3 : ℝ)

/-- The rate of expansion now, `ȧ/a` at `u₀`: `(2/3)·coth u₀`, in the sheet's unit. -/
noncomputable def H0 : ℝ := 2 / 3 * Real.cosh u0 / Real.sinh u0

/-- The afterglow's temperature today, in kelvin: the declared input `T0`. -/
noncomputable def T0K : ℝ := 272548 / 100000

theorem lam_pos : 0 < lam := Real.sqrt_pos.mpr (by norm_num)
theorem lam_lt_one : lam < 1 := by
  unfold lam; rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem u0_pos : 0 < u0 := by
  unfold u0
  have h1 : 0 < 1 - lam := by linarith [lam_lt_one]
  have h2 : 1 < (1 + lam) / (1 - lam) := by rw [one_lt_div h1]; linarith [lam_pos]
  have := Real.log_pos h2
  positivity

theorem sinh_u0_pos : 0 < Real.sinh u0 := Real.sinh_pos_iff.mpr u0_pos

theorem H0_pos : 0 < H0 := by
  unfold H0; have := sinh_u0_pos; have := Real.cosh_pos u0; positivity

theorem scaleR_now : scaleR u0 = 1 := by
  unfold scaleR; rw [div_self sinh_u0_pos.ne', Real.one_rpow]

theorem scaleR_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ scaleR u := by
  unfold scaleR
  exact Real.rpow_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr hu) sinh_u0_pos.le) _

theorem scaleR_pos {u : ℝ} (hu : 0 < u) : 0 < scaleR u := by
  unfold scaleR
  exact Real.rpow_pos_of_pos (div_pos (Real.sinh_pos_iff.mpr hu) sinh_u0_pos) _

/-- The scale factor grows with time (after the start). -/
theorem scaleR_lt {u v : ℝ} (hu : 0 ≤ u) (h : u < v) : scaleR u < scaleR v := by
  unfold scaleR
  apply Real.rpow_lt_rpow (div_nonneg (Real.sinh_nonneg_iff.mpr hu) sinh_u0_pos.le) _ (by norm_num)
  exact div_lt_div_of_pos_right (Real.sinh_lt_sinh.mpr h) sinh_u0_pos

/-- Its rate now is `H₀`: the derivative of `a` at `u₀` is `H₀·a(u₀)`, worked out with Mathlib's derivatives. -/
theorem scaleR_hasDerivAt : HasDerivAt scaleR (H0 * scaleR u0) u0 := by
  have hf : HasDerivAt (fun u => Real.sinh u / Real.sinh u0) (Real.cosh u0 / Real.sinh u0) u0 :=
    (Real.hasDerivAt_sinh u0).div_const _
  have hne : Real.sinh u0 / Real.sinh u0 ≠ 0 := by rw [div_self sinh_u0_pos.ne']; norm_num
  have := hf.rpow_const (p := 2 / 3) (Or.inl hne)
  rw [div_self sinh_u0_pos.ne', Real.one_rpow, mul_one] at this
  rw [scaleR_now, mul_one]
  show HasDerivAt (fun y => (Real.sinh y / Real.sinh u0) ^ (2 / 3 : ℝ)) H0 u0
  unfold H0
  convert this using 1
  ring

/-- The universe from the matter era to now. Recession speeds are `H₀·d` (exactly so in an even, expanding
universe, for distances measured today); the slowing of a distant event is `a(now)/a(t)`; the heat radiation is
Planck's occupancy `1/(e^(ν/T) − 1)` with frequencies in units of `k_B·(1 K)/h` and temperatures in kelvin; the
afterglow is today's 2.72548 K in one direction and one part in 10⁵ warmer in another, the size of the model's
fitted starting ripples (its unevenness in full needs those ripples carried to the last scattering, not done here);
a small ripple's contrast is `10⁻⁵·a`, the matter era's growing mode; the matter era runs from `a = 1/100` to
`a = 1/4` (redshift 99 to 3), the times where `sinh u` is `sinh u₀/1000` and `sinh u₀/8`; space is flat, the
model's assumption. -/
noncomputable def cosmosR : Cosmos realScalars :=
  { scale := scaleR, now := u0,
    recession := fun d => H0 * d,
    stretch := fun t _ => scaleR u0 / scaleR t,
    occupancyT := fun T ν _ _ => Planck.occupancy (1 / T) ν,
    Dir := Bool, afterglowTemp := fun d => if d then T0K * (1 + 1 / 100000) else T0K,
    contrast := fun t => scaleR t / 100000,
    matterStart := Real.arsinh (Real.sinh u0 / 1000), matterEnd := Real.arsinh (Real.sinh u0 / 8),
    angleExcess := fun _ => 0 }

/-- What the run computes with (`Model.runPart`). -/
def runModel : Model := { predict := predictLCDM }

/-- The sheet's model: the universe on the reals, and the one predicted number. -/
@[implemented_by runModel]
noncomputable def model : Model := { sc := realScalars, cosmos := some cosmosR, predict := predictLCDM }

/-- The run uses the model's own predicted numbers. -/
theorem model_runs : model.runPart = runModel := rfl

/-- K1: the scale factor grows now at the rate `H₀` at which nearby galaxies recede, and an event from when the
universe was up to 2.2 times smaller is seen slowed by the factor it has grown since. -/
theorem k1 : Statement .K1 model := by
  refine (Agreement.K1_iff (α := ℝ) cosmosR).mpr ?_
  refine ⟨show 0 < scaleR u0 by rw [scaleR_now]; norm_num, ⟨H0, H0_pos, ?_, ?_⟩, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := Growth.near_rate_of_hasDerivAt scaleR_hasDerivAt
      (mul_pos H0_pos (by rw [scaleR_now]; norm_num)) ε hε
    refine ⟨δ, hδ, fun e he heδ => ?_⟩
    obtain ⟨h1, h2⟩ := h e he heδ
    refine ⟨near_real.mpr ?_, near_real.mpr ?_⟩
    · show |scaleR (u0 + e) - scaleR u0 - H0 * scaleR u0 * e| ≤ ε * H0 * scaleR u0 * e
      calc _ = |scaleR (u0 + e) - scaleR u0 - H0 * scaleR u0 * e| := rfl
        _ ≤ ε * (H0 * scaleR u0) * e := h1
        _ = _ := by ring
    · show |scaleR u0 - scaleR (u0 - e) - H0 * scaleR u0 * e| ≤ ε * H0 * scaleR u0 * e
      calc _ ≤ ε * (H0 * scaleR u0) * e := h2
        _ = _ := by ring
  · intro ε hε
    refine ⟨1, one_pos, fun d hd _ => near_real.mpr ?_⟩
    show |H0 * d - H0 * d| ≤ ε * H0 * d
    rw [sub_self, abs_zero]; have := H0_pos; positivity
  · intro t ht _ _
    apply near_real.mpr
    have ht' : 0 < scaleR t := ht
    show |scaleR u0 / scaleR t * scaleR t - scaleR u0| ≤ 2 * scaleR u0 / 100
    rw [div_mul_cancel₀ _ ht'.ne', sub_self, abs_zero, scaleR_now]; norm_num

/-- K3: the heat radiation is Planck's at every temperature, and the afterglow is even to a part in 10³ but not
perfectly even. -/
theorem k3 : Statement .K3 model := by
  refine (Agreement.K3_iff (α := ℝ) cosmosR).mpr ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro (T : ℝ) (ν : ℝ) hT hν
    exact Planck.occupancy_pos (one_div_pos.mpr hT) hν
  · intro (T : ℝ) (ν : ℝ) (ν' : ℝ) hT hν _ h
    exact Planck.occupancy_antitone (one_div_pos.mpr hT) hν h
  · intro (T : ℝ) hT
    refine ⟨1, one_pos, fun (ν : ℝ) hν _ => ?_⟩
    exact Planck.one_add_inv_occupancy_add (one_div_pos.mpr hT) hν one_pos
  · intro (l : ℝ) (T : ℝ) (ν : ℝ) hT _ _ _ hl
    show Planck.occupancy (1 / (l * T)) (l * ν) = Planck.occupancy (1 / T) ν
    unfold Planck.occupancy
    congr 2
    field_simp
  · have hT : ∀ d : Bool, cosmosR.afterglowTemp d = (if d then T0K * (1 + 1 / 100000) else T0K) :=
      fun _ => rfl
    intro (d : Bool) (d' : Bool)
    rw [hT d, hT d']
    cases d <;> cases d' <;> (refine ⟨?_, near_real.mpr ?_⟩ <;> norm_num [cosmosR, T0K, abs_le])
  · refine ⟨true, false, ?_⟩
    show T0K * (1 + 1 / 100000) ≠ T0K
    norm_num [T0K]

/-- K5 on the reals: from redshift 99 to 3 the ripple keeps growing, in step with the scale factor. -/
theorem k5 : Statement .K5 model := by
  refine (Agreement.K5_iff (α := ℝ) cosmosR).mpr ?_
  have hs := sinh_u0_pos
  have hms : 0 < Real.arsinh (Real.sinh u0 / 1000) := Real.arsinh_pos_iff.mpr (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Real.arsinh (Real.sinh u0 / 1000) < Real.arsinh (Real.sinh u0 / 8)
    exact Real.arsinh_lt_arsinh.mpr (by linarith)
  · show (0 : ℝ) < scaleR (Real.arsinh (Real.sinh u0 / 1000)) / 100000
    have := scaleR_pos hms; positivity
  · exact scaleR_pos hms
  · intro (t : ℝ) (t' : ℝ) h1 h2 _
    show scaleR t / 100000 < scaleR t' / 100000
    have := scaleR_lt (le_trans hms.le h1) h2
    linarith
  · intro (t : ℝ) h1 _
    apply near_real.mpr
    have := scaleR_nonneg (le_trans hms.le h1)
    have := (scaleR_pos hms).le
    show |scaleR t / 100000 * scaleR (Real.arsinh (Real.sinh u0 / 1000)) -
        scaleR (Real.arsinh (Real.sinh u0 / 1000)) / 100000 * scaleR t| ≤
      scaleR (Real.arsinh (Real.sinh u0 / 1000)) / 100000 * scaleR t / 10
    rw [show scaleR t / 100000 * scaleR (Real.arsinh (Real.sinh u0 / 1000)) -
        scaleR (Real.arsinh (Real.sinh u0 / 1000)) / 100000 * scaleR t = 0 by ring, abs_zero]
    positivity

/-- At the start of the matter era the scale factor is 1/100 (redshift 99). -/
theorem scaleR_matterStart : scaleR (Real.arsinh (Real.sinh u0 / 1000)) = 1 / 100 := by
  unfold scaleR
  have h : Real.sinh (Real.arsinh (Real.sinh u0 / 1000)) / Real.sinh u0 = (1 / 10 : ℝ) ^ (3 : ℕ) := by
    rw [Real.sinh_arsinh, div_right_comm, div_self sinh_u0_pos.ne']; norm_num
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_two]

/-- K7's number, on the fractions. -/
def derivedQ : List (Derived fractionScalars inputs) := [
  { key := "K7", formula := earlierTemp, note := "T₀·(1 + z), in millikelvin", proof := Derived.atDeclared k7_value } ]

theorem k7_number : Statement .K7 model := NumGoal.of 5151 rfl (by decide)

/-! ### The sheet's model again, without choice

The same curve on the library's constructive reals (`RealityCheck/Expansion.lean`): read from now, the scale factor is the
cube root of g(t)² with g(t) = ((1 + μ)eᵗ + (1 − μ)e⁻ᵗ)/2 and μ = 1/√Ω_Λ. `scaleR_is_curve` checks that it is the curve
above. Planck's spectrum is on the same reals (`RealityCheck/HeatRadiation.lean`), so it carries K1, K3 and K7, and the
ripples too (K5): the scale factor grows through the whole matter era. -/

/-- tanh u₀ = √Ω_Λ, so coth u₀ is the exact curve's μ. -/
theorem lam_cosh_u0 : lam * Real.cosh u0 = Real.sinh u0 := by
  have h1 : 0 < 1 - lam := by linarith [lam_lt_one]
  have hE : Real.exp u0 * Real.exp u0 = (1 + lam) / (1 - lam) := by
    rw [← Real.exp_add, show u0 + u0 = Real.log ((1 + lam) / (1 - lam)) by unfold u0; ring,
      Real.exp_log (div_pos (by linarith [lam_pos]) h1)]
  rw [eq_div_iff h1.ne'] at hE
  have hF : Real.exp u0 * Real.exp (-u0) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.cosh_eq, Real.sinh_eq]
  refine mul_right_cancel₀ (Real.exp_pos u0).ne' ?_
  linear_combination (-1 / 2) * hE + ((1 + lam) / 2) * hF

/-- μ² = (1/√Ω_Λ)² = 200/137, the number the exact curve takes the root of. -/
theorem inv_lam_sq : (1 / lam) ^ 2 = 200 / 137 := by
  rw [div_pow, show lam ^ 2 = 685 / 1000 from Real.sq_sqrt (by norm_num)]; norm_num

/-- **The exact curve is this one.** From the start on, the cube of the scale factor at u₀ + t is g(t)², with
g(t) = ((1 + μ)eᵗ + (1 − μ)e⁻ᵗ)/2 and μ = 1/√Ω_Λ: what `RealityCheck/Expansion.lean` takes the cube root of. -/
theorem scaleR_is_curve {t : ℝ} (ht : -u0 ≤ t) :
    scaleR (u0 + t) ^ 3 = (((1 + 1 / lam) * Real.exp t + (1 - 1 / lam) * Real.exp (-t)) / 2) ^ 2 := by
  have hl := lam_pos
  have hc := Real.cosh_pos u0
  have h0 : 0 ≤ Real.sinh (u0 + t) / Real.sinh u0 :=
    div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) sinh_u0_pos.le
  have c : scaleR (u0 + t) ^ 3 = (Real.sinh (u0 + t) / Real.sinh u0) ^ 2 := by
    unfold scaleR
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.rpow_natCast _ 2]
    congr 1; norm_num
  rw [c]; congr 1
  rw [Real.sinh_add, ← lam_cosh_u0, Real.cosh_eq t, Real.sinh_eq t]
  field_simp
  ring

/-- The afterglow on the constructive reals, as in the sheet's model: today's 2.72548 K in one direction, and one part in 10⁵ warmer
in another. -/
def afterglow (warmer : Bool) : Fraction := if warmer then 272548 / 100000 * (1 + 1 / 100000) else 272548 / 100000

/-- The universe on the constructive reals: the curve above, Planck's photons per mode 1/(e^(ν/T) − 1), the
afterglow, and a small ripple 10⁻⁵·a, the matter era's growing mode, from redshift 99 to 3. The heat radiation is the sheet's own
formula written again on these numbers, and the era's two ends are fractions near the sheet's own times; no theorem ties either pair
together. -/
def exactCosmos : Cosmos constructiveRealScalars :=
  { Expansion.cosmos with
    occupancyT := HeatRadiation.photons
    Dir := Bool
    afterglowTemp := fun d => ConstructiveReal.ofFraction (afterglow d)
    contrast := fun t => Expansion.scale t * ConstructiveReal.ofFraction (1 / 100000)
    matterStart := Expansion.matterStart
    matterEnd := Expansion.matterEnd }

/-- The sheet's model on the constructive reals. -/
def exact : Model := { sc := constructiveRealScalars, cosmos := some exactCosmos, predict := predictLCDM }

theorem k1_exact : Statement .K1 exact := Expansion.k1

/-- K3 again, without choice: Planck's spectrum at every temperature, and an afterglow even to a part in 10³ but not perfectly even. -/
theorem k3_exact : Statement .K3 exact := by
  show Goals.K3 exactCosmos
  refine ⟨HeatRadiation.photons_pos, HeatRadiation.photons_falls,
    fun T hT => ⟨(1 : ConstructiveReal), ConstructiveOrderedField.zero_lt_one, fun ν hν h =>
      HeatRadiation.photons_steps T 1 ν hT ConstructiveOrderedField.zero_lt_one hν h⟩,
    fun l T ν hT hν hT' hν' _ => HeatRadiation.photons_scale l T ν hT hν hT' hν', fun (d : Bool) (d' : Bool) => ⟨?_, ?_, ?_⟩,
    ⟨true, false, .inr ?_⟩⟩
  · exact ConstructiveReal.lt_of_fractions (p := 0) (q := afterglow d) (by cases d <;> decide +kernel)
  · exact ConstructiveReal.of_fractions (p := ((1000 : Int) : Fraction) * (afterglow d + -afterglow d')) (q := afterglow d)
      (by cases d <;> cases d' <;> decide +kernel)
  · exact ConstructiveReal.of_fractions (p := ((1000 : Int) : Fraction) * (afterglow d' + -afterglow d)) (q := afterglow d)
      (by cases d <;> cases d' <;> decide +kernel)
  · exact ConstructiveReal.lt_of_fractions (p := afterglow false) (q := afterglow true) (by decide +kernel)

/-- K5 again, without choice: from redshift 99 to 3 the ripple keeps growing, in step with the scale factor. -/
theorem k5_exact : Statement .K5 exact := by
  show Goals.K5 exactCosmos
  have size : (0 : ConstructiveReal) < ConstructiveReal.ofFraction (1 / 100000) :=
    ConstructiveReal.lt_of_fractions (p := 0) (by decide +kernel)
  have pos : (0 : ConstructiveReal) < Expansion.scale Expansion.matterStart :=
    ConstructiveOrderedField.lt_of_lt_of_le (ConstructiveReal.lt_of_fractions (p := 0) (q := 99 / 10000) (by decide +kernel))
      Expansion.scale_at_start.1
  refine ⟨Expansion.start_before_end, ConstructiveOrderedField.mul_pos pos size, pos, ?_, ?_⟩
  · intro (t : ConstructiveReal) (t' : ConstructiveReal) h1 h2 _
    show Expansion.scale t * ConstructiveReal.ofFraction (1 / 100000) < Expansion.scale t' * ConstructiveReal.ofFraction (1 / 100000)
    have up := ConstructiveOrderedField.mul_pos (ConstructiveOrderedField.lt_iff_sub_pos.mp
      (Expansion.scale_rises (Expansion.growth_in_era h1) h2)) size
    refine ConstructiveOrderedField.lt_iff_sub_pos.mpr ?_
    generalize Expansion.scale t = a at *; generalize Expansion.scale t' = a' at *
    generalize ConstructiveReal.ofFraction (1 / 100000) = c at *
    rwa [show (a' - a) * c = a' * c - a * c by constructive_ring] at up
  · intro (t : ConstructiveReal) _ _
    refine NearPart.of_eq ?_ (ConstructiveOrderedField.mul_nonneg
      (ConstructiveOrderedField.le_of_lt (ConstructiveOrderedField.mul_pos pos size)) (Expansion.scale_nonneg t))
    show Expansion.scale t * ConstructiveReal.ofFraction (1 / 100000) * Expansion.scale Expansion.matterStart
      = Expansion.scale Expansion.matterStart * ConstructiveReal.ofFraction (1 / 100000) * Expansion.scale t
    generalize Expansion.scale t = a; generalize Expansion.scale Expansion.matterStart = s
    generalize ConstructiveReal.ofFraction (1 / 100000) = c
    constructive_ring

/-- K7 again from the predicted number alone, with nothing on Mathlib's reals in sight: the proof that needs no choice. -/
theorem k7_exact : Statement .K7 exact := NumGoal.of 5151 rfl (by decide)

/-- T₀·(1 + z) lands in the measured window on the constructive reals too: with r = 1/100, it is 5151.1572 as r²·51511572. -/
theorem k7_value_exact : ∃ x : constructiveRealScalars.S,
    Formula.Eval (inputEnv constructiveRealScalars inputs) earlierTemp x ∧ InRange (sc := constructiveRealScalars) "K7" x := by
  refine ⟨_, .mul (.input rfl) (.add .nat (.input rfl)), ?_⟩
  have e : (100 : ConstructiveReal) * ConstructiveReal.reciprocal 100 (ConstructiveOrderedField.natCast_pos 99) = 1 := ConstructiveOrderedField.mul_recip _ _
  refine InRange.of (4880, 5280) (by decide) ?_ ?_
  · show (4880 : ConstructiveReal) ≤ 272548 * ConstructiveReal.reciprocal 100 (ConstructiveOrderedField.natCast_pos 99) *
      (1 + 89 * ConstructiveReal.reciprocal 100 (ConstructiveOrderedField.natCast_pos 99))
    generalize ConstructiveReal.reciprocal 100 _ = r at *
    have rr := ConstructiveOrderedField.mul_nonneg (show (0 : ConstructiveReal) ≤ 2711572 from Expansion.num_nonneg 2711572) (ConstructiveOrderedField.mul_self_nonneg r)
    refine Slope.le_of_eq_add ?_ rr
    calc _ = 272548 * r * (100 * r + 89 * r) := by rw [e]
      _ = 4880 * ((100 * r) * (100 * r)) + 2711572 * (r * r) := by constructive_ring
      _ = _ := by rw [e]; constructive_ring
  · show 272548 * ConstructiveReal.reciprocal 100 (ConstructiveOrderedField.natCast_pos 99) *
      (1 + 89 * ConstructiveReal.reciprocal 100 (ConstructiveOrderedField.natCast_pos 99)) ≤ (5280 : ConstructiveReal)
    generalize ConstructiveReal.reciprocal 100 _ = r at *
    have rr := ConstructiveOrderedField.mul_nonneg (show (0 : ConstructiveReal) ≤ 1288428 from Expansion.num_nonneg 1288428) (ConstructiveOrderedField.mul_self_nonneg r)
    refine Slope.le_of_eq_add ?_ rr
    calc (5280 : ConstructiveReal) = 5280 * ((100 * r) * (100 * r)) := by rw [e]; constructive_ring
      _ = 272548 * r * (100 * r + 89 * r) + 1288428 * (r * r) := by constructive_ring
      _ = _ := by rw [e]

/-- K7's number, on the constructive reals. -/
def derivedExact : List (Derived exact.sc inputs) := [
  { key := "K7", formula := earlierTemp, note := "T₀·(1 + z), in millikelvin", proof := Derived.atDeclared k7_value_exact } ]

end LCDM

def lambdaCDM : Theory := {
  name := "ΛCDM, the standard model of cosmology",
  domains := [.cosmology],
  model := LCDM.model, inputs := LCDM.inputs,
  met := [⟨.K1, LCDM.k1⟩, ⟨.K3, LCDM.k3⟩, ⟨.K5, LCDM.k5⟩, ⟨.K7, LCDM.k7_number⟩],
  derived := LCDM.derivedQ.map Derived.toReals,
  exactModel := LCDM.exact, exactMet := [⟨.K1, LCDM.k1_exact⟩, ⟨.K3, LCDM.k3_exact⟩, ⟨.K5, LCDM.k5_exact⟩, ⟨.K7, LCDM.k7_exact⟩], exactDerived := LCDM.derivedExact,
  about := "General relativity applied to an even, expanding universe of ordinary matter, light, cold dark matter and a cosmological constant, with six numbers fitted to the sky. It builds on general relativity and the Standard Model, so most of what it leans on is unproven here; its own results on the universe as a whole are derived in the literature, and four are proved in Lean, on Mathlib's reals and again with no use of choice: the expansion now at the rate galaxies recede, from ΛCDM's own scale factor; Planck's spectrum; ripples growing in step with the scale factor in the matter era; and the afterglow's temperature at an earlier time, worked out from declared inputs. Sources: Planck 2018 results VI; Peebles, Principles of Physical Cosmology (1993); Dodelson, Modern Cosmology (2003); Weinberg, Cosmology (2008).",
  answers := [
  { id := "M1", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "M2", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "M4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M7", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "M8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M9", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M10", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M12", evidence := .input, value := some 612,
    note := "The baryon-to-photon ratio is one of its six fitted numbers: about 612 per 10¹² photons.",
    origin := "Planck Collaboration, 2018 results VI: cosmological parameters (2020)" },
  { id := "M14", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "F1", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "F2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F6", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "G1", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G2", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G3", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G4", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G5", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G6", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G7", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G8", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G9", evidence := .adapted,
    note := "Each galaxy sits in a cold dark matter halo; simulations give the halo's shape, and its mass is fitted to the curve.",
    origin := "Navarro, Frenk and White (1996); Begeman (1989)" },
  { id := "G10", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G11", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "G13", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G14", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "L1", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "L2", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "L3", evidence := .forcedFit,
    note := "Three space directions and one time are assumed." },
  { id := "L4", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "L5", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "L7", evidence := .unproven,
    note := "Takes general relativity as given.",
    origin := "Einstein (1915)" },
  { id := "Q1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q7", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "Q8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q9", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q10", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q12", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T2", evidence := .partly,
    note := "Entropy rises from the assumed smooth start as structure forms.",
    origin := "Penrose (1979)" },
  { id := "T3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "C1", evidence := .partly,
    note := "Energy is conserved locally; no total energy is defined for the expanding universe.",
    origin := "Peebles, Principles of Physical Cosmology (1993)" },
  { id := "C2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "C3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "C4", evidence := .unproven,
    note := "Takes the Standard Model's particle physics as given." },
  { id := "K1", evidence := .proved, proofs := [``LCDM.k1, ``LCDM.scaleR_hasDerivAt, ``RealityCheck.Growth.near_rate_of_hasDerivAt, ``LCDM.k1_exact, ``LCDM.scaleR_is_curve, ``RealityCheck.Expansion.near_rate],
    built := "the scale factor is ΛCDM's own matter-plus-Λ curve, a(t) ∝ sinh^(2/3), with the rate today and the recession worked out from it with Mathlib's derivatives; that this curve solves Friedmann's equation is taken as given",
    note := "Proved in Lean on the reals with ΛCDM's own scale factor for matter and the cosmological constant, a(t) ∝ sinh^(2/3)(3√Ω_Λ·H₀t/2) with the fitted Ω_Λ = 0.685: Mathlib's derivatives show it grows now at the rate H₀ = (2/3)·coth u₀, and nearby galaxies recede at H₀ times their distance. Thin in places: recession at H·d and the slowing by a(now)/a(t) hold in any even, expanding universe, so the substance is the scale factor's own rate today. Proved a second time with no use of choice (LCDM.k1_exact), on the library's constructive reals: the same curve read from now, the cube root of ((1 + μ)eᵗ + (1 − μ)e⁻ᵗ)²/4 with μ = 1/√Ω_Λ (LCDM.scaleR_is_curve), its rate now worked out by squeezing it between cubes. Taken as given: that this a(t) solves Friedmann's equation (general relativity's result, not checked here). No value of H₀ is asked; its fitted value and the two ways of measuring it disagree.",
    origin := "Friedmann (1922); Lemaître (1927); Planck Collaboration, 2018 results VI: cosmological parameters (2020)" },
  { id := "K2", evidence := .input,
    note := "The cosmological constant is fitted to make it so. On the reals the sheet's scale factor would bend upward now (in flat space the expansion speeds up once Ω_Λ is above a third), but Ω_Λ is fitted to the expansion's history, supernovae included, so this is not claimed as met and not proved here.",
    origin := "Riess et al. (1998); Perlmutter et al. (1999)" },
  { id := "K3", evidence := .proved, proofs := [``LCDM.k3, ``LCDM.k3_exact, ``RealityCheck.HeatRadiation.photons_falls, ``RealityCheck.HeatRadiation.photons_steps, ``RealityCheck.HeatRadiation.photons_scale, ``RealityCheck.Planck.occupancy_pos, ``RealityCheck.Planck.occupancy_antitone, ``RealityCheck.Planck.one_add_inv_occupancy_add],
    note := "Proved in Lean on the reals: heat radiation is Planck's occupancy 1/(e^(hν/kT) − 1) at every temperature (positive, falling with frequency, 1 + 1/n multiplying as frequencies add, a function of ν/T alone), with Mathlib's exponential, and a second time with no use of choice (LCDM.k3_exact), with the library's own exponential on its constructive reals (RealityCheck.HeatRadiation). Thin in places: the afterglow is handed over as two directions, today's 2.72548 K and one part in 10⁵ warmer, the size of the model's fitted starting ripples; the pattern of its unevenness (the ripples carried to the last scattering) is not worked out here, and its temperature today is measured, not predicted. That a hot early universe leaves blackbody light is the model's result, taken as given.",
    origin := "Planck (1900); Alpher and Herman (1948); Fixsen (2009)" },
  { id := "K4", evidence := .established, value := some 2470,
    note := "Given the baryon density, standard nucleosynthesis gives 24.7% helium by mass. Not in Lean here: the share comes from a network of nuclear reaction rates followed numerically through the first minutes (the neutrons' freeze-out, their decay, the wait for deuterium). A one-line freeze-out estimate needs the exponential, which the formula language lacks, and a fitted freeze-out temperature, and is too rough for a window 5% wide.",
    origin := "Cyburt, Fields, Olive and Yeh (2016)" },
  { id := "K5", evidence := .proved, proofs := [``LCDM.k5, ``LCDM.scaleR_matterStart, ``LCDM.k5_exact, ``RealityCheck.Expansion.scale_rises, ``RealityCheck.Expansion.scale_at_start, ``RealityCheck.Expansion.scale_at_end, ``LCDM.k5_matter, ``LCDM.contrast_from_growth, ``LCDM.scale_from_friedmann, ``RealityCheck.MatterEra.growing_mode, ``RealityCheck.MatterEra.friedmann],
    note := "Proved in Lean on the reals for redshift 99 to 3, with ΛCDM's own scale factor (matter and the cosmological constant) and the ripple δ = 10⁻⁵·a, the matter era's growing mode. Proved a second time with no use of choice (LCDM.k5_exact), on the constructive reals, with the same curve: it grows at every time after the start (Expansion.scale_rises), and the era runs from a = 1/100, to within a part in a hundred, to a = 1/4, to within a part in 250. That δ ∝ a solves the linear growth equation is proved for matter alone, with no use of choice (RealityCheck.MatterEra), for the matter-era kit on the rationals, which the combined Standard Model and gravity sheet hands over. A weak spot: with the cosmological constant in the expansion the exact growing mode lags δ ∝ a slightly, under 1% by redshift 3 (Heath 1977), and that correction is left out, not derived. Taken as given: Friedmann's equation and the growth equation (general relativity's results). The starting ripples' size is fitted, and the later, non-linear growth into galaxies is simulations', not Lean's.",
    origin := "Heath (1977); Peebles (1980); Dodelson, Modern Cosmology (2003)" },
  { id := "K6", evidence := .forcedFit, value := some 0,
    note := "Flat space is assumed in the six-parameter model; inflation, outside it, is the usual reason given.",
    origin := "Guth (1981); Planck Collaboration, 2018 results VI: cosmological parameters (2020)" },
  { id := "K7", evidence := .proved, value := some 5151, proofs := [``LCDM.k7_value, ``LCDM.k7_exact],
    note := "5.151 K: today's 2.72548 K times 1 + z = 1.89, worked out in Lean from declared inputs and proved to lie in the measured window. That radiation cools as 1 + z is the model's own result for light in an expanding universe, written in as the formula, not yet derived in Lean from the expansion. It is one multiplication, so this is a thin pass.",
    origin := "Tolman (1934); Muller et al. (2013)" },
  { id := "N1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N5", evidence := .input, value := some 290,
    note := "The cosmological constant is fitted: about 2.9 × 10⁻¹²² in Planck units.",
    origin := "Planck Collaboration, 2018 results VI: cosmological parameters (2020)" },
  { id := "N6", evidence := .notYet,
    note := "Says nothing about this." }
] }

end Theories
