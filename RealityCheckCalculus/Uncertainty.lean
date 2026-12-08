import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Calculus kit: the uncertainty principle for waves

Generic and theory-free: waves are Schwartz functions from the line to any complex inner product space (a spinor
at each place, say). Everything a theory needs to compute spreads from the wave itself is here.

* `size f` is ∫ ‖f x‖², `meanX f` the mean position ∫ x‖f x‖², `meanK f` the mean wave number ∫ Im⟨f x, f′ x⟩.
* `spreadX f` is the size of (x − ⟨x⟩)·f and `spreadK f` the size of f′ − i⟨k⟩·f (both square roots).
* `weyl`: (∫‖f‖²)²/4 ≤ (∫‖(x − a)f‖²)(∫‖f′ − ikf‖²) for every a and k, by integration by parts
  (`key_parts`, which needs no boundary terms since Schwartz waves vanish at infinity) and Cauchy–Schwarz.
  This is Weyl's proof (1928) of Heisenberg's and Kennard's bound.
* `heisenberg`: a unit wave has 1 ≤ 2·spreadX·spreadK, so with momentum ħ times the wave number the product of
  the spreads is at least ħ/2.
* `narrow`: for any nonzero value s and any ε > 0 there is a unit wave pointing along s with position spread
  below ε (a rescaled smooth bump), so the bound is a trade, not two fixed spreads.
* `sorkin`: the size of a sum of waves has no three-way term (the three-path rule).
* `xOp` and `pOp`: position (multiply by `x`) and momentum (`−i d/dx`, ħ = 1) acting on waves. Both are symmetric
  for the pairing `ip f g = ∫ ⟨f x, g x⟩` (`ip_xOp`, and `ip_pOp` by integration by parts `cparts`), they obey
  `x p − p x = i` (`canonical`), and their means and spreads are the ones above (`ip_xOp_self`, `ip_pOp_self`,
  `xOp_center`, `pOp_center`, `spreadX_sq`, `spreadK_sq`). This is what lets Q9 work spreads out from the wave.

Limits: this is the continuum proof. The bound is also proved as a limit of finite steps in
RealityCheckCalculus.FiniteUncertainty: on a segment of N points an exact bound holds for every N, with
`Re ⟪ψ, S ψ⟫` (S one step along) in place of the wave's size, and for a sampled wave the finite spreads tend to
these. In its plain form the bound fails at every N (a wave on one site has no position spread). The commutation
rule is a limit in Weyl's form: see RealityCheckCalculus.FiniteWeyl, which also proves the plain rule
`x p − p x = i` never holds on finitely many points.
-/

namespace RealityCheck.CalcUncertainty

open MeasureTheory SchwartzMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

local notation "⟪" x ", " y "⟫ᵣ" => @inner ℝ _ _ x y

theorem integrable_rinner (f g : 𝓢(ℝ, F)) : Integrable (fun x => ⟪f x, g x⟫ᵣ) :=
  (pairing (innerSL ℝ) f g).integrable

theorem integrable_norm_sq (f : 𝓢(ℝ, F)) : Integrable (fun x => ‖f x‖ ^ 2) := by
  simpa [real_inner_self_eq_norm_sq] using integrable_rinner f f

/-- Position measured from `a`, times the wave: `x ↦ (x − a)·f x`, again a Schwartz wave. -/
noncomputable def shiftX (a : ℝ) (f : 𝓢(ℝ, F)) : 𝓢(ℝ, F) := smulLeftCLM F (fun x : ℝ => x - a) f

theorem growth_sub (a : ℝ) : (fun x : ℝ => x - a).HasTemperateGrowth :=
  Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const a)

theorem shiftX_apply (a : ℝ) (f : 𝓢(ℝ, F)) (x : ℝ) : shiftX a f x = (x - a) • f x :=
  smulLeftCLM_apply_apply (growth_sub a) f x

theorem shiftX_hasDerivAt (a : ℝ) (f : 𝓢(ℝ, F)) (x : ℝ) :
    HasDerivAt (shiftX a f) (f x + (x - a) • deriv f x) x := by
  have h : HasDerivAt (fun y : ℝ => (y - a) • f y) ((x - a) • deriv f x + (1 : ℝ) • f x) x :=
    ((hasDerivAt_id x).sub_const a).smul (f.hasDerivAt x)
  have e : (shiftX a f : ℝ → F) = fun y => (y - a) • f y := funext (shiftX_apply a f)
  rw [e]; convert h using 1; rw [one_smul, add_comm]

/-- Momentum measured from `ħk`, over `ħ`, on the wave: `x ↦ f' x − i k f x`. -/
noncomputable def shiftK (k : ℝ) (f : 𝓢(ℝ, F)) : 𝓢(ℝ, F) := derivCLM ℝ F f - (Complex.I * k) • f

theorem shiftK_apply (k : ℝ) (f : 𝓢(ℝ, F)) (x : ℝ) :
    shiftK k f x = deriv f x - (Complex.I * k) • f x := by
  simp [shiftK, derivCLM_apply]

/-- Integration by parts: the position weight against the wave's own slope gives minus half its size. -/
theorem key_parts (a : ℝ) (f : 𝓢(ℝ, F)) :
    2 * ∫ x, ⟪shiftX a f x, deriv f x⟫ᵣ = -∫ x, ‖f x‖ ^ 2 := by
  have ibp := integral_bilinear_deriv_right_eq_neg_left (shiftX a f) f (innerSL ℝ)
  have hL : ∀ u v : F, (innerSL ℝ u) v = ⟪u, v⟫ᵣ := fun u v => innerSL_apply_apply (𝕜 := ℝ) u v
  simp only [hL] at ibp
  have hd : ∀ x, deriv (shiftX a f) x = f x + (x - a) • deriv f x := fun x => (shiftX_hasDerivAt a f x).deriv
  simp only [hd, inner_add_left] at ibp
  have i1 := integrable_norm_sq f
  have i2 : Integrable (fun x => ⟪(x - a) • deriv f x, f x⟫ᵣ) := by
    have := integrable_rinner (shiftX a (derivCLM ℝ F f)) f
    simpa [shiftX_apply, derivCLM_apply] using this
  rw [integral_add (by simpa [real_inner_self_eq_norm_sq] using i1) i2] at ibp
  have e1 : ∀ x, ⟪f x, f x⟫ᵣ = ‖f x‖ ^ 2 := fun x => real_inner_self_eq_norm_sq _
  have e2 : ∀ x, ⟪(x - a) • deriv f x, f x⟫ᵣ = ⟪shiftX a f x, deriv f x⟫ᵣ := by
    intro x; rw [shiftX_apply, real_inner_smul_left, real_inner_smul_left, real_inner_comm]
  simp only [e1, e2] at ibp
  linarith

/-- Turning the wave's phase (`i k f`) adds nothing to the real pairing with a position-weighted wave. -/
theorem rinner_phase (a k : ℝ) (f : 𝓢(ℝ, F)) (x : ℝ) :
    ⟪shiftX a f x, shiftK k f x⟫ᵣ = ⟪shiftX a f x, deriv f x⟫ᵣ := by
  rw [shiftK_apply, inner_sub_right, shiftX_apply]
  have : ⟪(x - a) • f x, (Complex.I * k) • f x⟫ᵣ = 0 := by
    rw [real_inner_smul_left, real_inner_eq_re_inner, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have : (Complex.I * (k : ℂ) * ((‖f x‖ : ℂ) ^ 2)).re = 0 := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        ← Complex.ofReal_pow]
      ring
    exact mul_eq_zero_of_right _ this
  rw [this, sub_zero]

/-- **Weyl's inequality.** For any centres `a` and `k`, the wave's size squared over four is at most its position
spread about `a` (squared) times its slope spread about `k` (squared). -/
theorem weyl (a k : ℝ) (f : 𝓢(ℝ, F)) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 / 4 ≤ (∫ x, ‖shiftX a f x‖ ^ 2) * ∫ x, ‖shiftK k f x‖ ^ 2 := by
  set A := ∫ x, ‖shiftX a f x‖ ^ 2
  set C := ∫ x, ‖shiftK k f x‖ ^ 2
  set B := ∫ x, ⟪shiftX a f x, shiftK k f x⟫ᵣ
  have hB : 2 * B = -∫ x, ‖f x‖ ^ 2 := by
    have := key_parts a f
    simp only [B, rinner_phase]; exact this
  have quad : ∀ t : ℝ, 0 ≤ C * (t * t) + (2 * B) * t + A := by
    intro t
    have hpt : ∀ x, ‖shiftX a f x + t • shiftK k f x‖ ^ 2 =
        ‖shiftX a f x‖ ^ 2 + 2 * t * ⟪shiftX a f x, shiftK k f x⟫ᵣ + t * t * ‖shiftK k f x‖ ^ 2 := by
      intro x
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have hi : ∫ x, ‖shiftX a f x + t • shiftK k f x‖ ^ 2 = A + 2 * t * B + t * t * C := by
      simp only [hpt]
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul]
      · exact integrable_norm_sq _
      · exact (integrable_rinner _ _).const_mul _
      · exact (integrable_norm_sq _).add ((integrable_rinner _ _).const_mul _)
      · exact (integrable_norm_sq _).const_mul _
    have h0 : 0 ≤ ∫ x, ‖shiftX a f x + t • shiftK k f x‖ ^ 2 := integral_nonneg fun _ => by positivity
    rw [hi] at h0; linarith
  have hd := discrim_le_zero quad
  unfold discrim at hd
  have : (∫ x, ‖f x‖ ^ 2) ^ 2 = (2 * B) ^ 2 := by rw [hB]; ring
  rw [this]; nlinarith

/-! ### The spreads, worked out from the wave -/

/-- The wave's size: the total chance, `∫ ‖ψ‖²`. A state is normalized when it is 1. -/
noncomputable def size (f : 𝓢(ℝ, F)) : ℝ := ∫ x, ‖f x‖ ^ 2

/-- Mean position, `∫ x ‖ψ‖²`. -/
noncomputable def meanX (f : 𝓢(ℝ, F)) : ℝ := ∫ x, x * ‖f x‖ ^ 2

/-- Mean wavenumber (mean momentum over ħ): the real part of `∫ ⟨ψ, −i ψ'⟩`. -/
noncomputable def meanK (f : 𝓢(ℝ, F)) : ℝ := ∫ x, (@inner ℂ _ _ (f x) (deriv f x)).im

/-- Position spread: `‖(x − ⟨x⟩) ψ‖`, the root of `∫ (x − ⟨x⟩)² ‖ψ‖²`. -/
noncomputable def spreadX (f : 𝓢(ℝ, F)) : ℝ := √(∫ x, ‖shiftX (meanX f) f x‖ ^ 2)

/-- Wavenumber spread: `‖ψ' − i⟨k⟩ψ‖`. Times ħ it is the momentum spread `‖(p − ⟨p⟩) ψ‖`, with `p = −iħ d/dx`. -/
noncomputable def spreadK (f : 𝓢(ℝ, F)) : ℝ := √(∫ x, ‖shiftK (meanK f) f x‖ ^ 2)

theorem norm_shiftX_sq (a : ℝ) (f : 𝓢(ℝ, F)) (x : ℝ) : ‖shiftX a f x‖ ^ 2 = (x - a) ^ 2 * ‖f x‖ ^ 2 := by
  rw [shiftX_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- **The uncertainty principle** (Kennard 1927, by Weyl's proof): for every normalized wave, position spread
times wavenumber spread is at least ½. Times ħ: `ħ/2 ≤ Δx·Δp`. -/
theorem heisenberg (f : 𝓢(ℝ, F)) (h : size f = 1) : 1 ≤ 2 * (spreadX f * spreadK f) := by
  have hw := weyl (meanX f) (meanK f) f
  unfold size at h
  rw [h] at hw
  unfold spreadX spreadK
  rw [← Real.sqrt_mul (integral_nonneg fun _ => by positivity)]
  have : (1 : ℝ) / 2 ≤ √((∫ x, ‖shiftX (meanX f) f x‖ ^ 2) * ∫ x, ‖shiftK (meanK f) f x‖ ^ 2) := by
    rw [show (1 : ℝ) / 2 = √(1 / 4) by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

theorem spreadX_nonneg (f : 𝓢(ℝ, F)) : 0 ≤ spreadX f := Real.sqrt_nonneg _
theorem spreadK_nonneg (f : 𝓢(ℝ, F)) : 0 ≤ spreadK f := Real.sqrt_nonneg _

/-! ### Sizes of sums: paths interfere in pairs and no further -/

theorem size_add (f g : 𝓢(ℝ, F)) : size (f + g) = size f + size g + 2 * ∫ x, ⟪f x, g x⟫ᵣ := by
  unfold size
  have : ∀ x, ‖(f + g) x‖ ^ 2 = ‖f x‖ ^ 2 + ‖g x‖ ^ 2 + 2 * ⟪f x, g x⟫ᵣ := by
    intro x; rw [add_apply, norm_add_sq_real]; ring
  simp only [this]
  rw [integral_add, integral_add, integral_const_mul]
  · exact integrable_norm_sq f
  · exact integrable_norm_sq g
  · exact (integrable_norm_sq f).add (integrable_norm_sq g)
  · exact (integrable_rinner f g).const_mul 2

theorem rint_add_left (f g h : 𝓢(ℝ, F)) :
    ∫ x, ⟪(f + g) x, h x⟫ᵣ = (∫ x, ⟪f x, h x⟫ᵣ) + ∫ x, ⟪g x, h x⟫ᵣ := by
  simp only [add_apply, inner_add_left]
  exact integral_add (integrable_rinner f h) (integrable_rinner g h)

/-- Sorkin's three-path sum vanishes for any waves: the size of a sum is fixed by the sizes of its pairs. -/
theorem sorkin (a b c : 𝓢(ℝ, F)) :
    size (a + b + c) - size (a + b) - size (a + c) - size (b + c) + size a + size b + size c = 0 := by
  rw [size_add (a + b) c, rint_add_left, size_add a b, size_add a c, size_add b c]
  ring

/-! ### Narrow waves: the position spread can be made as small as you like -/

/-- A smooth bump of width `δ` carrying the spin state `s`. -/
noncomputable def bumpRaw (s : F) (δ : ℝ) (hδ : 0 < δ) : 𝓢(ℝ, F) :=
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
  HasCompactSupport.toSchwartzMap (f := fun x => b x • s) (b.hasCompactSupport.smul_right)
    (b.contDiff.smul contDiff_const)

theorem bumpRaw_apply (s : F) (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    bumpRaw s δ hδ x = (⟨δ / 2, δ, by linarith, by linarith⟩ : ContDiffBump (0 : ℝ)) x • s := rfl

/-- Outside the width the bump is zero. -/
theorem bumpRaw_zero (s : F) (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : δ ≤ |x|) : bumpRaw s δ hδ x = 0 := by
  rw [bumpRaw_apply]
  have : (⟨δ / 2, δ, by linarith, by linarith⟩ : ContDiffBump (0 : ℝ)) x = 0 := by
    rw [← Function.notMem_support, ContDiffBump.support_eq]
    simp; exact hx
  rw [this, zero_smul]

theorem size_bumpRaw_pos (s : F) (hs : s ≠ 0) (δ : ℝ) (hδ : 0 < δ) : 0 < size (bumpRaw s δ hδ) := by
  unfold size
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by fun_prop) (integrable_norm_sq _)
    (fun _ => by positivity) ?_
  rw [bumpRaw_apply, ContDiffBump.one_of_mem_closedBall _ (by simp; linarith), one_smul]
  positivity

/-- The bump, scaled to size 1. -/
noncomputable def bump (s : F) (δ : ℝ) (hδ : 0 < δ) : 𝓢(ℝ, F) :=
  (√(size (bumpRaw s δ hδ)))⁻¹ • bumpRaw s δ hδ

theorem size_smul (c : ℝ) (f : 𝓢(ℝ, F)) : size (c • f) = c ^ 2 * size f := by
  unfold size; rw [← integral_const_mul]; congr 1; funext x
  rw [smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem size_bump (s : F) (hs : s ≠ 0) (δ : ℝ) (hδ : 0 < δ) : size (bump s δ hδ) = 1 := by
  have hp := size_bumpRaw_pos s hs δ hδ
  unfold bump; rw [size_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem bump_zero (s : F) (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : δ ≤ |x|) : bump s δ hδ x = 0 := by
  simp [bump, bumpRaw_zero s δ hδ x hx]

/-- A wave that vanishes outside `|x| < δ` and has size 1 has position spread at most `2δ`. -/
theorem spreadX_le_of_zero (f : 𝓢(ℝ, F)) (h1 : size f = 1) (δ : ℝ) (hδ : 0 < δ)
    (hz : ∀ x, δ ≤ |x| → f x = 0) : spreadX f ≤ 2 * δ := by
  have hpt : ∀ x, |x| * ‖f x‖ ^ 2 ≤ δ * ‖f x‖ ^ 2 := by
    intro x
    by_cases hx : δ ≤ |x|
    · simp [hz x hx]
    · exact mul_le_mul_of_nonneg_right (le_of_lt (not_le.1 hx)) (by positivity)
  have hm : |meanX f| ≤ δ := by
    unfold meanX
    calc |∫ x, x * ‖f x‖ ^ 2| ≤ ∫ x, |x * ‖f x‖ ^ 2| := abs_integral_le_integral_abs
      _ ≤ ∫ x, δ * ‖f x‖ ^ 2 := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            ((integrable_norm_sq f).const_mul δ) (Filter.Eventually.of_forall fun x => ?_)
          simp only [abs_mul, abs_pow, abs_norm]; exact hpt x
      _ = δ := by rw [integral_const_mul]; unfold size at h1; rw [h1, mul_one]
  have hA : ∫ x, ‖shiftX (meanX f) f x‖ ^ 2 ≤ (2 * δ) ^ 2 := by
    calc ∫ x, ‖shiftX (meanX f) f x‖ ^ 2 ≤ ∫ x, (2 * δ) ^ 2 * ‖f x‖ ^ 2 := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
            ((integrable_norm_sq f).const_mul _) (Filter.Eventually.of_forall fun x => ?_)
          show ‖shiftX (meanX f) f x‖ ^ 2 ≤ (2 * δ) ^ 2 * ‖f x‖ ^ 2
          rw [norm_shiftX_sq]
          by_cases hx : δ ≤ |x|
          · simp [hz x hx]
          · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hx' : |x| < δ := not_le.1 hx
            have : |x - meanX f| ≤ 2 * δ := by
              calc |x - meanX f| ≤ |x| + |meanX f| := abs_sub _ _
                _ ≤ 2 * δ := by linarith
            calc (x - meanX f) ^ 2 = |x - meanX f| ^ 2 := (sq_abs _).symm
              _ ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = (2 * δ) ^ 2 := by rw [integral_const_mul]; unfold size at h1; rw [h1, mul_one]
  unfold spreadX
  calc √(∫ x, ‖shiftX (meanX f) f x‖ ^ 2) ≤ √((2 * δ) ^ 2) := Real.sqrt_le_sqrt hA
    _ = 2 * δ := Real.sqrt_sq (by linarith)

/-- For every `ε > 0` there is a normalized wave carrying spin state `s` (a unit vector) whose position spread is
below `ε`. -/
theorem narrow (s : F) (hs : s ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    size (bump s (ε / 4) (by positivity)) = 1 ∧ spreadX (bump s (ε / 4) (by positivity)) < ε := by
  have h1 := size_bump s hs (ε / 4) (by positivity)
  refine ⟨h1, ?_⟩
  have := spreadX_le_of_zero _ h1 (ε / 4) (by positivity) (bump_zero s (ε / 4) (by positivity))
  linarith

/-! ## Position and momentum as operators

What a theory hands Q9: position and momentum acting on waves, with the spreads worked out from them. -/

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- The complex pairing of two waves, `∫ ⟨f x, g x⟩`. -/
noncomputable def ip (f g : 𝓢(ℝ, F)) : ℂ := ∫ x, ⟪f x, g x⟫

/-- Position acting on waves: multiply by `x`. -/
noncomputable def xOp (f : 𝓢(ℝ, F)) : 𝓢(ℝ, F) := shiftX 0 f

/-- Momentum acting on waves, in units with ħ = 1: `−i d/dx`. -/
noncomputable def pOp (f : 𝓢(ℝ, F)) : 𝓢(ℝ, F) := (-Complex.I) • derivCLM ℝ F f

theorem im_eq_rinner (u v : F) : (⟪u, v⟫).im = ⟪u, (-Complex.I) • v⟫ᵣ := by
  rw [real_inner_eq_re_inner, inner_smul_right]; simp

theorem integrable_cinner (f g : 𝓢(ℝ, F)) : Integrable (fun x => ⟪f x, g x⟫) := by
  rw [← Integrable.re_im_iff]
  refine ⟨?_, ?_⟩
  · have := integrable_rinner f g
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [real_inner_eq_re_inner]
  · have := integrable_rinner f ((-Complex.I) • g)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [im_eq_rinner]

/-- Integration by parts for the complex pairing. -/
theorem cparts (f g : 𝓢(ℝ, F)) : ∫ x, ⟪f x, deriv g x⟫ = -∫ x, ⟪deriv f x, g x⟫ := by
  have hr : ∀ u v : 𝓢(ℝ, F), ∫ x, ⟪u x, deriv v x⟫ᵣ = -∫ x, ⟪deriv u x, v x⟫ᵣ := by
    intro u v
    have ibp := integral_bilinear_deriv_right_eq_neg_left u v (innerSL ℝ)
    have hL : ∀ a b : F, (innerSL ℝ a) b = ⟪a, b⟫ᵣ := fun a b => innerSL_apply_apply (𝕜 := ℝ) a b
    simpa only [hL] using ibp
  have i1 : Integrable (fun x => ⟪f x, deriv g x⟫) := by
    simpa [derivCLM_apply] using integrable_cinner f (derivCLM ℝ F g)
  have i2 : Integrable (fun x => ⟪deriv f x, g x⟫) := by
    simpa [derivCLM_apply] using integrable_cinner (derivCLM ℝ F f) g
  apply Complex.ext
  · have e1 := integral_re i1; have e2 := integral_re i2
    simp only [RCLike.re_to_complex] at e1 e2
    rw [Complex.neg_re, ← e1, ← e2]
    simpa [real_inner_eq_re_inner] using hr f g
  · have e1 := integral_im i1; have e2 := integral_im i2
    simp only [RCLike.im_to_complex] at e1 e2
    rw [Complex.neg_im, ← e1, ← e2]
    have h := hr f ((-Complex.I) • g)
    have hd : ∀ x, deriv (((-Complex.I) • g : 𝓢(ℝ, F))) x = (-Complex.I) • deriv g x := by
      intro x
      show deriv (fun y => (-Complex.I) • g y) x = _
      exact deriv_const_smul _ (g.differentiableAt)
    simp only [hd] at h
    simpa [im_eq_rinner] using h

theorem xOp_apply (f : 𝓢(ℝ, F)) (x : ℝ) : xOp f x = x • f x := by simp [xOp, shiftX_apply]

theorem pOp_apply (f : 𝓢(ℝ, F)) (x : ℝ) : pOp f x = (-Complex.I) • deriv f x := by
  simp [pOp, derivCLM_apply]

/-- Position is symmetric. -/
theorem ip_xOp (f g : 𝓢(ℝ, F)) : ip f (xOp g) = ip (xOp f) g := by
  unfold ip; congr 1; funext x
  rw [xOp_apply, xOp_apply, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right, inner_smul_left,
    Complex.conj_ofReal]

/-- Momentum is symmetric (integration by parts). -/
theorem ip_pOp (f g : 𝓢(ℝ, F)) : ip f (pOp g) = ip (pOp f) g := by
  unfold ip
  simp only [pOp_apply, inner_smul_right, inner_smul_left, integral_const_mul, cparts]
  simp

/-- The canonical rule: `x p − p x = i` (ħ = 1). -/
theorem canonical (f : 𝓢(ℝ, F)) :
    xOp (pOp f) + (-1 : ℂ) • pOp (xOp f) = (Complex.I * 1) • f := by
  ext x
  have hd : deriv (xOp f) x = f x + x • deriv f x := by
    have := (shiftX_hasDerivAt 0 f x).deriv; simpa [xOp] using this
  simp only [SchwartzMap.add_apply, smul_apply, xOp_apply, pOp_apply, hd]
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  module

/-- The pairing of a wave with itself is its size. -/
theorem ip_self (f : 𝓢(ℝ, F)) : ip f f = ((size f : ℝ) : ℂ) := by
  rw [ip, size, ← integral_complex_ofReal]; congr 1; funext x
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

theorem ip_xOp_self (f : 𝓢(ℝ, F)) : ip f (xOp f) = ((meanX f : ℝ) : ℂ) := by
  rw [ip, meanX, ← integral_complex_ofReal]; congr 1; funext x
  rw [xOp_apply, ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl

theorem ip_pOp_self (f : 𝓢(ℝ, F)) : ip f (pOp f) = ((meanK f : ℝ) : ℂ) := by
  have i1 : Integrable (fun x => ⟪f x, deriv f x⟫) := by
    simpa [derivCLM_apply] using integrable_cinner f (derivCLM ℝ F f)
  have hc := cparts f f
  have hconj : ∫ x, ⟪deriv f x, f x⟫ = (starRingEnd ℂ) (∫ x, ⟪f x, deriv f x⟫) := by
    rw [← integral_conj]; congr 1; funext x; rw [inner_conj_symm]
  have hre : (∫ x, ⟪f x, deriv f x⟫).re = 0 := by
    have := congrArg Complex.re hc
    rw [hconj, Complex.neg_re, Complex.conj_re] at this; linarith
  have him : (∫ x, ⟪f x, deriv f x⟫).im = meanK f := by
    have e := integral_im i1; simp only [RCLike.im_to_complex] at e; rw [← e]; rfl
  unfold ip
  simp only [pOp_apply, inner_smul_right, integral_const_mul]
  apply Complex.ext <;> simp [hre, him]

/-- Size is unchanged by a unit phase. -/
theorem size_phase (c : ℂ) (hc : ‖c‖ = 1) (f : 𝓢(ℝ, F)) : size (c • f) = size f := by
  unfold size; congr 1; funext x; rw [smul_apply, norm_smul, hc, one_mul]

theorem xOp_center (f : 𝓢(ℝ, F)) : xOp f + (-((meanX f : ℝ) : ℂ)) • f = shiftX (meanX f) f := by
  ext x; simp only [SchwartzMap.add_apply, smul_apply, xOp_apply, shiftX_apply]
  rw [← Complex.coe_smul, ← Complex.coe_smul]; push_cast; module

theorem pOp_center (f : 𝓢(ℝ, F)) :
    pOp f + (-((meanK f : ℝ) : ℂ)) • f = (-Complex.I) • shiftK (meanK f) f := by
  ext x; simp only [SchwartzMap.add_apply, smul_apply, pOp_apply, shiftK_apply]
  rw [smul_sub, smul_smul, sub_eq_add_neg]; congr 1
  rw [← neg_smul]; congr 1; linear_combination (-(meanK f : ℂ)) * Complex.I_sq
  
theorem spreadX_sq (f : 𝓢(ℝ, F)) : spreadX f ^ 2 = size (shiftX (meanX f) f) := by
  rw [spreadX, Real.sq_sqrt]; rfl; exact integral_nonneg fun _ => by positivity

theorem spreadK_sq (f : 𝓢(ℝ, F)) : spreadK f ^ 2 = size (shiftK (meanK f) f) := by
  rw [spreadK, Real.sq_sqrt]; rfl; exact integral_nonneg fun _ => by positivity

end RealityCheck.CalcUncertainty
