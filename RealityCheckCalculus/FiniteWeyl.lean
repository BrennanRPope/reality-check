import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Floor

/-!
# Calculus kit: uncertainty on a ring of N points (clock and shift)

Generic and theory-free. Weyl's finite model of position and momentum (Weyl 1927, Schwinger 1960): a wave is a
value at each of N points around a ring, `ZMod N → R` for any commutative ring `R`.

* `clock ζ` multiplies the value at point `j` by `ζ ^ j` (a position step, read as a phase) and `shiftBy n` moves
  every value `n` points round the ring (a momentum step). For any `ζ` with `ζ ^ N = 1`,
  `shiftBy n ∘ clock ζ = ζ ^ n • (clock ζ ∘ shiftBy n)` (`weyl_finite`), so with `ζ = ω ^ m`,
  shifting by `n` after clocking by `m` picks up the phase `ω ^ (m n)` (`weyl_finite_pow`). This is exact: it holds
  over any commutative ring, so on fractions whenever the root of unity is a fraction (N = 1 or 2, or N = 4 with
  Gaussian fractions, where ω = i).
* `weyl_line`: on the line, moving a wave by `t` after multiplying it by `e^{isx}` picks up `e^{ist}`. This is the
  Weyl form of the canonical rule `x p − p x = iħ` (ħ = 1), the form in which it is a statement about bounded
  steps (Stone–von Neumann).
* `phase_grid` and `weyl_ring`: with ω = e^{2πi/N} and grid spacing `a = √(2π/N)`, the finite phase `ω ^ (m n)` is exactly
  `e^{i (m a)(n a)}`, the line's phase at `s = m a`, `t = n a`. `phase_limit`: for any real `s` and `t`, the finite
  phases at the grid points nearest below `s` and `t` tend to `e^{ist}` as N grows (the spacing shrinks like
  `1/√N` while the ring's length `N a = √(2πN)` grows), so the line's rule is the limit of the ring's.
* `no_canonical`: no pair of N × N matrices over a field of characteristic zero has `X P − P X = c` with `c ≠ 0`
  (take traces: the left side has trace 0, the right `N c`). So the rule in its plain form never holds on finitely
  many points; only the Weyl form has a finite version.

Limits: this makes the commutation rule a limit of finite steps, in Weyl's form. It does not make the uncertainty
bound (spreads multiplying to at least ħ/2) one: on N points a wave on one point has no position spread, so the
bound fails at every N, and a proof that finite spreads approach the line's would need the sampled wave and its
discrete Fourier transform to approach the wave and its Fourier transform, which is not proved here.
-/

namespace RealityCheck.CalcFiniteWeyl

open Filter Topology

section Ring

variable {R : Type*} [CommRing R] {N : ℕ} [NeZero N]

/-- The clock: multiply the value at point `j` by `ζ ^ j`. -/
def clock (ζ : R) (f : ZMod N → R) : ZMod N → R := fun j => ζ ^ j.val * f j

/-- The shift: move every value `n` points round the ring. -/
def shiftBy (n : ℕ) (f : ZMod N → R) : ZMod N → R := fun j => f (j + n)

omit [NeZero N] in
theorem pow_mod_root (ζ : R) (h : ζ ^ N = 1) (k : ℕ) : ζ ^ (k % N) = ζ ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k N, pow_add, pow_mul, h, one_pow, mul_one]

/-- Weyl's rule on a ring of N points: shifting after clocking is clocking after shifting, times `ζ ^ n`. -/
theorem weyl_finite (ζ : R) (h : ζ ^ N = 1) (n : ℕ) (f : ZMod N → R) :
    shiftBy n (clock ζ f) = fun j => ζ ^ n * clock ζ (shiftBy n f) j := by
  funext j
  simp only [shiftBy, clock]
  rw [ZMod.val_add, ZMod.val_natCast, pow_mod_root ζ h, pow_add, pow_mod_root ζ h]
  ring

/-- With `ζ = ω ^ m`: shifting by `n` after clocking by `m` picks up `ω ^ (m n)`. -/
theorem weyl_finite_pow (ω : R) (h : ω ^ N = 1) (m n : ℕ) (f : ZMod N → R) :
    shiftBy n (clock (ω ^ m) f) = fun j => ω ^ (m * n) * clock (ω ^ m) (shiftBy n f) j := by
  rw [weyl_finite (ω ^ m) (by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]) n f, pow_mul]

/-- On finitely many points the plain rule `X P − P X = c` forces `c = 0`. -/
theorem no_canonical {K : Type*} [Field K] [CharZero K] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (X P : Matrix n n K) (c : K) (h : X * P - P * X = c • (1 : Matrix n n K)) : c = 0 := by
  have := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at this
  have hn : (Fintype.card n : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp this.symm).resolve_right hn

end Ring

section Line

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- Multiply a wave on the line by `e^{isx}` (a position step). -/
noncomputable def modulate (s : ℝ) (f : ℝ → F) : ℝ → F := fun x => Complex.exp (Complex.I * s * x) • f x

/-- Move a wave on the line by `t` (a momentum step). -/
def translate (t : ℝ) (f : ℝ → F) : ℝ → F := fun x => f (x + t)

/-- Weyl's rule on the line: moving by `t` after multiplying by `e^{isx}` picks up `e^{ist}`. -/
theorem weyl_line (s t : ℝ) (f : ℝ → F) :
    translate t (modulate s f) = fun x => Complex.exp (Complex.I * s * t) • modulate s (translate t f) x := by
  funext x
  simp only [translate, modulate, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

end Line

section Limit

/-- The ring's root of unity, `e^{2πi/N}`. -/
noncomputable def omega (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

/-- The grid spacing in position and in momentum, `√(2π/N)` (ħ = 1). -/
noncomputable def spacing (N : ℕ) : ℝ := √(2 * Real.pi / N)

theorem omega_pow (N : ℕ) (hN : 0 < N) : omega N ^ N = 1 := by
  rw [omega, ← Complex.exp_nat_mul]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℂ) * (2 * Real.pi * Complex.I / N) = 2 * Real.pi * Complex.I := by
    field_simp
  rw [this, Complex.exp_two_pi_mul_I]

theorem spacing_sq (N : ℕ) : spacing N ^ 2 = 2 * Real.pi / N := by
  rw [spacing, Real.sq_sqrt]; positivity

/-- The ring's phase is the line's phase at the grid points: `ω ^ (m n) = e^{i (m a)(n a)}`. -/
theorem phase_grid (N : ℕ) (m n : ℤ) :
    omega N ^ (m * n) = Complex.exp (Complex.I * ((m * spacing N : ℝ) : ℂ) * ((n * spacing N : ℝ) : ℂ)) := by
  rw [omega, ← Complex.exp_int_mul]
  congr 1
  have h : ((spacing N : ℝ) : ℂ) ^ 2 = 2 * Real.pi / N := by
    rw [← Complex.ofReal_pow, spacing_sq]; push_cast; ring
  push_cast
  linear_combination (Complex.I * m * n) * h.symm

/-- The ring with `ω = e^{2πi/N}`: shifting by `n` after clocking by `m` picks up exactly the line's phase at
`s = m a`, `t = n a`. -/
theorem weyl_ring (N : ℕ) [NeZero N] (m n : ℕ) (f : ZMod N → ℂ) :
    shiftBy n (clock (omega N ^ m) f) = fun j =>
      Complex.exp (Complex.I * ((m * spacing N : ℝ) : ℂ) * ((n * spacing N : ℝ) : ℂ)) *
        clock (omega N ^ m) (shiftBy n f) j := by
  rw [weyl_finite_pow (omega N) (omega_pow N (Nat.pos_of_ne_zero (NeZero.ne N))) m n f]
  have := phase_grid N m n
  push_cast at this ⊢
  rw [← this, ← zpow_natCast]; push_cast; rfl

theorem spacing_tendsto : Tendsto spacing atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => 2 * Real.pi / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h2
  exact h2

theorem spacing_pos (N : ℕ) (hN : 0 < N) : 0 < spacing N := by
  rw [spacing]; apply Real.sqrt_pos.mpr; positivity

/-- The grid point nearest below `s` tends to `s` as the ring grows. -/
theorem grid_tendsto (s : ℝ) : Tendsto (fun N => (⌊s / spacing N⌋ : ℝ) * spacing N) atTop (𝓝 s) := by
  have hlo : Tendsto (fun N => s - spacing N) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.sub spacing_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have ha := spacing_pos N hN
    have h1 := Int.lt_floor_add_one (s / spacing N)
    have : s < ((⌊s / spacing N⌋ : ℝ) + 1) * spacing N := by
      rwa [div_lt_iff₀ ha] at h1
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have ha := spacing_pos N hN
    have h1 := Int.floor_le (s / spacing N)
    rwa [le_div_iff₀ ha] at h1

/-- The line's rule is the limit of the ring's: for any `s` and `t`, the ring's phases at the grid points nearest
below them tend to `e^{ist}`. -/
theorem phase_limit (s t : ℝ) :
    Tendsto (fun N => omega N ^ (⌊s / spacing N⌋ * ⌊t / spacing N⌋)) atTop
      (𝓝 (Complex.exp (Complex.I * s * t))) := by
  simp only [phase_grid]
  have hs := (Complex.continuous_ofReal.tendsto s).comp (grid_tendsto s)
  have ht := (Complex.continuous_ofReal.tendsto t).comp (grid_tendsto t)
  have := (Complex.continuous_exp.tendsto _).comp (((tendsto_const_nhds (x := Complex.I)).mul hs).mul ht)
  convert this using 2
  simp [Function.comp]

end Limit

end RealityCheck.CalcFiniteWeyl
