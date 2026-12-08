import Mathlib.Analysis.InnerProductSpace.PiL2
import RealityCheckCalculus.Uncertainty
import RealityCheckCalculus.FiniteWeyl

/-!
# Calculus kit: the uncertainty bound as a limit of finite steps

Generic and theory-free. Position and momentum on a segment of `N` points (Schwinger 1960; the
central-difference momentum of numerical analysis), and the continuum uncertainty bound as the limit of
an exact bound that holds at every `N`.

* `robertson`: for any symmetric `A`, `B` on a complex inner product space and any real centres,
  `‖⟪ψ, (A B − B A) ψ⟫‖ ≤ 2 ‖(A − a) ψ‖ ‖(B − b) ψ‖` (Robertson 1929).
* The segment model `Seg F N`: a value in `F` at each of `N` points, zero beyond the ends; `pos a`
  multiplies the value at point `k` by `x_k = (k − N/2) a`; `up` and `dn` step one point up and down;
  `mom a = (−i/2a)(up − dn)`, the central difference. `up` and `dn` are adjoint (`up_dn_adj`), both
  `pos` and `mom` are symmetric, and `X P − P X = (i/2)(up + dn)` exactly, ends included (`ladder_comm`).
* `finite_heisenberg`: for every `N`, every spacing `a ≠ 0` and every wave,
  `|Re ⟪ψ, up ψ⟫| ≤ 2 ‖(X − x̄) ψ‖ ‖(P − k̄) ψ‖`. Exact, with no limit taken.
* `spike_no_spread` (bounding result, kept): a wave on one point has no position spread and
  `Re ⟪ψ, up ψ⟫ = 0`, so the plain bound `1 ≤ 2 σ_X σ_P` fails at every `N`. The finite statement carries
  `Re ⟪ψ, up ψ⟫` where the continuum has 1.
* Sampling (`samp`): a Schwartz wave `f` sampled as `√a · f(x_k)` with `a = √(2π/N)`, so the segment grows
  like `√N` while the spacing shrinks like `1/√N`. `riemann_limit` (Riemann sums of a function with an
  integrable derivative converge on the growing segment), `up_samp` (`‖up ψ_N − ψ_N‖ → 0`) and `mom_samp`
  (`‖P ψ_N − samp(−i f')‖ → 0`, using the second derivative inside and the wave's decay at the ends).
* `spreads_tendsto`: as `N` grows, the finite position and momentum spreads, taken about the wave's means,
  tend to `spreadX f` and `spreadK f`, and `Re ⟪ψ_N, up ψ_N⟫` tends to the wave's size.
* `heisenberg_limit`: for a wave of size 1 the finite bounds pass to the limit and give
  `1 ≤ 2 spreadX spreadK` (ħ = 1), the bound `CalcUncertainty.heisenberg` proves directly.

* `means_tendsto`: the segment's own averages `Re ⟪ψ_N, X ψ_N⟫` and `Re ⟪ψ_N, P ψ_N⟫` tend to the wave's
  means `meanX f` and `meanK f` (by sampled pairings, `inner_samp_tendsto`); `avgs_tendsto` divides by the
  length, as the segment itself would.
* `own_spreads_tendsto` and `heisenberg_limit_own`: for a wave of size 1, the finite spreads taken about
  the segment's own averages also tend to `spreadX f` and `spreadK f`, and the finite bounds about those
  centres pass to the same limit. Nothing in the limit uses the continuum's means.

Limits: the wave is Schwartz (smooth, fast decaying); rougher waves are not covered.
-/

namespace RealityCheck.CalcFiniteUncertainty

open Filter Topology MeasureTheory SchwartzMap

section Robertson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- Robertson's inequality: for symmetric `A`, `B` and any real centres `a`, `b`,
`‖⟪ψ, [A, B] ψ⟫‖ ≤ 2 ‖(A − a) ψ‖ ‖(B − b) ψ‖`. No linearity is needed. -/
theorem robertson (A B : E → E) (hA : ∀ u v, ⟪u, A v⟫ = ⟪A u, v⟫) (hB : ∀ u v, ⟪u, B v⟫ = ⟪B u, v⟫)
    (ψ : E) (a b : ℝ) :
    ‖⟪ψ, A (B ψ)⟫ - ⟪ψ, B (A ψ)⟫‖ ≤ 2 * (‖A ψ - (a : ℂ) • ψ‖ * ‖B ψ - (b : ℂ) • ψ‖) := by
  set u := A ψ - (a : ℂ) • ψ
  set v := B ψ - (b : ℂ) • ψ
  have key : ⟪ψ, A (B ψ)⟫ - ⟪ψ, B (A ψ)⟫ = ⟪u, v⟫ - ⟪v, u⟫ := by
    simp only [u, v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    rw [hA ψ (B ψ), hB ψ (A ψ), hA ψ ψ, hB ψ ψ]
    ring
  rw [key]
  calc ‖⟪u, v⟫ - ⟪v, u⟫‖ ≤ ‖⟪u, v⟫‖ + ‖⟪v, u⟫‖ := norm_sub_le _ _
    _ ≤ ‖u‖ * ‖v‖ + ‖v‖ * ‖u‖ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = 2 * (‖u‖ * ‖v‖) := by ring

/-- Momentum from a step up `S` and a step down `T` on a grid of spacing `c`: the central difference
`P = (−i / 2c)(S − T)`. -/
noncomputable def ladderP (S T : E →ₗ[ℂ] E) (c : ℝ) : E →ₗ[ℂ] E :=
  ((-Complex.I) / (2 * (c : ℂ))) • (S - T)

theorem ladderP_symm (S T : E →ₗ[ℂ] E) (c : ℝ) (hST : ∀ u v, ⟪u, S v⟫ = ⟪T u, v⟫) (u v : E) :
    ⟪u, ladderP S T c v⟫ = ⟪ladderP S T c u, v⟫ := by
  have hTS : ∀ u v, ⟪u, T v⟫ = ⟪S u, v⟫ := fun u v => by
    rw [← inner_conj_symm, ← hST, inner_conj_symm]
  simp only [ladderP, LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, hST, hTS, map_div₀, map_neg, Complex.conj_I, map_mul,
    Complex.conj_ofReal, map_ofNat]
  ring

/-- The ladder's commutator: if `X` is symmetric, `T` is `S`'s adjoint, and the steps move `X` by the
spacing (`X S − S X = −c S`, `X T − T X = c T`), then `⟪ψ, (X P − P X) ψ⟫ = i Re ⟪ψ, S ψ⟫`. -/
theorem ladder_comm (X S T : E →ₗ[ℂ] E) (c : ℝ) (hc : c ≠ 0)
    (hST : ∀ u v, ⟪u, S v⟫ = ⟪T u, v⟫)
    (hXS : ∀ ψ, X (S ψ) - S (X ψ) = (-(c : ℂ)) • S ψ) (hXT : ∀ ψ, X (T ψ) - T (X ψ) = (c : ℂ) • T ψ)
    (ψ : E) :
    ⟪ψ, X (ladderP S T c ψ)⟫ - ⟪ψ, ladderP S T c (X ψ)⟫ = Complex.I * ((⟪ψ, S ψ⟫).re : ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hcomm : X (ladderP S T c ψ) - ladderP S T c (X ψ) =
      (Complex.I / 2) • (S ψ + T ψ) := by
    simp only [ladderP, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub]
    rw [← smul_sub, sub_sub_sub_comm, hXS, hXT, smul_sub, smul_smul, smul_smul]
    have h1 : -Complex.I / (2 * (c : ℂ)) * -(c : ℂ) = Complex.I / 2 := by field_simp
    have h2 : -Complex.I / (2 * (c : ℂ)) * (c : ℂ) = -(Complex.I / 2) := by field_simp
    rw [h1, h2, neg_smul, sub_neg_eq_add, smul_add]
  have hT : ⟪ψ, T ψ⟫ = (starRingEnd ℂ) ⟪ψ, S ψ⟫ := by
    rw [← inner_conj_symm ψ (T ψ), ← hST]
  rw [← inner_sub_right, hcomm, inner_smul_right, inner_add_right, hT, Complex.add_conj]
  push_cast; ring

end Robertson

section Model

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- Waves on a segment of `N` points: an `F` value at each point, with the usual sum inner product. -/
abbrev Seg (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (N : ℕ) :=
  PiLp 2 (fun _ : Fin N => F)

variable {N : ℕ}

/-- The value at point `k`, and zero off the segment. -/
def cell (ψ : Seg F N) (k : ℕ) : F := if h : k < N then ψ ⟨k, h⟩ else 0

/-- The value at point `k − 1`, and zero at `k = 0` (off the segment). -/
def prev (ψ : Seg F N) : ℕ → F
  | 0 => 0
  | k + 1 => cell ψ k

theorem cell_fin (ψ : Seg F N) (j : Fin N) : cell ψ j.val = ψ j := by
  simp [cell, j.isLt]

theorem cell_out (ψ : Seg F N) (k : ℕ) (hk : N ≤ k) : cell ψ k = 0 := by
  simp [cell, not_lt.mpr hk]

theorem cell_add (ψ φ : Seg F N) (k : ℕ) : cell (ψ + φ) k = cell ψ k + cell φ k := by
  unfold cell; split_ifs <;> simp

theorem cell_smul (c : ℂ) (ψ : Seg F N) (k : ℕ) : cell (c • ψ) k = c • cell ψ k := by
  unfold cell; split_ifs <;> simp

theorem cell_sub (ψ φ : Seg F N) (k : ℕ) : cell (ψ - φ) k = cell ψ k - cell φ k := by
  unfold cell; split_ifs <;> simp

theorem prev_add (ψ φ : Seg F N) (k : ℕ) : prev (ψ + φ) k = prev ψ k + prev φ k := by
  cases k <;> simp [prev, cell_add]

theorem prev_smul (c : ℂ) (ψ : Seg F N) (k : ℕ) : prev (c • ψ) k = c • prev ψ k := by
  cases k <;> simp [prev, cell_smul]

/-- A sum over the segment's points, as a sum over `0, …, N − 1`. -/
theorem sum_seg (g : ℕ → ℂ) : ∑ j : Fin N, g j.val = ∑ k ∈ Finset.range N, g k :=
  Fin.sum_univ_eq_sum_range g N

theorem inner_seg (u v : Seg F N) : ⟪u, v⟫ = ∑ k ∈ Finset.range N, ⟪cell u k, cell v k⟫ := by
  rw [PiLp.inner_apply, ← sum_seg (fun k => ⟪cell u k, cell v k⟫)]
  simp only [cell_fin]

theorem norm_sq_seg (u : Seg F N) : ‖u‖ ^ 2 = ∑ k ∈ Finset.range N, ‖cell u k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rw [← Fin.sum_univ_eq_sum_range (fun k => ‖cell u k‖ ^ 2) N]
  simp only [cell_fin]

/-- A step up: the value at `k` becomes the value from `k + 1` (zero at the top end). -/
noncomputable def up : Seg F N →ₗ[ℂ] Seg F N where
  toFun ψ := WithLp.toLp 2 (fun j => cell ψ (j.val + 1))
  map_add' ψ φ := by ext j; simp [cell_add]
  map_smul' c ψ := by ext j; simp [cell_smul]

/-- A step down: the value at `k` becomes the value from `k − 1` (zero at the bottom end). -/
noncomputable def dn : Seg F N →ₗ[ℂ] Seg F N where
  toFun ψ := WithLp.toLp 2 (fun j => prev ψ j.val)
  map_add' ψ φ := by ext j; simp [prev_add]
  map_smul' c ψ := by ext j; simp [prev_smul]

/-- The grid: point `k` sits at `x_k = (k − N/2) a`. -/
noncomputable def grid (N : ℕ) (a : ℝ) (k : ℕ) : ℝ := ((k : ℝ) - N / 2) * a

/-- Position: multiply the value at point `k` by `x_k`. -/
noncomputable def pos (a : ℝ) : Seg F N →ₗ[ℂ] Seg F N where
  toFun ψ := WithLp.toLp 2 (fun j => ((grid N a j.val : ℝ) : ℂ) • ψ j)
  map_add' ψ φ := by ext j; simp [smul_add]
  map_smul' c ψ := by ext j; simp [smul_comm c]

/-- Momentum: the central difference `(−i/2a)(up − dn)`. -/
noncomputable def mom (a : ℝ) : Seg F N →ₗ[ℂ] Seg F N := ladderP up dn a

theorem cell_up (ψ : Seg F N) (k : ℕ) : cell (up ψ) k = cell ψ (k + 1) := by
  by_cases h1 : k < N
  · have e : (up ψ) ⟨k, h1⟩ = cell ψ (k + 1) := rfl
    conv_lhs => rw [cell, dite_eq_left h1]
    exact e
  · rw [cell_out _ _ (not_lt.mp h1), cell_out _ _ (by omega)]

theorem cell_dn (ψ : Seg F N) (k : ℕ) (hk : k < N) : cell (dn ψ) k = prev ψ k := by
  have e : (dn ψ) ⟨k, hk⟩ = prev ψ k := rfl
  conv_lhs => rw [cell, dite_eq_left hk]
  exact e

theorem cell_pos (a : ℝ) (ψ : Seg F N) (k : ℕ) :
    cell (pos a ψ) k = ((grid N a k : ℝ) : ℂ) • cell ψ k := by
  unfold cell; split_ifs <;> simp [pos]

theorem prev_pos (a : ℝ) (ψ : Seg F N) (k : ℕ) :
    prev (pos a ψ) k = ((grid N a k - a : ℝ) : ℂ) • prev ψ k := by
  cases k with
  | zero => simp [prev]
  | succ k => simp only [prev, cell_pos, grid]; push_cast; ring_nf

theorem up_dn_adj (u v : Seg F N) : ⟪u, up v⟫ = ⟪dn u, v⟫ := by
  rw [inner_seg, inner_seg]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', cell_up, cell_out v (M + 1) le_rfl, inner_zero_right,
    add_zero, cell_dn _ 0 (by omega)]
  simp only [prev, inner_zero_left, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [cell_up, cell_dn _ (k + 1) (by simp at hk; omega)]
  rfl

theorem pos_symm (a : ℝ) (u v : Seg F N) : ⟪u, pos a v⟫ = ⟪pos a u, v⟫ := by
  rw [inner_seg, inner_seg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cell_pos, cell_pos, inner_smul_right, inner_smul_left, Complex.conj_ofReal]

theorem pos_up (a : ℝ) (ψ : Seg F N) : pos a (up ψ) - up (pos a ψ) = (-(a : ℂ)) • up ψ := by
  ext j
  simp only [PiLp.sub_apply, PiLp.smul_apply]
  rw [← cell_fin, ← cell_fin (up (pos a ψ)), ← cell_fin (up ψ), cell_pos, cell_up, cell_up,
    cell_pos, ← sub_smul]
  congr 1; simp only [grid]; push_cast; ring

theorem pos_dn (a : ℝ) (ψ : Seg F N) : pos a (dn ψ) - dn (pos a ψ) = (a : ℂ) • dn ψ := by
  ext j
  simp only [PiLp.sub_apply, PiLp.smul_apply]
  rw [← cell_fin, ← cell_fin (dn (pos a ψ)), ← cell_fin (dn ψ), cell_pos, cell_dn _ _ j.isLt,
    cell_dn _ _ j.isLt, prev_pos, ← sub_smul]
  congr 1; push_cast; ring

theorem mom_eq (a : ℝ) : (mom a : Seg F N →ₗ[ℂ] Seg F N) = ladderP (up (F := F) (N := N)) dn a := by
  unfold mom; rfl

theorem mom_symm (a : ℝ) (u v : Seg F N) : ⟪u, mom a v⟫ = ⟪mom a u, v⟫ := by
  rw [mom_eq]; exact ladderP_symm (E := Seg F N) up dn a (fun u v => up_dn_adj u v) u v

/-- The exact uncertainty bound on `N` points, for every `N` and every grid spacing `a ≠ 0`:
`|Re ⟪ψ, up ψ⟫| ≤ 2 ‖(X − x̄) ψ‖ ‖(P − k̄) ψ‖` for any real centres `x̄`, `k̄`. -/
theorem finite_heisenberg (a : ℝ) (ha : a ≠ 0) (ψ : Seg F N) (xbar kbar : ℝ) :
    |(⟪ψ, up ψ⟫).re| ≤ 2 * (‖pos a ψ - (xbar : ℂ) • ψ‖ * ‖mom a ψ - (kbar : ℂ) • ψ‖) := by
  have h := robertson (E := Seg F N) (pos a) (mom a) (pos_symm a) (mom_symm a) ψ xbar kbar
  have hc := ladder_comm (E := Seg F N) (pos a) up dn a ha up_dn_adj (pos_up a) (pos_dn a) ψ
  rw [mom_eq] at h ⊢
  rw [hc] at h
  simpa [norm_mul, Complex.norm_real] using h

end Model

section Riemann

open CalcFiniteWeyl

/-- One cell of a Riemann sum: width times the value at the left end, against the integral over the
cell, differ by at most the width times the integral of `|h'|` over the cell. -/
theorem cell_riemann (h h' : ℝ → ℝ) (hd : ∀ x, HasDerivAt h (h' x) x) (hi : Integrable h)
    (hi' : Integrable h') (α a : ℝ) (ha : 0 ≤ a) :
    |a * h α - ∫ y in α..α + a, h y| ≤ a * ∫ y in α..α + a, |h' y| := by
  have hle : α ≤ α + a := by linarith
  have hb : ∀ y ∈ Set.uIoc α (α + a), ‖h y - h α‖ ≤ ∫ t in α..α + a, |h' t| := by
    intro y hy
    rw [Set.uIoc_of_le hle] at hy
    have hαy : α ≤ y := hy.1.le
    have e : ∫ t in α..y, h' t = h y - h α :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi'.intervalIntegrable
    rw [Real.norm_eq_abs, ← e]
    calc |∫ t in α..y, h' t| ≤ ∫ t in α..y, |h' t| :=
          intervalIntegral.abs_integral_le_integral_abs hαy
      _ ≤ ∫ t in α..α + a, |h' t| :=
        intervalIntegral.integral_mono_interval le_rfl hαy hy.2 (ae_of_all _ fun _ => abs_nonneg _)
          hi'.abs.intervalIntegrable
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have e2 : ∫ y in α..α + a, (h y - h α) = (∫ y in α..α + a, h y) - a * h α := by
    rw [intervalIntegral.integral_sub hi.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  rw [e2, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg ha] at hn
  rw [abs_sub_comm]; exact hn.trans_eq (mul_comm _ _)

/-- A whole Riemann sum with left ends `L + k a`, `k < n`, against the integral over `[L, L + n a]`. -/
theorem sum_riemann (h h' : ℝ → ℝ) (hd : ∀ x, HasDerivAt h (h' x) x) (hi : Integrable h)
    (hi' : Integrable h') (L a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    |a * ∑ k ∈ Finset.range n, h (L + k * a) - ∫ y in L..L + n * a, h y| ≤ a * ∫ y, |h' y| := by
  have hpt : ∀ k : ℕ, L + ((k : ℝ) + 1) * a = L + k * a + a := fun k => by ring
  have e1 := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => L + (k : ℝ) * a)
    (f := h) (μ := volume) (n := n) (fun k _ => hi.intervalIntegrable)
  have e2 := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => L + (k : ℝ) * a)
    (f := fun y => |h' y|) (μ := volume) (n := n) (fun k _ => hi'.abs.intervalIntegrable)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, hpt] at e1 e2
  rw [← e1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range n, (a * h (L + k * a) - ∫ y in L + k * a..L + k * a + a, h y)|
      ≤ ∑ k ∈ Finset.range n, |a * h (L + k * a) - ∫ y in L + k * a..L + k * a + a, h y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, a * ∫ y in L + k * a..L + k * a + a, |h' y| :=
        Finset.sum_le_sum fun k _ => cell_riemann h h' hd hi hi' _ a ha
    _ = a * ∫ y in L..L + n * a, |h' y| := by rw [← Finset.mul_sum, e2]
    _ ≤ a * ∫ y, |h' y| := by
        refine mul_le_mul_of_nonneg_left ?_ ha
        rw [intervalIntegral.integral_of_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
        exact setIntegral_le_integral hi'.abs (ae_of_all _ fun _ => abs_nonneg _)

theorem spacing_nonneg (N : ℕ) : 0 ≤ spacing N := Real.sqrt_nonneg _

/-- Half the segment's length, `(N/2) a = √(πN/2)`, grows without bound. -/
theorem half_length_tendsto : Tendsto (fun N : ℕ => (N : ℝ) / 2 * spacing N) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ => √(Real.pi / 2 * N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [spacing, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ N / 2), ← Real.sqrt_mul (by positivity)]
  congr 1; field_simp

/-- Riemann sums on the growing segment converge: `a ∑_{k<N} h(x_k) → ∫ h`, for `h` with an integrable
derivative. -/
theorem riemann_limit (h h' : ℝ → ℝ) (hd : ∀ x, HasDerivAt h (h' x) x) (hi : Integrable h)
    (hi' : Integrable h') :
    Tendsto (fun N : ℕ => spacing N * ∑ k ∈ Finset.range N, h (grid N (spacing N) k)) atTop
      (𝓝 (∫ y, h y)) := by
  have hR := half_length_tendsto
  have hL : Tendsto (fun N : ℕ => -((N : ℝ) / 2 * spacing N)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hR
  have hI := intervalIntegral_tendsto_integral hi hL hR
  have hC : Tendsto (fun N : ℕ => spacing N * ∫ y, |h' y|) atTop (𝓝 0) := by
    simpa using spacing_tendsto.mul_const (∫ y, |h' y|)
  have hE : Tendsto (fun N : ℕ => spacing N * ∑ k ∈ Finset.range N, h (grid N (spacing N) k) -
      ∫ y in -((N : ℝ) / 2 * spacing N)..(N : ℝ) / 2 * spacing N, h y) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) hC
    have := sum_riemann h h' hd hi hi' (-((N : ℝ) / 2 * spacing N)) (spacing N) (spacing_nonneg N) N
    have eg : ∀ k : ℕ, grid N (spacing N) k = -((N : ℝ) / 2 * spacing N) + k * spacing N := fun k => by
      simp only [grid]; ring
    have eu : -((N : ℝ) / 2 * spacing N) + N * spacing N = (N : ℝ) / 2 * spacing N := by ring
    rw [eu] at this
    rw [Real.norm_eq_abs]; simp only [eg]; exact this
  simpa using hE.add hI

end Riemann

section Sampling

open CalcFiniteWeyl CalcUncertainty

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

local notation "⟪" x ", " y "⟫ᵣ" => @inner ℝ _ _ x y

/-- A wave sampled on the segment of `N` points with spacing `a = √(2π/N)`: `√a · g(x_k)` at point `k`,
so that the sum of squares is the Riemann sum of `‖g‖²`. -/
noncomputable def samp (N : ℕ) (g : ℝ → F) : Seg F N :=
  WithLp.toLp 2 (fun j => ((√(spacing N) : ℝ) : ℂ) • g (grid N (spacing N) j.val))

theorem cell_samp (N : ℕ) (g : ℝ → F) (k : ℕ) (hk : k < N) :
    cell (samp N g) k = ((√(spacing N) : ℝ) : ℂ) • g (grid N (spacing N) k) := by
  have e : (samp N g) ⟨k, hk⟩ = ((√(spacing N) : ℝ) : ℂ) • g (grid N (spacing N) k) := rfl
  conv_lhs => rw [cell, dite_eq_left hk]
  exact e

theorem norm_samp_sq (N : ℕ) (g : ℝ → F) :
    ‖samp N g‖ ^ 2 = spacing N * ∑ k ∈ Finset.range N, ‖g (grid N (spacing N) k)‖ ^ 2 := by
  rw [norm_sq_seg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [cell_samp N g k (Finset.mem_range.mp hk), norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (spacing_nonneg N)]

/-- The sampled wave's length tends to the wave's: `‖samp g‖ → (∫ ‖g‖²)^{1/2}`. -/
theorem norm_samp_tendsto (g : 𝓢(ℝ, F)) :
    Tendsto (fun N => ‖samp N g‖) atTop (𝓝 (√(∫ x, ‖g x‖ ^ 2))) := by
  have hi' : Integrable (fun x => 2 * ⟪g x, deriv g x⟫ᵣ) := by
    simpa [derivCLM_apply] using (integrable_rinner g (derivCLM ℝ F g)).const_mul 2
  have h2 : Tendsto (fun N => ‖samp N g‖ ^ 2) atTop (𝓝 (∫ x, ‖g x‖ ^ 2)) := by
    simp only [norm_samp_sq]
    exact riemann_limit (fun x => ‖g x‖ ^ 2) _ (fun x => (g.hasDerivAt x).norm_sq)
      (integrable_norm_sq g) hi'
  have := (Real.continuous_sqrt.tendsto _).comp h2
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this

theorem samp_sub (N : ℕ) (g₁ g₂ : ℝ → F) :
    samp N (fun x => g₁ x - g₂ x) = samp N g₁ - samp N g₂ := by
  ext j; simp [samp, smul_sub]

theorem samp_smul (N : ℕ) (c : ℂ) (g : ℝ → F) : samp N (fun x => c • g x) = c • samp N g := by
  ext j; simp [samp, smul_comm c]

/-- Position on a sampled wave is the sampled `x · g`: `(X − m) samp g = samp ((x − m) g)`. -/
theorem pos_samp (N : ℕ) (m : ℝ) (f : 𝓢(ℝ, F)) :
    pos (spacing N) (samp N f) - (m : ℂ) • samp N f = samp N (shiftX m f) := by
  ext j
  simp only [samp, pos, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, PiLp.sub_apply,
    PiLp.smul_apply, shiftX_apply, ← Complex.coe_smul, smul_smul, ← sub_smul]
  congr 1; push_cast; ring

end Sampling

section Limit

open CalcFiniteWeyl CalcUncertainty

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ### Bounds on a Schwartz wave -/

/-- A bound on a Schwartz wave's size (its `(0, 0)` seminorm). -/
noncomputable def sup0 (g : 𝓢(ℝ, F)) : ℝ := SchwartzMap.seminorm ℝ 0 0 g

theorem norm_le_sup0 (g : 𝓢(ℝ, F)) (x : ℝ) : ‖g x‖ ≤ sup0 g := SchwartzMap.norm_le_seminorm ℝ g x

theorem sup0_nonneg (g : 𝓢(ℝ, F)) : 0 ≤ sup0 g := (norm_nonneg _).trans (norm_le_sup0 g 0)

theorem norm_deriv_le (g : 𝓢(ℝ, F)) (x : ℝ) : ‖deriv g x‖ ≤ sup0 (derivCLM ℝ F g) := by
  simpa [derivCLM_apply] using norm_le_sup0 (derivCLM ℝ F g) x

theorem lip (g : 𝓢(ℝ, F)) (x y : ℝ) : ‖g y - g x‖ ≤ sup0 (derivCLM ℝ F g) * |y - x| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ) (f := g)
    (fun z _ => g.differentiableAt) (fun z _ => norm_deriv_le g z) convex_univ (Set.mem_univ x)
    (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using this

/-- The central difference against the slope: `‖g(x+a) − g(x−a) − 2a g'(x)‖ ≤ 2 a² sup ‖g''‖`. -/
theorem central (g : 𝓢(ℝ, F)) (x a : ℝ) (ha : 0 ≤ a) :
    ‖g (x + a) - g (x - a) - a • ((2 : ℝ) • deriv g x)‖ ≤
      2 * a * sup0 (derivCLM ℝ F (derivCLM ℝ F g)) * a := by
  set M := sup0 (derivCLM ℝ F (derivCLM ℝ F g))
  set v := (2 : ℝ) • deriv g x
  let φ : ℝ → F := fun t => g (x + t) - g (x - t) - t • v
  have hφ : ∀ t, HasDerivAt φ (deriv g (x + t) + deriv g (x - t) - v) t := by
    intro t
    have h1 := (g.hasDerivAt (x + t)).comp_const_add x t
    have h2 := (g.hasDerivAt (x - t)).comp_const_sub x t
    have h3 := (hasDerivAt_id' t).smul_const v
    show HasDerivAt (fun t => g (x + t) - g (x - t) - t • v) _ t
    convert (h1.sub h2).sub h3 using 1
    rw [one_smul, sub_neg_eq_add]
  have hM : 0 ≤ M := sup0_nonneg _
  have hb : ∀ t ∈ Set.Ico 0 a, ‖deriv g (x + t) + deriv g (x - t) - v‖ ≤ 2 * a * M := by
    intro t ht
    have e : deriv g (x + t) + deriv g (x - t) - v =
        (deriv g (x + t) - deriv g x) + (deriv g (x - t) - deriv g x) := by
      simp only [v, two_smul]; abel
    have l1 : ‖deriv g (x + t) - deriv g x‖ ≤ M * |t| := by
      simpa [derivCLM_apply] using lip (derivCLM ℝ F g) x (x + t)
    have l2 : ‖deriv g (x - t) - deriv g x‖ ≤ M * |t| := by
      simpa [derivCLM_apply, abs_neg] using lip (derivCLM ℝ F g) x (x - t)
    have hta : |t| ≤ a := by rw [abs_of_nonneg ht.1]; exact ht.2.le
    rw [e]
    calc _ ≤ ‖deriv g (x + t) - deriv g x‖ + ‖deriv g (x - t) - deriv g x‖ := norm_add_le _ _
      _ ≤ M * |t| + M * |t| := add_le_add l1 l2
      _ ≤ 2 * a * M := by nlinarith
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ)
    (fun t _ => (hφ t).hasDerivWithinAt) hb a ⟨ha, le_rfl⟩
  simpa [φ] using this

/-- Decay: `t² ‖g t‖` is bounded (the `(2, 0)` seminorm). -/
theorem decay (g : 𝓢(ℝ, F)) (t : ℝ) : t ^ 2 * ‖g t‖ ≤ SchwartzMap.seminorm ℝ 2 0 g := by
  simpa [Real.norm_eq_abs, sq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℝ g 2 t

/-- Beyond the segment's ends (`|t| ≥ (N/2) a`) the wave is at most `C a² / π²`. -/
theorem edge_small (g : 𝓢(ℝ, F)) (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : (N : ℝ) / 2 * spacing N ≤ |t|) :
    ‖g t‖ ≤ SchwartzMap.seminorm ℝ 2 0 g * spacing N ^ 2 / Real.pi ^ 2 := by
  have ha : 0 < spacing N := spacing_pos N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ((N : ℝ) / 2 * spacing N) ^ 2 * spacing N ^ 2 = Real.pi ^ 2 := by
    rw [mul_pow, mul_assoc, spacing_sq]
    field_simp
  have ht2 : ((N : ℝ) / 2 * spacing N) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (by positivity) ht 2
  have hd := decay g t
  rw [le_div_iff₀ (by positivity)]
  calc ‖g t‖ * Real.pi ^ 2 = ((N : ℝ) / 2 * spacing N) ^ 2 * ‖g t‖ * spacing N ^ 2 := by
        rw [← key]; ring
    _ ≤ t ^ 2 * ‖g t‖ * spacing N ^ 2 := by gcongr
    _ ≤ SchwartzMap.seminorm ℝ 2 0 g * spacing N ^ 2 := by gcongr

/-! ### Sums with two edge terms -/

theorem sum_edges_sq (N m₁ m₂ : ℕ) (A B₁ B₂ : ℝ) :
    ∑ k ∈ Finset.range N, (A + (if k = m₁ then B₁ else 0) + (if k = m₂ then B₂ else 0)) ^ 2 ≤
      3 * (N * A ^ 2 + B₁ ^ 2 + B₂ ^ 2) := by
  have hk : ∀ k, (A + (if k = m₁ then B₁ else 0) + (if k = m₂ then B₂ else 0)) ^ 2 ≤
      3 * A ^ 2 + 3 * (if k = m₁ then B₁ ^ 2 else 0) + 3 * (if k = m₂ then B₂ ^ 2 else 0) := by
    intro k
    split_ifs <;> nlinarith [sq_nonneg (A - B₁), sq_nonneg (A - B₂), sq_nonneg (B₁ - B₂),
      sq_nonneg A, sq_nonneg B₁, sq_nonneg B₂]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq']
  have h1 : (if m₁ ∈ Finset.range N then B₁ ^ 2 else 0) ≤ B₁ ^ 2 := by
    split_ifs <;> nlinarith [sq_nonneg B₁]
  have h2 : (if m₂ ∈ Finset.range N then B₂ ^ 2 else 0) ≤ B₂ ^ 2 := by
    split_ifs <;> nlinarith [sq_nonneg B₂]
  nlinarith

theorem norm_sq_le_of_cells {N : ℕ} (w : Seg F N) (b : ℕ → ℝ) (h : ∀ k < N, ‖cell w k‖ ≤ b k) :
    ‖w‖ ^ 2 ≤ ∑ k ∈ Finset.range N, b k ^ 2 := by
  rw [norm_sq_seg]
  exact Finset.sum_le_sum fun k hk =>
    pow_le_pow_left₀ (norm_nonneg _) (h k (Finset.mem_range.mp hk)) 2

/-- If the squares are squeezed to zero, so are the lengths. -/
theorem tendsto_zero_of_sq (u c : ℕ → ℝ) (hu : ∀ N, 0 ≤ u N) (h : ∀ᶠ N in atTop, u N ^ 2 ≤ c N)
    (hc : Tendsto c atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  have h2 : Tendsto (fun N => u N ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun N => sq_nonneg _) h hc
  have := (Real.continuous_sqrt.tendsto 0).comp h2
  simpa [Function.comp_def, Real.sqrt_sq (hu _)] using this

theorem grid_succ (N : ℕ) (a : ℝ) (k : ℕ) : grid N a (k + 1) = grid N a k + a := by
  simp only [grid]; push_cast; ring

theorem grid_top (N : ℕ) (a : ℝ) (hN : 0 < N) : grid N a (N - 1) + a = (N : ℝ) / 2 * a := by
  simp only [grid]; rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem grid_bot (N : ℕ) (a : ℝ) (ha : 0 ≤ a) : (N : ℝ) / 2 * a ≤ |grid N a 0 - a| := by
  simp only [grid, Nat.cast_zero]
  rw [show (0 - (N : ℝ) / 2) * a - a = -((N : ℝ) / 2 * a + a) by ring, abs_neg,
    abs_of_nonneg (by positivity)]
  linarith

/-! ### The three limits -/

/-- One step up barely moves a sampled wave: `‖S ψ_N − ψ_N‖ → 0`. -/
theorem up_samp (f : 𝓢(ℝ, F)) :
    Tendsto (fun N => ‖up (samp N f) - samp N f‖) atTop (𝓝 0) := by
  set M0 := sup0 f
  set M1 := sup0 (derivCLM ℝ F f)
  refine tendsto_zero_of_sq _ (fun N => 3 * (2 * Real.pi * spacing N * M1 ^ 2 + spacing N * M0 ^ 2))
    (fun N => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    set a := spacing N
    set s := √a
    have ha : 0 < a := spacing_pos N hN
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = a := Real.sq_sqrt ha.le
    have hcells : ∀ k < N, ‖cell (up (samp N f) - samp N f) k‖ ≤
        s * a * M1 + (if k = N - 1 then s * M0 else 0) + (if k = 0 then 0 else 0) := by
      intro k hk
      rw [cell_sub, cell_up, cell_samp N f k hk]
      by_cases hk1 : k + 1 < N
      · rw [cell_samp N f (k + 1) hk1, grid_succ, ← smul_sub, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hs]
        have := lip f (grid N a k) (grid N a k + a)
        rw [add_sub_cancel_left, abs_of_nonneg ha.le] at this
        have h0 : (if k = N - 1 then s * M0 else 0) ≥ 0 := by
          split_ifs <;> [exact mul_nonneg hs (sup0_nonneg f); exact le_rfl]
        simp only [ite_self, add_zero]
        nlinarith [mul_le_mul_of_nonneg_left this hs]
      · rw [cell_out _ _ (by omega), zero_sub, norm_neg, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hs, ite_eq_left (by omega), ite_self, add_zero]
        have := mul_le_mul_of_nonneg_left (norm_le_sup0 f (grid N a k)) hs
        have : 0 ≤ s * a * M1 := mul_nonneg (mul_nonneg hs ha.le) (sup0_nonneg _)
        linarith
    refine (norm_sq_le_of_cells _ _ hcells).trans ((sum_edges_sq N (N - 1) 0 _ _ _).trans ?_)
    have hNa : (N : ℝ) * a ^ 2 = 2 * Real.pi := by
      rw [spacing_sq]; field_simp
    have e : (N : ℝ) * (s * a * M1) ^ 2 + (s * M0) ^ 2 + 0 ^ 2 =
        2 * Real.pi * a * M1 ^ 2 + a * M0 ^ 2 := by
      rw [show (N : ℝ) * (s * a * M1) ^ 2 = (N * a ^ 2) * s ^ 2 * M1 ^ 2 by ring,
        show (s * M0) ^ 2 = s ^ 2 * M0 ^ 2 by ring, hNa, hss]; ring
    rw [e]
  · have := ((spacing_tendsto.const_mul (2 * Real.pi)).mul_const (M1 ^ 2)).add
      (spacing_tendsto.mul_const (M0 ^ 2))
    simpa [mul_assoc] using this.const_mul 3

theorem cell_mom (a : ℝ) {N : ℕ} (ψ : Seg F N) (k : ℕ) (hk : k < N) :
    cell (mom a ψ) k = ((-Complex.I) / (2 * (a : ℂ))) • (cell ψ (k + 1) - prev ψ k) := by
  rw [mom_eq]
  simp only [ladderP, LinearMap.smul_apply, LinearMap.sub_apply, cell_smul, cell_sub, cell_up,
    cell_dn _ _ hk]

/-- The central difference on a sample, against the sampled slope. -/
theorem core_eq (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (u v w : F) :
    ‖((-Complex.I) / (2 * (a : ℂ))) • ((s : ℂ) • u - (s : ℂ) • v) - (s : ℂ) • ((-Complex.I) • w)‖ =
      s / (2 * a) * ‖u - v - a • ((2 : ℝ) • w)‖ := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : ((-Complex.I) / (2 * (a : ℂ))) • ((s : ℂ) • u - (s : ℂ) • v) - (s : ℂ) • ((-Complex.I) • w) =
      ((-Complex.I) / (2 * (a : ℂ)) * s) • (u - v - a • ((2 : ℝ) • w)) := by
    have hw : a • ((2 : ℝ) • w) = ((a : ℂ) * 2) • w := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul]; push_cast; ring_nf
    have hk : -Complex.I / (2 * (a : ℂ)) * s * ((a : ℂ) * 2) = s * -Complex.I := by
      field_simp
    rw [hw]
    simp only [smul_sub, smul_smul]
    rw [hk]
  rw [e, norm_smul]
  congr 1
  simp only [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha, abs_of_nonneg hs]
  norm_num; ring

/-- Momentum on a sampled wave tends to the sampled `−i g'`: `‖P ψ_N − samp(−i f')‖ → 0`. -/
theorem mom_samp (f : 𝓢(ℝ, F)) :
    Tendsto (fun N => ‖mom (spacing N) (samp N f) - samp N (fun x => (-Complex.I) • deriv f x)‖) atTop
      (𝓝 0) := by
  set M2 := sup0 (derivCLM ℝ F (derivCLM ℝ F f))
  set C := SchwartzMap.seminorm ℝ 2 0 f
  refine tendsto_zero_of_sq _
    (fun N => 3 * (2 * Real.pi * spacing N * M2 ^ 2 + 2 * (spacing N ^ 3 * (C / (2 * Real.pi ^ 2)) ^ 2)))
    (fun N => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    set a := spacing N
    set s := √a
    have ha : 0 < a := spacing_pos N hN
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = a := Real.sq_sqrt ha.le
    set κ : ℂ := (-Complex.I) / (2 * (a : ℂ))
    have hκ : ‖κ‖ = 1 / (2 * a) := by
      simp only [κ, norm_div, norm_neg, Complex.norm_I, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha]; norm_num
    set E := s / (2 * a) * (C * a ^ 2 / Real.pi ^ 2)
    have hE : 0 ≤ E := by
      have : 0 ≤ C := by positivity
      positivity
    have hedge : ∀ t, (N : ℝ) / 2 * a ≤ |t| → ‖κ • ((s : ℂ) • f t)‖ ≤ E := by
      intro t ht
      rw [norm_smul, norm_smul, hκ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
      have := edge_small f N hN t ht
      calc 1 / (2 * a) * (s * ‖f t‖) = s / (2 * a) * ‖f t‖ := by ring
        _ ≤ E := mul_le_mul_of_nonneg_left this (by positivity)
    have hcells : ∀ k < N, ‖cell (mom a (samp N f) - samp N (fun x => (-Complex.I) • deriv f x)) k‖ ≤
        s * a * M2 + (if k = N - 1 then E else 0) + (if k = 0 then E else 0) := by
      intro k hk
      set x := grid N a k
      rw [cell_sub, cell_mom a _ k hk, cell_samp N _ k hk]
      set C1 := cell (samp N f) (k + 1)
      set C2 := prev (samp N f) k
      have split : κ • (C1 - C2) - (s : ℂ) • ((-Complex.I) • deriv f x) =
          (κ • ((s : ℂ) • f (x + a) - (s : ℂ) • f (x - a)) - (s : ℂ) • ((-Complex.I) • deriv f x)) -
            κ • ((s : ℂ) • f (x + a) - C1) + κ • ((s : ℂ) • f (x - a) - C2) := by
        simp only [smul_sub]; abel
      rw [split]
      have hcore : ‖κ • ((s : ℂ) • f (x + a) - (s : ℂ) • f (x - a)) -
          (s : ℂ) • ((-Complex.I) • deriv f x)‖ ≤ s * a * M2 := by
        rw [core_eq a s ha hs]
        have := central f x a ha.le
        calc s / (2 * a) * ‖f (x + a) - f (x - a) - a • ((2 : ℝ) • deriv f x)‖
            ≤ s / (2 * a) * (2 * a * M2 * a) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = s * a * M2 := by field_simp
      have h1 : ‖κ • ((s : ℂ) • f (x + a) - C1)‖ ≤ if k = N - 1 then E else 0 := by
        by_cases hk1 : k + 1 < N
        · rw [ite_eq_right (by omega)]
          simp only [C1]; rw [cell_samp N f (k + 1) hk1, grid_succ, sub_self, smul_zero, norm_zero]
        · rw [ite_eq_left (by omega)]
          simp only [C1]; rw [cell_out _ _ (by omega), sub_zero]
          apply hedge
          have hk' : k = N - 1 := by omega
          rw [show x + a = (N : ℝ) / 2 * a by simp only [x, hk']; exact grid_top N a hN,
            abs_of_nonneg (by positivity)]
      have h2 : ‖κ • ((s : ℂ) • f (x - a) - C2)‖ ≤ if k = 0 then E else 0 := by
        rcases k with _ | j
        · rw [ite_eq_left rfl]
          simp only [C2, prev, sub_zero]
          exact hedge _ (grid_bot N a ha.le)
        · rw [ite_eq_right (by omega)]
          simp only [C2, prev]
          rw [cell_samp N f j (by omega)]
          have : x - a = grid N a j := by simp only [x]; rw [grid_succ]; ring
          rw [this, sub_self, smul_zero, norm_zero]
      calc _ ≤ ‖κ • ((s : ℂ) • f (x + a) - (s : ℂ) • f (x - a)) - (s : ℂ) • ((-Complex.I) • deriv f x) -
              κ • ((s : ℂ) • f (x + a) - C1)‖ + ‖κ • ((s : ℂ) • f (x - a) - C2)‖ := norm_add_le _ _
        _ ≤ (‖κ • ((s : ℂ) • f (x + a) - (s : ℂ) • f (x - a)) - (s : ℂ) • ((-Complex.I) • deriv f x)‖ +
              ‖κ • ((s : ℂ) • f (x + a) - C1)‖) + ‖κ • ((s : ℂ) • f (x - a) - C2)‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ _ := by gcongr
    refine (norm_sq_le_of_cells _ _ hcells).trans ((sum_edges_sq N (N - 1) 0 _ _ _).trans ?_)
    have hNa : (N : ℝ) * a ^ 2 = 2 * Real.pi := by
      rw [spacing_sq]; field_simp
    have hE2 : E ^ 2 = a ^ 3 * (C / (2 * Real.pi ^ 2)) ^ 2 := by
      simp only [E]
      rw [show (s / (2 * a) * (C * a ^ 2 / Real.pi ^ 2)) ^ 2 = s ^ 2 * a ^ 2 * (C / (2 * Real.pi ^ 2)) ^ 2 by
        field_simp, hss]; ring
    have e : (N : ℝ) * (s * a * M2) ^ 2 + E ^ 2 + E ^ 2 =
        2 * Real.pi * a * M2 ^ 2 + 2 * (a ^ 3 * (C / (2 * Real.pi ^ 2)) ^ 2) := by
      rw [show (N : ℝ) * (s * a * M2) ^ 2 = (N * a ^ 2) * s ^ 2 * M2 ^ 2 by ring, hNa, hss, hE2]; ring
    rw [e]
  · have h3 : Tendsto (fun N => spacing N ^ 3) atTop (𝓝 0) := by
      simpa using spacing_tendsto.pow 3
    have := ((spacing_tendsto.const_mul (2 * Real.pi)).mul_const (M2 ^ 2)).add
      ((h3.mul_const ((C / (2 * Real.pi ^ 2)) ^ 2)).const_mul 2)
    simpa [mul_assoc] using this.const_mul 3

end Limit

section Assembly

open CalcFiniteWeyl CalcUncertainty

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

theorem norm_samp_sq_tendsto (g : 𝓢(ℝ, F)) :
    Tendsto (fun N => ‖samp N g‖ ^ 2) atTop (𝓝 (∫ x, ‖g x‖ ^ 2)) := by
  have h := norm_samp_tendsto g
  have := h.pow 2
  rwa [Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)] at this

/-- The momentum spread's target, sampled: `samp(−i (f' − i k f)) = samp(−i f') − k samp f`. -/
theorem samp_shiftK (N : ℕ) (k : ℝ) (f : 𝓢(ℝ, F)) :
    samp N (⇑((-Complex.I) • shiftK k f)) =
      samp N (fun x => (-Complex.I) • deriv f x) - (k : ℂ) • samp N f := by
  rw [← samp_smul, ← samp_sub]
  congr 1; funext x
  simp only [smul_apply, shiftK_apply, smul_sub, smul_smul]
  congr 2
  ring_nf; rw [Complex.I_sq]; ring

/-- **The finite spreads approach the continuum's.** Sample a Schwartz wave `f` on `N` points with
spacing `√(2π/N)`. Then, as `N` grows, the position spread `‖(X − x̄) ψ_N‖` tends to `spreadX f`, the
momentum spread `‖(P − k̄) ψ_N‖` tends to `spreadK f` (centres at the wave's means `x̄`, `k̄`), and
`Re ⟪ψ_N, S ψ_N⟫` tends to the wave's size. -/
theorem spreads_tendsto (f : 𝓢(ℝ, F)) :
    Tendsto (fun N => ‖pos (spacing N) (samp N f) - (meanX f : ℂ) • samp N f‖) atTop
        (𝓝 (spreadX f)) ∧
      Tendsto (fun N => ‖mom (spacing N) (samp N f) - (meanK f : ℂ) • samp N f‖) atTop
        (𝓝 (spreadK f)) ∧
      Tendsto (fun N => (⟪samp N f, up (samp N f)⟫).re) atTop (𝓝 (size f)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [pos_samp]
    exact norm_samp_tendsto (shiftX (meanX f) f)
  · set gK : 𝓢(ℝ, F) := (-Complex.I) • shiftK (meanK f) f
    have hK : Tendsto (fun N => ‖samp N gK‖) atTop (𝓝 (spreadK f)) := by
      have h := norm_samp_tendsto gK
      have e : (∫ x, ‖gK x‖ ^ 2) = ∫ x, ‖shiftK (meanK f) f x‖ ^ 2 := by
        congr 1; funext x
        simp [gK, norm_smul]
      rwa [e] at h
    have hd : Tendsto (fun N => ‖mom (spacing N) (samp N f) - (meanK f : ℂ) • samp N f‖ -
        ‖samp N gK‖) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N => ?_) (mom_samp f)
      rw [Real.norm_eq_abs]
      refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
      rw [samp_shiftK]
      congr 1; abel
    simpa using hd.add hK
  · have hn := norm_samp_sq_tendsto f
    have hd : Tendsto (fun N => (⟪samp N f, up (samp N f)⟫).re - ‖samp N f‖ ^ 2) atTop (𝓝 0) := by
      have hb : Tendsto (fun N => ‖samp N f‖ * ‖up (samp N f) - samp N f‖) atTop (𝓝 0) := by
        simpa using (norm_samp_tendsto f).mul (up_samp f)
      refine squeeze_zero_norm (fun N => ?_) hb
      have e : (⟪samp N f, up (samp N f)⟫).re - ‖samp N f‖ ^ 2 =
          (⟪samp N f, up (samp N f) - samp N f⟫).re := by
        rw [inner_sub_right, Complex.sub_re, ← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
      rw [e, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    simpa [size] using hd.add hn

/-- **The uncertainty bound as a limit of finite steps.** For a Schwartz wave of size 1, the exact
finite bounds `|Re ⟪ψ_N, S ψ_N⟫| ≤ 2 σ_X,N σ_P,N` (`finite_heisenberg`, one for each `N`) pass to the limit
and give the continuum bound `1 ≤ 2 spreadX spreadK` (ħ = 1). -/
theorem heisenberg_limit (f : 𝓢(ℝ, F)) (h : size f = 1) : 1 ≤ 2 * (spreadX f * spreadK f) := by
  obtain ⟨hx, hp, hr⟩ := spreads_tendsto f
  rw [h] at hr
  have hl : Tendsto (fun N => |(⟪samp N f, up (samp N f)⟫).re|) atTop (𝓝 |(1 : ℝ)|) :=
    (continuous_abs.tendsto _).comp hr
  have hrhs := (hx.mul hp).const_mul 2
  have := le_of_tendsto_of_tendsto hl hrhs (by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact finite_heisenberg (spacing N) (spacing_pos N hN).ne' (samp N f) (meanX f) (meanK f))
  simpa using this

/-- A wave on one point. -/
noncomputable def spike (N : ℕ) (s : F) : Seg F N :=
  WithLp.toLp 2 (fun j => if j.val = 0 then s else 0)

theorem cell_spike (N : ℕ) (hN : 0 < N) (s : F) (k : ℕ) :
    cell (spike N s) k = if k = 0 then s else 0 := by
  by_cases hk : k < N
  · have e : (spike N s) ⟨k, hk⟩ = if k = 0 then s else 0 := rfl
    conv_lhs => rw [cell, dite_eq_left hk]
    exact e
  · rw [cell_out _ _ (not_lt.mp hk), ite_eq_right (by omega)]

/-- **Bounding result: the plain bound fails at every `N`.** On a wave sitting on one point there is no
position spread and `Re ⟪ψ, S ψ⟫ = 0`, so `1 ≤ 2 σ_X σ_P` fails on every finite segment; only the
finite form with `Re ⟪ψ, S ψ⟫` in place of 1 holds exactly, and it reaches 1 only in the limit. -/
theorem spike_no_spread (N : ℕ) (hN : 0 < N) (a : ℝ) (s : F) (hs : ‖s‖ = 1) :
    ‖spike N s‖ = 1 ∧ (⟪spike N s, up (spike N s)⟫).re = 0 ∧
      ‖pos a (spike N s) - ((grid N a 0 : ℝ) : ℂ) • spike N s‖ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h2 : ‖spike N s‖ ^ 2 = 1 := by
      rw [norm_sq_seg]
      simp only [cell_spike N hN, apply_ite (fun v : F => ‖v‖ ^ 2), norm_zero, hs]
      simp [Finset.sum_ite_eq', hN]
    nlinarith [norm_nonneg (spike N s)]
  · rw [inner_seg]
    simp [cell_up, cell_spike N hN]
  · have h2 : ‖pos a (spike N s) - ((grid N a 0 : ℝ) : ℂ) • spike N s‖ ^ 2 = 0 := by
      rw [norm_sq_seg]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [cell_sub, cell_pos, cell_smul, cell_spike N hN, ← sub_smul]
      split_ifs with hk
      · subst hk; simp
      · simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h2

end Assembly

section Means

open CalcFiniteWeyl CalcUncertainty

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y
local notation "⟪" x ", " y "⟫ᵣ" => @inner ℝ _ _ x y

theorem samp_add (N : ℕ) (g₁ g₂ : ℝ → F) :
    samp N (fun x => g₁ x + g₂ x) = samp N g₁ + samp N g₂ := by
  ext j; simp [samp, smul_add]

/-- Sampled pairings tend to the wave's pairing: `Re ⟪samp f, samp g⟫ → ∫ Re ⟪f, g⟫`. -/
theorem inner_samp_tendsto (f g : 𝓢(ℝ, F)) :
    Tendsto (fun N => (⟪samp N f, samp N g⟫).re) atTop (𝓝 (∫ x, ⟪f x, g x⟫ᵣ)) := by
  have hs : Tendsto (fun N => (‖samp N (f + g)‖ ^ 2 - ‖samp N f‖ ^ 2 - ‖samp N g‖ ^ 2) / 2) atTop
      (𝓝 ((size (f + g) - size f - size g) / 2)) :=
    (((norm_samp_sq_tendsto (f + g)).sub (norm_samp_sq_tendsto f)).sub
      (norm_samp_sq_tendsto g)).div_const 2
  have e1 : (size (f + g) - size f - size g) / 2 = ∫ x, ⟪f x, g x⟫ᵣ := by
    rw [size_add]; ring
  have e2 : ∀ N, (‖samp N (f + g)‖ ^ 2 - ‖samp N f‖ ^ 2 - ‖samp N g‖ ^ 2) / 2 =
      (⟪samp N f, samp N g⟫).re := by
    intro N
    have : samp N (⇑(f + g)) = samp N f + samp N g := by
      rw [← samp_add]; congr 1
    rw [this, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]; ring
  rw [e1] at hs
  simpa only [e2] using hs

theorem pos_samp_zero (N : ℕ) (f : 𝓢(ℝ, F)) : pos (spacing N) (samp N f) = samp N (xOp f) := by
  simpa [xOp] using pos_samp N 0 f

theorem meanX_eq (f : 𝓢(ℝ, F)) : (∫ x, ⟪f x, xOp f x⟫ᵣ) = meanX f := by
  unfold meanX; congr 1; funext x
  rw [xOp_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem meanK_eq (f : 𝓢(ℝ, F)) : (∫ x, ⟪f x, pOp f x⟫ᵣ) = meanK f := by
  unfold meanK; congr 1; funext x
  rw [pOp_apply, im_eq_rinner]

/-- **The finite averages approach the wave's.** Sample a Schwartz wave `f` on `N` points. Then
`Re ⟪ψ_N, X ψ_N⟫ → meanX f` and `Re ⟪ψ_N, P ψ_N⟫ → meanK f` as `N` grows. -/
theorem means_tendsto (f : 𝓢(ℝ, F)) :
    Tendsto (fun N => (⟪samp N f, pos (spacing N) (samp N f)⟫).re) atTop (𝓝 (meanX f)) ∧
      Tendsto (fun N => (⟪samp N f, mom (spacing N) (samp N f)⟫).re) atTop (𝓝 (meanK f)) := by
  refine ⟨?_, ?_⟩
  · simp only [pos_samp_zero]
    rw [← meanX_eq]
    exact inner_samp_tendsto f (xOp f)
  · have hp : Tendsto (fun N => (⟪samp N f, samp N (pOp f)⟫).re) atTop (𝓝 (meanK f)) := by
      rw [← meanK_eq]; exact inner_samp_tendsto f (pOp f)
    have e : ∀ N, samp N (⇑(pOp f)) = samp N (fun x => (-Complex.I) • deriv f x) := by
      intro N; congr 1
    have hb : Tendsto (fun N => ‖samp N f‖ *
        ‖mom (spacing N) (samp N f) - samp N (fun x => (-Complex.I) • deriv f x)‖) atTop
        (𝓝 0) := by
      simpa using (norm_samp_tendsto f).mul (mom_samp f)
    have hd : Tendsto (fun N => (⟪samp N f, mom (spacing N) (samp N f)⟫).re -
        (⟪samp N f, samp N (pOp f)⟫).re) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N => ?_) hb
      rw [e, ← Complex.sub_re, ← inner_sub_right, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    simpa using hd.add hp

/-- The averages divided by the length, as the segment itself would compute them. -/
theorem avgs_tendsto (f : 𝓢(ℝ, F)) (h : size f ≠ 0) :
    Tendsto (fun N => (⟪samp N f, pos (spacing N) (samp N f)⟫).re / ‖samp N f‖ ^ 2) atTop
        (𝓝 (meanX f / size f)) ∧
      Tendsto (fun N => (⟪samp N f, mom (spacing N) (samp N f)⟫).re / ‖samp N f‖ ^ 2) atTop
        (𝓝 (meanK f / size f)) :=
  ⟨(means_tendsto f).1.div (norm_samp_sq_tendsto f) h,
    (means_tendsto f).2.div (norm_samp_sq_tendsto f) h⟩

/-- Moving the centre by a vanishing amount doesn't change the limit of a spread. -/
theorem recentre {E : ℕ → Type*} [∀ N, NormedAddCommGroup (E N)] [∀ N, InnerProductSpace ℂ (E N)]
    (u v : ∀ N, E N)
    (c : ℕ → ℝ) (m s L : ℝ) (hc : Tendsto c atTop (𝓝 m))
    (hv : Tendsto (fun N => ‖v N‖) atTop (𝓝 s))
    (hu : Tendsto (fun N => ‖u N - (m : ℂ) • v N‖) atTop (𝓝 L)) :
    Tendsto (fun N => ‖u N - (c N : ℂ) • v N‖) atTop (𝓝 L) := by
  have hb : Tendsto (fun N => |c N - m| * ‖v N‖) atTop (𝓝 0) := by
    simpa using ((hc.sub_const m).abs).mul hv
  have hd : Tendsto (fun N => ‖u N - (c N : ℂ) • v N‖ - ‖u N - (m : ℂ) • v N‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) hb
    rw [Real.norm_eq_abs]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [show u N - (c N : ℂ) • v N - (u N - (m : ℂ) • v N) = ((m - c N : ℝ) : ℂ) • v N by
      push_cast; rw [sub_smul]; abel]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  simpa using hd.add hu

/-- **The segment's own spreads approach the wave's.** For a wave of size 1, centre each finite
spread at the segment's own average (worked out on the `N` points); the spreads still tend to
`spreadX f` and `spreadK f`. -/
theorem own_spreads_tendsto (f : 𝓢(ℝ, F)) (h : size f = 1) :
    Tendsto (fun N => ‖pos (spacing N) (samp N f) -
        (((⟪samp N f, pos (spacing N) (samp N f)⟫).re / ‖samp N f‖ ^ 2 : ℝ) : ℂ) • samp N f‖)
        atTop (𝓝 (spreadX f)) ∧
      Tendsto (fun N => ‖mom (spacing N) (samp N f) -
        (((⟪samp N f, mom (spacing N) (samp N f)⟫).re / ‖samp N f‖ ^ 2 : ℝ) : ℂ) • samp N f‖)
        atTop (𝓝 (spreadK f)) := by
  have h0 : size f ≠ 0 := by rw [h]; norm_num
  obtain ⟨hx, hk⟩ := avgs_tendsto f h0
  rw [h, div_one] at hx hk
  obtain ⟨sx, sk, -⟩ := spreads_tendsto f
  exact ⟨recentre (fun N => pos (spacing N) (samp N f)) (fun N => samp N f) _ _ _ _ hx
      (norm_samp_tendsto f) sx,
    recentre (fun N => mom (spacing N) (samp N f)) (fun N => samp N f) _ _ _ _ hk
      (norm_samp_tendsto f) sk⟩

/-- **The bound as a limit, with the segment's own centres.** Each finite bound is taken about the
averages the segment itself works out on its `N` points; the limit is still `1 ≤ 2 spreadX spreadK`. -/
theorem heisenberg_limit_own (f : 𝓢(ℝ, F)) (h : size f = 1) :
    1 ≤ 2 * (spreadX f * spreadK f) := by
  obtain ⟨hx, hp⟩ := own_spreads_tendsto f h
  obtain ⟨-, -, hr⟩ := spreads_tendsto f
  rw [h] at hr
  have hl : Tendsto (fun N => |(⟪samp N f, up (samp N f)⟫).re|) atTop (𝓝 |(1 : ℝ)|) :=
    (continuous_abs.tendsto _).comp hr
  have hrhs := (hx.mul hp).const_mul 2
  have := le_of_tendsto_of_tendsto hl hrhs (by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact finite_heisenberg (spacing N) (spacing_pos N hN).ne' (samp N f) _ _)
  simpa using this

end Means

end RealityCheck.CalcFiniteUncertainty
