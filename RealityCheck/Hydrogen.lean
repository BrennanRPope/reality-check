import RealityCheck.Derive

/-!
# A shared kit: hydrogen's levels, from Bohr's orbits and from Schrödinger's radial equation

Everything here is in atomic units (the electron's mass, the Coulomb strength e²/4πε₀ and ħ all 1, energies in
hartrees), with rational numbers. Hydrogen's levels are then `level i = −1/(2(i+1)²)` (level `i` is n = i + 1);
a theory sets its own scale, and goal Q7 is about ratios, so the scale doesn't matter there.

- `level_steps`, `level_neg`, `level_crowd`, `level_ratio`: the levels rise in steps, are all below zero, crowd
  up to zero, and their gaps from the ground level follow 1 − 1/n² exactly. Plain arithmetic once the levels are
  known.
- **Bohr (1913)**: an orbit is a circle of radius r at speed v on which the Coulomb pull is the centripetal force,
  m·v²/r = k/r², and the angular momentum is a whole number of ħ, m·v·r = n·ħ. `bohr_energy` solves the two
  conditions: v = k/(nħ), r = n²ħ²/(mk), and the energy m·v²/2 − k/r is −m·k²/(2n²ħ²). `bohrBound` is the set of
  energies of such orbits, and `bohrBound_iff` proves it is exactly the levels.
- **Schrödinger (1926)**: for angular momentum ℓ and energy E = −κ²/2 < 0, the radial equation
  −u''/2 + (ℓ(ℓ+1)/(2ρ²) − 1/ρ)·u = E·u, after the substitution u = ρ^(ℓ+1)·e^(−κρ)·Σ cₖρᵏ, holds exactly when the
  coefficients obey (k+1)(k+2ℓ+2)·cₖ₊₁ = 2(κ(k+ℓ+1) − 1)·cₖ (`RadialRec`). A bound state is one whose series is a
  nonzero polynomial: a series that runs on grows like e^(2κρ) and can't be normalized. That last step is the
  textbook argument (Schrödinger 1926; Pauling and Wilson 1935, §16) and is not proved here, nor is the
  substitution that turns the equation into the recurrence (matching powers of ρ). `schrodingerBound_iff` proves
  the energies with a polynomial solution are exactly the levels: the series stops only if κ(k+ℓ+1) = 1 for some k.

Known physics and mathematics; the kit hands over no model and meets no target by itself.
-/

namespace RealityCheck.Hydrogen

/-- Hydrogen's level `i` (n = i + 1) in hartrees: −1/(2n²). -/
def level (i : Nat) : Rat := -1 / (2 * (((i : Int) : Rat) + 1) * (((i : Int) : Rat) + 1))

theorem natRat_nonneg (i : Nat) : (0 : Rat) ≤ ((i : Int) : Rat) := by
  have : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg i
  exact Rat.intCast_nonneg.mpr this

theorem natRat_succ (i : Nat) : (((i + 1 : Nat) : Int) : Rat) = ((i : Int) : Rat) + 1 := by
  simp [Int.natCast_add]

/-- `level i · 2n² = −1`. -/
theorem level_mul (i : Nat) :
    level i * (2 * (((i : Int) : Rat) + 1) * (((i : Int) : Rat) + 1)) = -1 := by
  unfold level
  have h := natRat_nonneg i
  have hpos : (2 * (((i : Int) : Rat) + 1) * (((i : Int) : Rat) + 1)) ≠ 0 := by
    have : (0 : Rat) < 2 * (((i : Int) : Rat) + 1) * (((i : Int) : Rat) + 1) := by
      have a : (0 : Rat) < ((i : Int) : Rat) + 1 := by grind
      have := Rat.mul_pos a a
      grind
    grind
  exact Rat.div_mul_cancel hpos

/-- Compare two numbers by multiplying both by the same positive number. -/
theorem lt_of_mul_lt {x y P : Rat} (hP : 0 < P) (h : x * P < y * P) : x < y :=
  (Rat.mul_lt_mul_right hP).mp h

theorem sq_pos' (a : Rat) (h : 0 ≤ a) : (0 : Rat) < 2 * (a + 1) * (a + 1) := by
  have a1 : (0 : Rat) < a + 1 := by grind
  have := Rat.mul_pos (Rat.mul_pos (by decide : (0 : Rat) < 2) a1) a1
  exact this

theorem level_neg (i : Nat) : level i < 0 := by
  have h := level_mul i
  have hP := sq_pos' _ (natRat_nonneg i)
  refine lt_of_mul_lt hP ?_
  rw [h]; grind

theorem level_steps (i : Nat) : level i < level (i + 1) := by
  have h1 := level_mul i
  have h2 := level_mul (i + 1)
  rw [natRat_succ] at h2
  have h0 := natRat_nonneg i
  have hP := sq_pos' _ h0
  have hQ := sq_pos' _ (show (0 : Rat) ≤ ((i : Int) : Rat) + 1 by grind)
  have hPQ : 2 * (((i : Int) : Rat) + 1) * (((i : Int) : Rat) + 1)
      < 2 * (((i : Int) : Rat) + 1 + 1) * (((i : Int) : Rat) + 1 + 1) := by grind
  generalize level i = x at h1
  generalize level (i + 1) = y at h2
  generalize 2 * (((i : Int) : Rat) + 1) * (((i : Int) : Rat) + 1) = P at h1 hP hPQ
  generalize 2 * (((i : Int) : Rat) + 1 + 1) * (((i : Int) : Rat) + 1 + 1) = Q at h2 hQ hPQ
  refine lt_of_mul_lt (Rat.mul_pos hP hQ) ?_
  have e1 : x * (P * Q) = -Q := by grind
  have e2 : y * (P * Q) = -P := by grind
  rw [e1, e2]; grind

theorem level_crowd (ε : Rat) (hε : 0 < ε) : ∃ i, -ε < level i := by
  refine ⟨(ε⁻¹).ceil.toNat, ?_⟩
  have h1 : ε⁻¹ ≤ ((((ε⁻¹).ceil.toNat : Nat) : Int) : Rat) :=
    Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.mpr (Int.self_le_toNat _))
  have hm := level_mul (ε⁻¹).ceil.toNat
  have h0 := natRat_nonneg (ε⁻¹).ceil.toNat
  generalize level (ε⁻¹).ceil.toNat = x at hm ⊢
  generalize ((((ε⁻¹).ceil.toNat : Nat) : Int) : Rat) = a at h1 hm h0
  have hinv : ε * ε⁻¹ = 1 := Rat.mul_inv_cancel ε (by grind)
  have hεa : 1 ≤ ε * a := by
    have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hε); grind
  have hP := sq_pos' a h0
  refine lt_of_mul_lt hP ?_
  rw [hm]
  -- ε·P = (ε·(a + 1))·(2(a + 1)) ≥ 1·2
  have e : -ε * (2 * (a + 1) * (a + 1)) = -((ε * (a + 1)) * (2 * (a + 1))) := by grind
  rw [e]
  have u : 1 ≤ ε * (a + 1) := by grind
  have v : 2 ≤ 2 * (a + 1) := by grind
  have w := Rat.mul_le_mul_of_nonneg_left v (show (0 : Rat) ≤ ε * (a + 1) by grind)
  grind

/-- The gaps from the ground level follow 1 − 1/n² exactly; the goal's form for the first five lines. -/
theorem level_ratio : ∀ n : Nat, 1 ≤ n → n ≤ 5 →
    Near (sc := ratScalars) ((level n - level 0) * ratOfInt (3 * ((n + 1) * (n + 1))))
      ((level 1 - level 0) * ratOfInt (4 * ((n + 1) * (n + 1) - 1)))
      ((level 1 - level 0) * ratOfInt (4 * ((n + 1) * (n + 1) - 1)) / (500000 : Rat)) := by
  intro n h1 h5
  match n, h1, h5 with
  | 1, _, _ => exact ⟨ratLe _ _ (by decide +kernel), ratLe _ _ (by decide +kernel)⟩
  | 2, _, _ => exact ⟨ratLe _ _ (by decide +kernel), ratLe _ _ (by decide +kernel)⟩
  | 3, _, _ => exact ⟨ratLe _ _ (by decide +kernel), ratLe _ _ (by decide +kernel)⟩
  | 4, _, _ => exact ⟨ratLe _ _ (by decide +kernel), ratLe _ _ (by decide +kernel)⟩
  | 5, _, _ => exact ⟨ratLe _ _ (by decide +kernel), ratLe _ _ (by decide +kernel)⟩

/-! ## Bohr's orbits -/

/-- An energy of one of Bohr's orbits, for an electron of mass `m` held by a Coulomb strength `k` with Planck's
reduced constant `ħ`: some whole number n ≥ 1 and a circle of radius r > 0 at speed v > 0 on which the Coulomb pull
is the centripetal force (m·v²·r = k) and the angular momentum is n·ħ (m·v·r = n·ħ), with energy m·v²/2 − k/r. -/
def bohrBound (m k ħ : Rat) (E : Rat) : Prop :=
  ∃ n : Nat, 1 ≤ n ∧ ∃ r v : Rat, 0 < r ∧ 0 < v ∧ m * v * v * r = k ∧ m * v * r = ((n : Int) : Rat) * ħ ∧
    E = m * v * v / 2 - k / r

/-- Bohr's two conditions fix the orbit: v = k/(nħ), and then the energy is −m·k²/(2n²ħ²). -/
theorem bohr_energy {m k ħ r v n : Rat} (hħ : 0 < ħ) (hn : 0 < n) (hr : 0 < r) (hforce : m * v * v * r = k) (hspin : m * v * r = n * ħ) :
    v * (n * ħ) = k ∧ m * v * v / 2 - k / r = -(m * k * k) / (2 * n * n * ħ * ħ) := by
  have hv' : v * (n * ħ) = k := by rw [← hspin]; grind
  refine ⟨hv', ?_⟩
  have hr0 : r ≠ 0 := by grind
  have hD : (2 * n * n * ħ * ħ) ≠ 0 := by
    have := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat) < 2) hn) hn) hħ) hħ
    grind
  -- k / r = m v²: from m v² r = k
  have hkr : k / r = m * v * v := by
    have : k / r * r = k := Rat.div_mul_cancel hr0
    have h2 : (k / r - m * v * v) * r = 0 := by grind
    rcases Rat.mul_eq_zero.mp h2 with h | h
    · grind
    · exact absurd h hr0
  rw [hkr]
  have e : -(m * k * k) / (2 * n * n * ħ * ħ) * (2 * n * n * ħ * ħ) = -(m * k * k) := Rat.div_mul_cancel hD
  have e2 : (m * v * v / 2) * 2 = m * v * v := Rat.div_mul_cancel (by decide)
  -- compare after multiplying by 2n²ħ²: both sides are −m·(v n ħ)² = −m k²
  have key : (m * v * v / 2 - m * v * v) * (2 * n * n * ħ * ħ) = -(m * k * k) := by
    rw [← hv']; grind
  have h3 : (m * v * v / 2 - m * v * v - -(m * k * k) / (2 * n * n * ħ * ħ)) * (2 * n * n * ħ * ħ) = 0 := by
    grind
  rcases Rat.mul_eq_zero.mp h3 with h | h
  · grind
  · exact absurd h hD

/-- In atomic units (m = k = ħ = 1), the energies of Bohr's orbits are exactly hydrogen's levels. -/
theorem bohrBound_iff (E : Rat) : bohrBound 1 1 1 E ↔ ∃ i, E = level i := by
  constructor
  · rintro ⟨n, hn, r, v, hr, hv, hf, hs, hE⟩
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    refine ⟨i, ?_⟩
    have h0 := natRat_nonneg i
    have hn' : (0 : Rat) < ((i : Int) : Rat) + 1 := by grind
    rw [natRat_succ] at hs
    have ⟨_, he⟩ := bohr_energy (m := 1) (k := 1) (by decide) hn' hr hf hs
    rw [hE, he]
    unfold level
    grind
  · rintro ⟨i, rfl⟩
    have h0 := natRat_nonneg i
    generalize ha : ((i : Int) : Rat) = a at h0
    have hn : (0 : Rat) < a + 1 := by grind
    have hn0 : a + 1 ≠ 0 := by grind
    refine ⟨i + 1, by omega, (a + 1) * (a + 1), 1 / (a + 1), Rat.mul_pos hn hn, ?_, ?_, ?_, ?_⟩
    · have : 1 / (a + 1) * (a + 1) = 1 := Rat.div_mul_cancel hn0
      refine lt_of_mul_lt hn ?_
      grind
    · have : 1 / (a + 1) * (a + 1) = 1 := Rat.div_mul_cancel hn0
      grind
    · rw [natRat_succ, ha]
      have : 1 / (a + 1) * (a + 1) = 1 := Rat.div_mul_cancel hn0
      grind
    · unfold level; rw [ha]
      have hq : (a + 1) * (a + 1) ≠ 0 := by have := Rat.mul_pos hn hn; grind
      have t1 : 1 / (a + 1) * (a + 1) = 1 := Rat.div_mul_cancel hn0
      have t2 : 1 / ((a + 1) * (a + 1)) * ((a + 1) * (a + 1)) = 1 := Rat.div_mul_cancel hq
      have hD : 2 * (a + 1) * (a + 1) ≠ 0 := by have := Rat.mul_pos hn hn; grind
      have t3 : -1 / (2 * (a + 1) * (a + 1)) * (2 * (a + 1) * (a + 1)) = -1 := Rat.div_mul_cancel hD
      have t4 : 1 * (1 / (a + 1)) * (1 / (a + 1)) / 2 * 2 = 1 * (1 / (a + 1)) * (1 / (a + 1)) :=
        Rat.div_mul_cancel (by decide)
      generalize 1 / (a + 1) = u at t1 t4
      generalize 1 / ((a + 1) * (a + 1)) = w at t2
      generalize -1 / (2 * (a + 1) * (a + 1)) = z at t3
      generalize 1 * u * u / 2 = y at t4
      -- u = 1/n, w = 1/n², so y = u²/2 = w/2 and z = −w/2
      have hw : w = u * u := by
        have : (w - u * u) * ((a + 1) * (a + 1)) = 0 := by grind
        rcases Rat.mul_eq_zero.mp this with h | h
        · grind
        · exact absurd h hq
      have hz : z = -(w / 2) := by
        have e : w / 2 * 2 = w := Rat.div_mul_cancel (by decide)
        have : (z + w / 2) * (2 * (a + 1) * (a + 1)) = 0 := by grind
        rcases Rat.mul_eq_zero.mp this with h | h
        · grind
        · exact absurd h hD
      have e : w / 2 * 2 = w := Rat.div_mul_cancel (by decide)
      grind

/-! ## Schrödinger's radial equation -/

/-- A whole number as a rational. -/
abbrev nr (n : Nat) : Rat := ((n : Int) : Rat)

/-- An energy `E` is level `i` as soon as `E·2n² = −1` (n = i + 1). -/
theorem eq_level_of {E : Rat} {i : Nat} (h : E * (2 * (nr i + 1) * (nr i + 1)) = -1) : E = level i := by
  have hl := level_mul i
  have hP := sq_pos' _ (natRat_nonneg i)
  have hP0 : 2 * (nr i + 1) * (nr i + 1) ≠ 0 := by grind
  have : (E - level i) * (2 * (nr i + 1) * (nr i + 1)) = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with h | h
  · grind
  · exact absurd h hP0

/-- The radial equation for angular momentum ℓ and energy −κ²/2, after the substitution
u = ρ^(ℓ+1)·e^(−κρ)·Σ cₖρᵏ, holds term by term: (k+1)(k+2ℓ+2)·cₖ₊₁ = 2(κ(k+ℓ+1) − 1)·cₖ. -/
def RadialRec (κ : Rat) (ℓ : Nat) (c : Nat → Rat) : Prop :=
  ∀ k : Nat, nr (k + 1) * nr (k + 2 * ℓ + 2) * c (k + 1) = 2 * (κ * nr (k + ℓ + 1) - 1) * c k

/-- An energy of a bound state of the radial equation: E = −κ²/2 with κ > 0, and for some ℓ the series is a
nonzero polynomial (its coefficients stop). -/
def schrodingerBound (E : Rat) : Prop :=
  ∃ κ : Rat, ∃ ℓ : Nat, ∃ c : Nat → Rat, 0 < κ ∧ E = -(κ * κ) / 2 ∧ RadialRec κ ℓ c ∧
    (∃ D, ∀ k, D < k → c k = 0) ∧ ∃ k, c k ≠ 0

/-- The series stops only where κ(k+ℓ+1) = 1 for some k. -/
theorem stops {κ : Rat} {ℓ : Nat} {c : Nat → Rat} (h : RadialRec κ ℓ c) {D : Nat}
    (hD : ∀ k, D < k → c k = 0) (hne : ∃ k, c k ≠ 0) : ∃ k, κ * nr (k + ℓ + 1) = 1 := by
  apply Classical.byContradiction
  intro H
  have H' : ∀ k, κ * nr (k + ℓ + 1) - 1 ≠ 0 := fun k e => H ⟨k, by grind⟩
  have all : ∀ m k, D < k + m → c k = 0 := by
    intro m
    induction m with
    | zero => intro k hk; exact hD k (by omega)
    | succ m ih =>
      intro k hk
      have h1 : c (k + 1) = 0 := ih (k + 1) (by omega)
      have hr := h k
      rw [h1] at hr
      have : 2 * (κ * nr (k + ℓ + 1) - 1) * c k = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h2 | h2
      · exact absurd (by grind : κ * nr (k + ℓ + 1) - 1 = 0) (H' k)
      · exact h2
  obtain ⟨k, hk⟩ := hne
  exact hk (all (D + 1) k (by omega))

/-- The series with c₀ = 1, worked out from the recurrence. -/
def series (κ : Rat) (ℓ : Nat) : Nat → Rat
  | 0 => 1
  | k + 1 => 2 * (κ * nr (k + ℓ + 1) - 1) * series κ ℓ k / (nr (k + 1) * nr (k + 2 * ℓ + 2))

theorem nr_succ_pos (n : Nat) : (0 : Rat) < nr (n + 1) := by
  have := natRat_nonneg n
  show (0 : Rat) < (((n + 1 : Nat) : Int) : Rat)
  rw [natRat_succ]; grind

theorem series_rec (κ : Rat) (ℓ : Nat) : RadialRec κ ℓ (series κ ℓ) := by
  intro k
  have h1 := nr_succ_pos k
  have h2 := nr_succ_pos (k + 2 * ℓ + 1)
  have hD : nr (k + 1) * nr (k + 2 * ℓ + 2) ≠ 0 := by have := Rat.mul_pos h1 h2; grind
  show nr (k + 1) * nr (k + 2 * ℓ + 2) *
      (2 * (κ * nr (k + ℓ + 1) - 1) * series κ ℓ k / (nr (k + 1) * nr (k + 2 * ℓ + 2))) = _
  have := Rat.div_mul_cancel (a := 2 * (κ * nr (k + ℓ + 1) - 1) * series κ ℓ k) hD
  grind

/-- Where κ(i+ℓ+1) = 1 the series stops after cᵢ. -/
theorem series_stops {κ : Rat} {ℓ i : Nat} (h : κ * nr (i + ℓ + 1) = 1) : ∀ k, i < k → series κ ℓ k = 0 := by
  have base : series κ ℓ (i + 1) = 0 := by
    show 2 * (κ * nr (i + ℓ + 1) - 1) * series κ ℓ i / _ = 0
    rw [h, Rat.sub_self, Rat.mul_zero, Rat.zero_mul, Rat.div_def, Rat.zero_mul]
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = i + 1 + j := ⟨k - (i + 1), by omega⟩
  induction j with
  | zero => exact base
  | succ j ih =>
    show 2 * (κ * nr (i + 1 + j + ℓ + 1) - 1) * series κ ℓ (i + 1 + j) / _ = 0
    rw [ih (by omega), Rat.mul_zero, Rat.div_def, Rat.zero_mul]

/-- The bound energies of Schrödinger's radial equation are exactly hydrogen's levels. -/
theorem schrodingerBound_iff (E : Rat) : schrodingerBound E ↔ ∃ i, E = level i := by
  constructor
  · rintro ⟨κ, ℓ, c, hκ, hE, hrec, ⟨D, hD⟩, hne⟩
    obtain ⟨k, hk⟩ := stops hrec hD hne
    refine ⟨k + ℓ, eq_level_of ?_⟩
    rw [← natRat_succ, hE]
    have e : -(κ * κ) / 2 * 2 = -(κ * κ) := Rat.div_mul_cancel (by decide)
    grind
  · rintro ⟨i, rfl⟩
    have hn := nr_succ_pos i
    have hn0 : nr (i + 1) ≠ 0 := by grind
    have hinv : 1 / nr (i + 1) * nr (i + 1) = 1 := Rat.div_mul_cancel hn0
    have hstop : 1 / nr (i + 1) * nr (i + 0 + 1) = 1 := hinv
    refine ⟨1 / nr (i + 1), 0, series (1 / nr (i + 1)) 0, lt_of_mul_lt hn (by grind), ?_, series_rec _ _,
      ⟨i, series_stops hstop⟩, ⟨0, by simp [series]⟩⟩
    symm
    apply eq_level_of
    rw [← natRat_succ]
    have e : -(1 / nr (i + 1) * (1 / nr (i + 1))) / 2 * 2 = -(1 / nr (i + 1) * (1 / nr (i + 1))) :=
      Rat.div_mul_cancel (by decide)
    generalize 1 / nr (i + 1) = u at hinv e
    generalize -(u * u) / 2 = y at e
    grind

end RealityCheck.Hydrogen
