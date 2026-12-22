import RealityCheck.Derive

/-!
# A shared kit: hydrogen's levels, from Bohr's orbits and from Schrödinger's radial equation

Everything here is in atomic units (the electron's mass, the Coulomb strength e²/4πε₀ and ħ all 1, energies in
hartrees), over any ordered field, such as the fractions. Hydrogen's levels are then `level i = −1/(2(i+1)²)` (level `i` is n = i + 1);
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

open Lean.Grind Constructive

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE OrderedFieldFacts.decLtOfDecLE

-- Any ordered field whose order can be decided, such as the fractions.
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]

/-- Hydrogen's level `i` (n = i + 1) in hartrees: −1/(2n²). -/
def level (i : Nat) : α := -1 / (2 * (((i : Int) : α) + 1) * (((i : Int) : α) + 1))

theorem natRat_nonneg (i : Nat) : (0 : α) ≤ ((i : Int) : α) := by
  have : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg i
  exact by rw [OrderedFieldFacts.intCast_natCast]; exact OrderedFieldFacts.natCast_nonneg

theorem natRat_succ (i : Nat) : (((i + 1 : Nat) : Int) : α) = ((i : Int) : α) + 1 := by
  rw [OrderedFieldFacts.intCast_natCast, OrderedFieldFacts.intCast_natCast, Semiring.natCast_succ]

/-- `level i · 2n² = −1`. -/
theorem level_mul (i : Nat) :
    level i * (2 * (((i : Int) : α) + 1) * (((i : Int) : α) + 1)) = -1 := by
  unfold level
  have h := natRat_nonneg (α := α) i
  have hpos : (2 * (((i : Int) : α) + 1) * (((i : Int) : α) + 1)) ≠ 0 := by
    have : (0 : α) < 2 * (((i : Int) : α) + 1) * (((i : Int) : α) + 1) := by
      have a : (0 : α) < ((i : Int) : α) + 1 := by constructive_arith
      have := OrderedFieldFacts.mul_pos a a
      constructive_arith
    constructive_arith
  exact OrderedFieldFacts.div_mul_cancel hpos

/-- Compare two numbers by multiplying both by the same positive number. -/
theorem lt_of_mul_lt {x y P : α} (hP : 0 < P) (h : x * P < y * P) : x < y :=
  OrderedFieldFacts.lt_of_not_le fun q =>
    OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le h (OrderedFieldFacts.mul_le_mul_of_nonneg_right q (OrderedFieldFacts.le_of_lt hP)))

theorem sq_pos' (a : α) (h : 0 ≤ a) : (0 : α) < 2 * (a + 1) * (a + 1) := by
  have a1 : (0 : α) < a + 1 := by constructive_arith
  have := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos (OrderedFieldFacts.ofNat_pos 1) a1) a1
  exact this

theorem level_neg (i : Nat) : (level i : α) < 0 := by
  have h := level_mul (α := α) i
  have hP := sq_pos' (α := α) _ (natRat_nonneg i)
  refine lt_of_mul_lt hP ?_
  rw [h]; constructive_arith

theorem level_steps (i : Nat) : (level i : α) < level (i + 1) := by
  have h1 := level_mul (α := α) i
  have h2 := level_mul (α := α) (i + 1)
  rw [natRat_succ] at h2
  have h0 := natRat_nonneg (α := α) i
  have hP := sq_pos' _ h0
  have hQ := sq_pos' _ (show (0 : α) ≤ ((i : Int) : α) + 1 by constructive_arith)
  have hPQ : 2 * (((i : Int) : α) + 1) * (((i : Int) : α) + 1)
      < 2 * (((i : Int) : α) + 1 + 1) * (((i : Int) : α) + 1 + 1) := by constructive_arith
  generalize (level i : α) = x at h1 ⊢
  generalize (level (i + 1) : α) = y at h2 ⊢
  generalize 2 * (((i : Int) : α) + 1) * (((i : Int) : α) + 1) = P at h1 hP hPQ
  generalize 2 * (((i : Int) : α) + 1 + 1) * (((i : Int) : α) + 1 + 1) = Q at h2 hQ hPQ
  refine lt_of_mul_lt (OrderedFieldFacts.mul_pos hP hQ) ?_
  have e1 : x * (P * Q) = -Q := by constructive_arith
  have e2 : y * (P * Q) = -P := by constructive_arith
  rw [e1, e2]; constructive_arith

theorem level_crowd [OrderedFieldFacts.WholeNumbersUnbounded α] (ε : α) (hε : 0 < ε) :
    ∃ i, -ε < (level i : α) := by
  obtain ⟨i, h1⟩ := OrderedFieldFacts.WholeNumbersUnbounded.exists_nat_ge ε⁻¹
  refine ⟨i, ?_⟩
  have hm := level_mul (α := α) i
  have h0 := natRat_nonneg (α := α) i
  rw [← OrderedFieldFacts.intCast_natCast (α := α)] at h1
  generalize (level i : α) = x at hm ⊢
  generalize ((i : Int) : α) = a at h1 hm h0
  have hinv : ε * ε⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel ε (OrderedFieldFacts.ne_of_gt hε)
  have hεa : 1 ≤ ε * a := by rw [← hinv]; exact OrderedFieldFacts.mul_le_mul_of_nonneg_left h1 (OrderedFieldFacts.le_of_lt hε)
  have hP := sq_pos' a h0
  refine lt_of_mul_lt hP ?_
  rw [hm]
  -- ε·P = (ε·(a + 1))·(2(a + 1)) ≥ 1·2
  have e : -ε * (2 * (a + 1) * (a + 1)) = -((ε * (a + 1)) * (2 * (a + 1))) := by constructive_ring
  rw [e]
  have u : 1 ≤ ε * (a + 1) := by rw [OrderedFieldFacts.mul_add, OrderedFieldFacts.mul_one]; constructive_linarith
  have v : 2 ≤ 2 * (a + 1) := by constructive_linarith
  have w := OrderedFieldFacts.mul_le_mul_of_nonneg_left v (show (0 : α) ≤ ε * (a + 1) by constructive_linarith)
  constructive_linarith

/-- The gaps from the ground level follow 1 − 1/n² exactly: (Eₙ − E₁)·3n² = (E₂ − E₁)·4(n² − 1), for every n. -/
theorem level_gaps (n : Nat) :
    (level n - level 0) * (3 * ((((n : Int) : α) + 1) * (((n : Int) : α) + 1)))
      = (level 1 - level 0) * (4 * ((((n : Int) : α) + 1) * (((n : Int) : α) + 1) - 1)) := by
  have h := level_mul (α := α) n
  have h0 := level_mul (α := α) 0
  have h1 := level_mul (α := α) 1
  rw [show (((0 : Nat) : Int) : α) = 0 from Ring.intCast_zero] at h0
  rw [show (((1 : Nat) : Int) : α) = 1 from Ring.intCast_one] at h1
  generalize ((n : Int) : α) = a at *
  generalize level (α := α) n = x at *; generalize level (α := α) 0 = y at *; generalize level (α := α) 1 = z at *
  have hy : y = -1 / 2 := by constructive_field
  have hz : z = -1 / 8 := by constructive_field
  rw [hy, hz]
  constructive_field

/-- The gaps in the form goal Q7 asks for. -/
theorem level_ratio : ∀ n : Nat, 1 ≤ n → n ≤ 5 →
    NearPart (sc := fieldScalars α) 500000 ((level n - level 0) * ofInt (3 * ((n + 1) * (n + 1))))
      ((level 1 - level 0) * ofInt (4 * ((n + 1) * (n + 1) - 1)))
      ((level 1 - level 0) * ofInt (4 * ((n + 1) * (n + 1) - 1))) := by
  intro n _ _
  have e := level_gaps (α := α) n
  have c1 : (ofInt (3 * ((n + 1) * (n + 1))) : (fieldScalars α).S) = 3 * ((((n : Int) : α) + 1) * (((n : Int) : α) + 1)) := by
    show ((3 * (((n : Int) + 1) * ((n : Int) + 1)) : Int) : α) = _
    rw [OrderedFieldFacts.intCast_mul, OrderedFieldFacts.intCast_mul, OrderedFieldFacts.intCast_add, Ring.intCast_one,
      show ((3 : Int) : α) = 3 from Ring.intCast_ofNat 3]
  have c2 : (ofInt (4 * ((n + 1) * (n + 1) - 1)) : (fieldScalars α).S)
      = 4 * ((((n : Int) : α) + 1) * (((n : Int) : α) + 1) - 1) := by
    show ((4 * (((n : Int) + 1) * ((n : Int) + 1) - 1) : Int) : α) = _
    rw [OrderedFieldFacts.intCast_mul, Int.sub_eq_add_neg, OrderedFieldFacts.intCast_add, OrderedFieldFacts.intCast_mul,
      OrderedFieldFacts.intCast_add, Ring.intCast_neg, Ring.intCast_one,
      show ((4 : Int) : α) = 4 from Ring.intCast_ofNat 4, Ring.sub_eq_add_neg]
  rw [c1, c2, e]
  have up : level (α := α) 0 < level 1 := level_steps 0
  have a0 := natRat_nonneg (α := α) n
  have sq : (0 : α) ≤ (((n : Int) : α) + 1) * (((n : Int) : α) + 1) - 1 := by
    have := OrderedFieldFacts.mul_nonneg a0 a0; constructive_linarith
  have p := OrderedFieldFacts.mul_nonneg (show (0 : α) ≤ level 1 - level 0 by constructive_linarith)
    (show (0 : α) ≤ 4 * ((((n : Int) : α) + 1) * (((n : Int) : α) + 1) - 1) by constructive_linarith)
  generalize (level (α := α) 1 - level 0) * (4 * ((((n : Int) : α) + 1) * (((n : Int) : α) + 1) - 1)) = X at p
  exact NearPart.of_eq rfl (ConstructiveOrderedField.le_iff_not_lt.mpr (OrderedFieldFacts.not_lt.mpr p))

/-! ## Bohr's orbits -/

/-- An energy of one of Bohr's orbits, for an electron of mass `m` held by a Coulomb strength `k` with Planck's
reduced constant `ħ`: some whole number n ≥ 1 and a circle of radius r > 0 at speed v > 0 on which the Coulomb pull
is the centripetal force (m·v²·r = k) and the angular momentum is n·ħ (m·v·r = n·ħ), with energy m·v²/2 − k/r. -/
def bohrBound (m k ħ : α) (E : α) : Prop :=
  ∃ n : Nat, 1 ≤ n ∧ ∃ r v : α, 0 < r ∧ 0 < v ∧ m * v * v * r = k ∧ m * v * r = ((n : Int) : α) * ħ ∧
    E = m * v * v / 2 - k / r

/-- Bohr's two conditions fix the orbit: v = k/(nħ), and then the energy is −m·k²/(2n²ħ²). -/
theorem bohr_energy {m k ħ r v n : α} (hħ : 0 < ħ) (hn : 0 < n) (hr : 0 < r) (hforce : m * v * v * r = k) (hspin : m * v * r = n * ħ) :
    v * (n * ħ) = k ∧ m * v * v / 2 - k / r = -(m * k * k) / (2 * n * n * ħ * ħ) := by
  have hv' : v * (n * ħ) = k := by rw [← hspin]; constructive_arith
  refine ⟨hv', ?_⟩
  have hr0 : r ≠ 0 := by constructive_arith
  have hD : (2 * n * n * ħ * ħ) ≠ 0 := by
    exact OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos (OrderedFieldFacts.ofNat_pos 1) hn) hn) hħ) hħ)
  -- k / r = m v²: from m v² r = k
  have hkr : k / r = m * v * v := by
    have : k / r * r = k := OrderedFieldFacts.div_mul_cancel hr0
    have h2 : (k / r - m * v * v) * r = 0 := by constructive_arith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h2 with h | h
    · constructive_arith
    · exact absurd h hr0
  rw [hkr]
  have e : -(m * k * k) / (2 * n * n * ħ * ħ) * (2 * n * n * ħ * ħ) = -(m * k * k) := OrderedFieldFacts.div_mul_cancel hD
  have e2 : (m * v * v / 2) * 2 = m * v * v := OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ofNat_ne_zero 1)
  -- compare after multiplying by 2n²ħ²: both sides are −m·(v n ħ)² = −m k²
  have key : (m * v * v / 2 - m * v * v) * (2 * n * n * ħ * ħ) = -(m * k * k) := by
    rw [← hv']; constructive_arith
  have h3 : (m * v * v / 2 - m * v * v - -(m * k * k) / (2 * n * n * ħ * ħ)) * (2 * n * n * ħ * ħ) = 0 := by
    constructive_arith
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h3 with h | h
  · constructive_arith
  · exact absurd h hD

/-- In atomic units (m = k = ħ = 1), the energies of Bohr's orbits are exactly hydrogen's levels. -/
theorem bohrBound_iff (E : α) : bohrBound 1 1 1 E ↔ ∃ i, E = level i := by
  constructor
  · rintro ⟨n, hn, r, v, hr, hv, hf, hs, hE⟩
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by constructive_arith⟩
    refine ⟨i, ?_⟩
    have h0 := natRat_nonneg (α := α) i
    have hn' : (0 : α) < ((i : Int) : α) + 1 := by constructive_arith
    rw [natRat_succ] at hs
    have ⟨_, he⟩ := bohr_energy (m := 1) (k := 1) OrderedFieldFacts.zero_lt_one hn' hr hf hs
    rw [hE, he]
    unfold level
    constructive_arith
  · rintro ⟨i, rfl⟩
    have h0 := natRat_nonneg (α := α) i
    generalize ha : ((i : Int) : α) = a at h0
    have hn : (0 : α) < a + 1 := by constructive_arith
    have hn0 : a + 1 ≠ 0 := by constructive_arith
    refine ⟨i + 1, by constructive_arith, (a + 1) * (a + 1), 1 / (a + 1), OrderedFieldFacts.mul_pos hn hn, ?_, ?_, ?_, ?_⟩
    · have : 1 / (a + 1) * (a + 1) = 1 := OrderedFieldFacts.div_mul_cancel hn0
      refine lt_of_mul_lt hn ?_
      constructive_arith
    · have : 1 / (a + 1) * (a + 1) = 1 := OrderedFieldFacts.div_mul_cancel hn0
      constructive_arith
    · rw [natRat_succ, ha]
      have : 1 / (a + 1) * (a + 1) = 1 := OrderedFieldFacts.div_mul_cancel hn0
      constructive_arith
    · unfold level; rw [ha]
      have hq : (a + 1) * (a + 1) ≠ 0 := by have := OrderedFieldFacts.mul_pos hn hn; constructive_arith
      have t1 : 1 / (a + 1) * (a + 1) = 1 := OrderedFieldFacts.div_mul_cancel hn0
      have t2 : 1 / ((a + 1) * (a + 1)) * ((a + 1) * (a + 1)) = 1 := OrderedFieldFacts.div_mul_cancel hq
      have hD : 2 * (a + 1) * (a + 1) ≠ 0 := by have := OrderedFieldFacts.mul_pos hn hn; constructive_arith
      have t3 : -1 / (2 * (a + 1) * (a + 1)) * (2 * (a + 1) * (a + 1)) = -1 := OrderedFieldFacts.div_mul_cancel hD
      have t4 : 1 * (1 / (a + 1)) * (1 / (a + 1)) / 2 * 2 = 1 * (1 / (a + 1)) * (1 / (a + 1)) :=
        OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ofNat_ne_zero 1)
      generalize 1 / (a + 1) = u at t1 t4
      generalize 1 / ((a + 1) * (a + 1)) = w at t2
      generalize -1 / (2 * (a + 1) * (a + 1)) = z at t3
      generalize 1 * u * u / 2 = y at t4
      -- u = 1/n, w = 1/n², so y = u²/2 = w/2 and z = −w/2
      have hw : w = u * u := by
        have : (w - u * u) * ((a + 1) * (a + 1)) = 0 := by constructive_arith
        rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
        · constructive_arith
        · exact absurd h hq
      have hz : z = -(w / 2) := by
        have e : w / 2 * 2 = w := OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ofNat_ne_zero 1)
        have : (z + w / 2) * (2 * (a + 1) * (a + 1)) = 0 := by constructive_arith
        rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
        · constructive_arith
        · exact absurd h hD
      have e : w / 2 * 2 = w := OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ofNat_ne_zero 1)
      constructive_arith

/-! ## Schrödinger's radial equation -/

/-- A whole number as a number of the theory. -/
abbrev nr (n : Nat) : α := ((n : Int) : α)

/-- An energy `E` is level `i` as soon as `E·2n² = −1` (n = i + 1). -/
theorem eq_level_of {E : α} {i : Nat} (h : E * (2 * (nr i + 1) * (nr i + 1)) = -1) : E = level i := by
  have hl := level_mul (α := α) i
  have hP := sq_pos' (α := α) _ (natRat_nonneg i)
  have hP0 : 2 * (nr i + 1) * (nr i + 1) ≠ (0 : α) := OrderedFieldFacts.ne_of_gt hP
  have : (E - level i) * (2 * (nr i + 1) * (nr i + 1)) = 0 := by constructive_arith
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
  · constructive_arith
  · exact absurd h hP0

/-- The radial equation for angular momentum ℓ and energy −κ²/2, after the substitution
u = ρ^(ℓ+1)·e^(−κρ)·Σ cₖρᵏ, holds term by term: (k+1)(k+2ℓ+2)·cₖ₊₁ = 2(κ(k+ℓ+1) − 1)·cₖ. -/
def RadialRec (κ : α) (ℓ : Nat) (c : Nat → α) : Prop :=
  ∀ k : Nat, nr (k + 1) * nr (k + 2 * ℓ + 2) * c (k + 1) = 2 * (κ * nr (k + ℓ + 1) - 1) * c k

/-- An energy of a bound state of the radial equation: E = −κ²/2 with κ > 0, and for some ℓ the series is a
nonzero polynomial (its coefficients stop). -/
def schrodingerBound (E : α) : Prop :=
  ∃ κ : α, ∃ ℓ : Nat, ∃ c : Nat → α, 0 < κ ∧ E = -(κ * κ) / 2 ∧ RadialRec κ ℓ c ∧
    (∃ D, ∀ k, D < k → c k = 0) ∧ ∃ k, c k ≠ 0

/-- The series stops only where κ(k+ℓ+1) = 1 for some k. -/
theorem stops {κ : α} {ℓ : Nat} {c : Nat → α} (h : RadialRec κ ℓ c) {D : Nat}
    (hD : ∀ k, D < k → c k = 0) (hne : ∃ k, c k ≠ 0) : ∃ k, κ * nr (k + ℓ + 1) = 1 := by
  -- walk down from beyond the last coefficient: each step meets the factor that vanishes, or carries the zero down
  have all : ∀ m k, D < k + m → (∃ k, κ * nr (k + ℓ + 1) = 1) ∨ c k = 0 := by
    intro m
    induction m with
    | zero => intro k hk; exact .inr (hD k hk)
    | succ m ih =>
      intro k hk
      rcases ih (k + 1) (by constructive_arith) with found | h1
      · exact .inl found
      have hr := h k
      rw [h1, OrderedFieldFacts.mul_zero] at hr
      have : 2 * ((κ * nr (k + ℓ + 1) - 1) * c k) = 0 := by rw [← OrderedFieldFacts.mul_assoc]; exact hr.symm
      have := (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this).resolve_left (OrderedFieldFacts.ofNat_ne_zero 1)
      rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h2 | h2
      · exact .inl ⟨k, by constructive_arith⟩
      · exact .inr h2
  obtain ⟨k, hk⟩ := hne
  exact (all (D + 1) k (by constructive_arith)).resolve_right hk

/-- The series with c₀ = 1, worked out from the recurrence. -/
def series (κ : α) (ℓ : Nat) : Nat → α
  | 0 => 1
  | k + 1 => 2 * (κ * nr (k + ℓ + 1) - 1) * series κ ℓ k / (nr (k + 1) * nr (k + 2 * ℓ + 2))

theorem nr_succ_pos (n : Nat) : (0 : α) < nr (n + 1) := by
  have := natRat_nonneg (α := α) n
  show (0 : α) < (((n + 1 : Nat) : Int) : α)
  rw [natRat_succ]; constructive_arith

theorem series_rec (κ : α) (ℓ : Nat) : RadialRec κ ℓ (series κ ℓ) := by
  intro k
  have h1 := nr_succ_pos (α := α) k
  have h2 := nr_succ_pos (α := α) (k + 2 * ℓ + 1)
  have hD : (nr (k + 1) * nr (k + 2 * ℓ + 2) : α) ≠ 0 := by have := OrderedFieldFacts.mul_pos h1 h2; constructive_arith
  show nr (k + 1) * nr (k + 2 * ℓ + 2) *
      (2 * (κ * nr (k + ℓ + 1) - 1) * series κ ℓ k / (nr (k + 1) * nr (k + 2 * ℓ + 2))) = _
  have := OrderedFieldFacts.div_mul_cancel (a := 2 * (κ * nr (k + ℓ + 1) - 1) * series κ ℓ k) hD
  constructive_arith

/-- Where κ(i+ℓ+1) = 1 the series stops after cᵢ. -/
theorem series_stops {κ : α} {ℓ i : Nat} (h : κ * nr (i + ℓ + 1) = 1) : ∀ k, i < k → series κ ℓ k = 0 := by
  have base : series κ ℓ (i + 1) = 0 := by
    show 2 * (κ * nr (i + ℓ + 1) - 1) * series κ ℓ i / _ = 0
    rw [h, show (1 : α) - 1 = 0 by constructive_arith, OrderedFieldFacts.mul_zero, OrderedFieldFacts.zero_mul, OrderedFieldFacts.div_def, OrderedFieldFacts.zero_mul]
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = i + 1 + j := ⟨k - (i + 1), by constructive_arith⟩
  induction j with
  | zero => exact base
  | succ j ih =>
    show 2 * (κ * nr (i + 1 + j + ℓ + 1) - 1) * series κ ℓ (i + 1 + j) / _ = 0
    rw [ih (by constructive_arith), OrderedFieldFacts.mul_zero, OrderedFieldFacts.div_def, OrderedFieldFacts.zero_mul]

/-- The bound energies of Schrödinger's radial equation are exactly hydrogen's levels. -/
theorem schrodingerBound_iff (E : α) : schrodingerBound E ↔ ∃ i, E = level i := by
  constructor
  · rintro ⟨κ, ℓ, c, hκ, hE, hrec, ⟨D, hD⟩, hne⟩
    obtain ⟨k, hk⟩ := stops hrec hD hne
    refine ⟨k + ℓ, eq_level_of ?_⟩
    rw [← natRat_succ, hE]
    have e : -(κ * κ) / 2 * 2 = -(κ * κ) := OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ofNat_ne_zero 1)
    constructive_arith
  · rintro ⟨i, rfl⟩
    have hn := nr_succ_pos (α := α) i
    have hn0 : (nr (i + 1) : α) ≠ 0 := by constructive_arith
    have hinv : (1 / nr (i + 1) * nr (i + 1) : α) = 1 := OrderedFieldFacts.div_mul_cancel hn0
    have hstop : (1 / nr (i + 1) * nr (i + 0 + 1) : α) = 1 := hinv
    refine ⟨1 / nr (i + 1), 0, series (1 / nr (i + 1)) 0, lt_of_mul_lt hn (by constructive_arith), ?_, series_rec _ _,
      ⟨i, series_stops hstop⟩, ⟨0, fun e => Field.zero_ne_one e.symm⟩⟩
    symm
    apply eq_level_of
    rw [← natRat_succ]
    have e : -(1 / nr (i + 1) * (1 / nr (i + 1)) : α) / 2 * 2 = -(1 / nr (i + 1) * (1 / nr (i + 1))) :=
      OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ofNat_ne_zero 1)
    generalize (1 / nr (i + 1) : α) = u at hinv e
    generalize -(u * u) / 2 = y at e
    constructive_arith

end RealityCheck.Hydrogen
