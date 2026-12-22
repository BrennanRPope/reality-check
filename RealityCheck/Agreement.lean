import RealityCheck.Goals

/-!
# Reality Check: the goals mean what they meant

On Dec 22, 2026 the goals were reworded so that numbers whose zero can't be decided, constructive reals above all, can
meet them: no dividing, `Apart` for "not equal" between numbers, and pieces that grow without limit asked for only where
they apply (`RealityCheck/Goals.lean`). This file proves that nothing moved for anyone else. Over every ordered field
whose order can be decided (the fractions, core Lean's `Rat`, Mathlib's reals), each reworded goal is equivalent to its
wording before, which stands on the right of each `↔`. A sheet that proved the older wording uses the `.mpr`.

Two things are not visible in the statements. A piece that now takes a proof (`pull m₁ m₂ r hr`) took none before; a
theory whose piece works everywhere ignores the proof, and each `hr : 0 < r` follows from the range the goal gives. The
goals not listed here (M5, M6, G6, L1 to L4, L7, Q2, Q5, Q9, Q10, T2 to T4, K2) have the wording they had.

Core Lean only, no choice.
-/

namespace RealityCheck.Agreement

open Constructive OrderedFieldFacts Lean.Grind

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]

set_option hygiene false in
local notation "F" => fieldScalars α

attribute [local instance] Semiring.natCast Ring.intCast decEqOfDecLE

theorem ofInt_pos {n : Int} (h : 0 < n) : (0 : α) < (ofInt n : (F).S) := by
  have := intCast_lt_intCast_of_lt (α := α) h
  rwa [Ring.intCast_zero] at this

theorem ofInt_ofNat (n : Nat) : (ofInt (OfNat.ofNat n) : (F).S) = (OfNat.ofNat n : α) := Ring.intCast_ofNat n

/-- One side of a tolerance: n·d ≤ t exactly when d ≤ t/n. -/
theorem mul_le_iff_le_div {n d t : α} (hn : 0 < n) : n * d ≤ t ↔ d ≤ t / n :=
  ⟨fun h => le_div_of_mul_le hn (by rw [mul_comm]; exact h), fun h => by rw [mul_comm]; exact mul_le_of_le_div hn h⟩

/-- **`NearPart` is `Near` with the tolerance divided.** -/
theorem nearPart_iff {n : Int} (h : 0 < n) (x y t : α) :
    NearPart (sc := F) n x y t ↔ Near (sc := F) x y (t / (ofInt n : (F).S) : α) :=
  and_congr (mul_le_iff_le_div (ofInt_pos h)) (mul_le_iff_le_div (ofInt_pos h))

theorem nearPart_iff' (n : Nat) (h : 0 < n) (x y t : α) :
    NearPart (sc := F) (OfNat.ofNat n) x y t ↔ Near (sc := F) x y (t / (OfNat.ofNat n : α) : α) := by
  rw [← ofInt_ofNat]; exact nearPart_iff (Int.ofNat_lt.mpr h) x y t

variable (cs : Constants F) (q : Quanta F) (g : Gravity F) (k : Kinematics F) (c : Conserved F) (u : Cosmos F)

/-! ## Matter and forces -/

theorem M1_iff : Goals.M1 cs q ↔
    0 < cs.year ∧ (∀ k, 0 ≤ q.mass k) ∧
    (∀ k ch, ch ∈ q.decays k → (ch.map q.mass).sum < q.mass k) ∧
    (∀ k, q.survival k 0 = 1) ∧
    (∀ k, q.decays k = [] → ∀ t, q.survival k t = 1) ∧
    (∀ k, q.decays k ≠ [] → ∃ t, 0 ≤ t ∧ q.survival k t < 1) ∧
    (∃ k ch, ch ∈ q.decays k ∧ q.baryon k ≠ 0) ∧
    ∃ p, q.free p ∧ q.baryon p ≠ 0 ∧
      ∀ t : α, 0 ≤ t → (1 - t / ((ofInt (9 * 10^29) : (F).S) * cs.year : α) : α) ≤ q.survival p t := by
  refine and_congr_right fun hy => ?_
  have hN : (0 : α) < (ofInt (9 * 10^29) : (F).S) * cs.year := mul_pos (ofInt_pos (by decide)) hy
  have key : ∀ t s : α, ((ofInt (9 * 10^29) : (F).S) * cs.year * (1 - s) : α) ≤ t ↔
      (1 - t / ((ofInt (9 * 10^29) : (F).S) * cs.year : α) : α) ≤ s := by
    intro t s
    rw [mul_le_iff_le_div hN]
    generalize t / ((ofInt (9 * 10^29) : (F).S) * cs.year : α) = w
    constructor <;> intro h <;> constructive_linarith
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun p => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun t => imp_congr_right fun _ => key t _

theorem M2_iff : Goals.M2 q ↔
    ∃ k, ∃ τ : α, q.decays k ≠ [] ∧ 0 < τ ∧ q.survival k 0 = 1 ∧ q.survival k τ < 1 ∧ 0 < q.survival k τ ∧
      (∀ t s : α, 0 ≤ t → t ≤ s → q.survival k s ≤ q.survival k t) ∧
      ∀ n : Nat, n ≤ 40 → Near (sc := F) (q.survival k ((ofInt (n + 1) : (F).S) * τ))
        (q.survival k τ * q.survival k ((ofInt n : (F).S) * τ))
        (q.survival k τ * q.survival k ((ofInt n : (F).S) * τ) / 20 : α) := by
  simp only [Goals.M2, nearPart_iff' (α := α) 20 (by decide)]

theorem M4_iff : Goals.M4 q ↔
    ∃ e : α, 0 < e ∧ (∀ k, q.free k → ∃ n : Int,
      Near (sc := F) (q.charge k) ((ofInt n : (F).S) * e) (e / (ofInt (10^21) : (F).S) : α)) ∧
      ∃ k, q.free k ∧ q.charge k ≠ 0 := by
  simp only [Goals.M4, nearPart_iff (α := α) (n := 10^21) (by decide), apart_iff_ne (α := α)]

theorem M7_iff : Goals.M7 q ↔
    (∀ s t, q.swap (q.both s t) = q.both t s) ∧
    (∀ o s t, q.kindOf s = q.kindOf t → q.expect o (q.both t s) = q.expect o (q.both s t)) ∧
    (∀ s, q.restMass s = q.mass (q.kindOf s)) ∧
    (∃ s t, s ≠ t ∧ q.kindOf s = q.kindOf t ∧ q.both s t ≠ q.pzero) ∧
    ∃ o p p', q.expect o p ≠ q.expect o p' := by
  simp only [Goals.M7, apart_iff_ne (α := α)]

theorem M8_iff : Goals.M8 q ↔
    (∀ k, q.anti (q.anti k) = k ∧ q.charge (q.anti k) = -q.charge k ∧ q.baryon (q.anti k) = -q.baryon k ∧
      q.spin2 (q.anti k) = q.spin2 k) ∧
    (∀ k, q.free k → Near (sc := F) (q.mass (q.anti k)) (q.mass k) (q.mass k / (ofInt (10^8) : (F).S) : α)) ∧
    (∀ k, q.free k → q.baryon k ≠ 0 → q.charge k ≠ 0 →
      Near (sc := F) (q.mass (q.anti k)) (q.mass k) (32 * q.mass k / (ofInt (10^12) : (F).S) : α)) ∧
    q.charge q.photon = 0 ∧
    ∃ k, q.charge k ≠ 0 ∧ 0 < q.mass k ∧ q.becomes [k, q.anti k] [q.photon, q.photon] := by
  simp only [Goals.M8, nearPart_iff (α := α) (n := 10^8) (by decide), nearPart_iff (α := α) (n := 10^12) (by decide),
    apart_iff_ne (α := α)]

theorem M9_iff : Goals.M9 q ↔
    ∃ e μ τ : q.Kind,
      q.charge e ≠ 0 ∧ q.charge μ = q.charge e ∧ q.charge τ = q.charge e ∧
      q.spin2 e = 1 ∧ q.spin2 μ = 1 ∧ q.spin2 τ = 1 ∧
      q.baryon e = 0 ∧ q.baryon μ = 0 ∧ q.baryon τ = 0 ∧
      q.colourless e ∧ q.colourless μ ∧ q.colourless τ ∧
      ¬ q.composite e ∧ ¬ q.composite μ ∧ ¬ q.composite τ ∧
      Near (sc := F) (q.weakL μ) (q.weakL e) (13 * q.weakL e / 1000 : α) ∧
      Near (sc := F) (q.weakL τ) (q.weakL e) (13 * q.weakL e / 1000 : α) ∧
      q.mass e ≠ q.mass μ ∧ q.mass μ ≠ q.mass τ ∧ q.mass e ≠ q.mass τ ∧
      ∀ k, ¬ q.composite k → q.charge k = q.charge e → q.spin2 k = 1 → q.baryon k = 0 → q.colourless k →
        q.mass k < 56 * q.mass τ → k = e ∨ k = μ ∨ k = τ := by
  simp only [Goals.M9, nearPart_iff' (α := α) 1000 (by decide), apart_iff_ne (α := α)]

theorem M10_iff : Goals.M10 q ↔
    ∃ e, q.free e ∧ q.charge e ≠ 0 ∧ ∀ k, q.free k → ∃ n : Int, q.charge k = ofInt n * q.charge e := by
  simp only [Goals.M10, apart_iff_ne (α := α)]

theorem F1_iff : Goals.F1 cs q ↔
    0 < cs.c ∧
    ∃ ke km Q R₁ R₂ : α, 0 < ke ∧ 0 < km ∧ 0 < Q ∧ 0 < R₁ ∧ 10 * R₁ ≤ R₂ ∧
      (∀ (q₁ q₂ r : α) hr, q₁ * q₁ ≤ Q * Q → q₂ * q₂ ≤ Q * Q → R₁ ≤ r → r ≤ R₂ →
        Near (sc := F) (q.coulomb q₁ q₂ r hr * (r * r)) (ke * q₁ * q₂)
          (3 * ke * (q₁ * q₁ + q₂ * q₂) / (ofInt (10^15) : (F).S) : α)) ∧
      (∀ (i₁ i₂ r : α) hr, R₁ ≤ r → r ≤ R₂ → q.ampere i₁ i₂ r hr * r = 2 * km * i₁ * i₂) ∧
      (∃ _w : q.Wave, True) ∧
      ∀ w, Near (sc := F) (q.waveSpeed w * q.waveSpeed w * km) ke (ke / (ofInt (10^4) : (F).S) : α) ∧
        Near (sc := F) (q.waveSpeed w) cs.c (cs.c / (ofInt (10^8) : (F).S) : α) := by
  simp only [Goals.F1, nearPart_iff (α := α) (n := 10^15) (by decide), nearPart_iff (α := α) (n := 10^4) (by decide),
    nearPart_iff (α := α) (n := 10^8) (by decide)]

theorem F2_iff : Goals.F2 q ↔ ∃ k, 0 < q.mass k ∧ q.weakL k ≠ q.weakR k := by
  simp only [Goals.F2, apart_iff_ne (α := α)]

theorem F4_iff : Goals.F4 q ↔
    q.spin2 q.photon = 2 ∧
    ∃ w z, q.spin2 w = 2 ∧ q.spin2 z = 2 ∧ q.charge w ≠ 0 ∧ q.charge z = 0 ∧ 0 < q.mass w ∧ q.mass w < q.mass z := by
  simp only [Goals.F4, apart_iff_ne (α := α)]

theorem F5_iff : Goals.F5 q ↔
    ∃ (h : q.Kind) (v : α), q.spin2 h = 0 ∧ q.charge h = 0 ∧ ¬ q.composite h ∧ 0 < q.mass h ∧ 0 < v ∧
      (∀ k, ¬ q.composite k → q.charge k ≠ 0 → q.spin2 k = 1 →
        Near (sc := F) (q.yukawa k * v) (q.mass k) (16 * q.mass k / 100 : α)) ∧
      ∃ w, q.carrier w ∧ q.charge w ≠ 0 ∧ 2 * q.mass w = q.weakStrength * v := by
  simp only [Goals.F5, nearPart_iff' (α := α) 100 (by decide), apart_iff_ne (α := α)]

/-! ## Gravity -/

theorem G1_iff : Goals.G1 g ↔
    (∃ b₁ b₂ : g.Body, b₁ ≠ b₂) ∧ (∃ b s, g.accel b s ≠ 0) ∧
    ∀ b₁ b₂ s, (g.accel b₁ s - g.accel b₂ s) * (g.accel b₁ s - g.accel b₂ s) * ofInt (10^30)
      ≤ 49 * (g.accel b₁ s * g.accel b₁ s) := by
  simp only [Goals.G1, apart_iff_ne (α := α)]

theorem G2_iff : Goals.G2 g ↔
    ∃ G A₁ A₂ R₁ R₂ : α, 0 < G ∧ 0 < A₁ ∧ 1000 * A₁ ≤ A₂ ∧ 0 < R₁ ∧ (ofInt (10^15) : (F).S) * R₁ ≤ R₂ ∧
      ∀ (m₁ m₂ r : α) hr, R₁ ≤ r → r ≤ R₂ → A₁ * r * r ≤ m₁ → m₁ ≤ A₂ * r * r → A₁ * r * r ≤ m₂ → m₂ ≤ A₂ * r * r →
        Near (sc := F) (g.pull m₁ m₂ r hr * (r * r)) (G * m₁ * m₂) (G * m₁ * m₂ / 100 : α) := by
  simp only [Goals.G2, nearPart_iff' (α := α) 100 (by decide)]

/-- G5's inequality, freed of its divisions: K and K' = 10⁶·K/c² are the same allowance in different units. -/
theorem G5_tol {C x y d K S K' : α} (hC : 0 < C) (hK : K' * C = 1000000 * K) :
    (1000000 * (x * C - y) ≤ 52 * d + K' * S) ↔ x - y / C ≤ 52 * d / (1000000 * C) + K * S / (C * C) := by
  have i := mul_inv_cancel C (ne_of_gt hC)
  have m : (0 : α) < 1000000 := ofNat_pos 999999
  have j := mul_inv_cancel (1000000 : α) (ne_of_gt m)
  have e1 : 1000000 * C * (x - y / C) = 1000000 * (x * C - y) := by
    rw [div_def]
    calc _ = 1000000 * (x * C - y * (C * C⁻¹)) := by constructive_ring
      _ = _ := by rw [i]; constructive_ring
  have e2 : 1000000 * C * (52 * d / (1000000 * C) + K * S / (C * C)) = 52 * d + K' * S := by
    have hk : K' = 1000000 * K * C⁻¹ := by
      rw [← hK]; calc K' = K' * (C * C⁻¹) := by rw [i]; constructive_ring
        _ = _ := by constructive_ring
    rw [div_def, div_def, inv_mul_rev, inv_mul_rev, hk]
    calc _ = 52 * d * (1000000 * (1000000 : α)⁻¹) * (C * C⁻¹) + 1000000 * K * S * C⁻¹ * (C * C⁻¹) := by constructive_ring
      _ = _ := by rw [i, j]; constructive_ring
  rw [← ConstructiveOrderedField.mul_le_mul_left (mul_pos m hC) (b := 52 * d / (1000000 * C) + K * S / (C * C)), e1, e2]

/-- G5's allowance, for one function of place and another: the two ways of writing it agree. -/
theorem G5_allowance {P : Type} (f r : P → α) {C : α} (hC : 0 < C) :
    (∃ K : α, ∀ p p' d, f p - f p' ≤ d → f p' - f p ≤ d →
      1000000 * ((r p - r p') * C - (f p - f p')) ≤ 52 * d + K * (f p * f p + f p' * f p') ∧
      1000000 * (f p - f p' - (r p - r p') * C) ≤ 52 * d + K * (f p * f p + f p' * f p')) ↔
    ∃ K : α, ∀ p p' d, (d = f p - f p' ∨ d = f p' - f p) → 0 ≤ d →
      r p - r p' - (f p - f p') / C ≤ 52 * d / (1000000 * C) + K * (f p * f p + f p' * f p') / (C * C) ∧
      (f p - f p') / C - (r p - r p') ≤ 52 * d / (1000000 * C) + K * (f p * f p + f p' * f p') / (C * C) := by
  have i := mul_inv_cancel C (ne_of_gt hC)
  have j := mul_inv_cancel (1000000 : α) (ofNat_ne_zero 999999)
  have side : ∀ K K' : α, K' * C = 1000000 * K → ∀ p p' d,
      (1000000 * ((r p - r p') * C - (f p - f p')) ≤ 52 * d + K' * (f p * f p + f p' * f p') ∧
        1000000 * (f p - f p' - (r p - r p') * C) ≤ 52 * d + K' * (f p * f p + f p' * f p')) ↔
      (r p - r p' - (f p - f p') / C ≤ 52 * d / (1000000 * C) + K * (f p * f p + f p' * f p') / (C * C) ∧
        (f p - f p') / C - (r p - r p') ≤ 52 * d / (1000000 * C) + K * (f p * f p + f p' * f p') / (C * C)) := by
    intro K K' hK p p' d
    refine and_congr (G5_tol hC hK) ?_
    have := G5_tol (x := r p' - r p) (y := f p' - f p) (d := d) (S := f p * f p + f p' * f p') hC hK
    rwa [show (r p' - r p) * C - (f p' - f p) = f p - f p' - (r p - r p') * C by constructive_ring,
      show r p' - r p - (f p' - f p) / C = (f p - f p') / C - (r p - r p') by
        rw [div_def, div_def]; constructive_ring] at this
  constructor
  · rintro ⟨K', h⟩
    refine ⟨K' * C * (1000000 : α)⁻¹, fun p p' d hd hd0 => (side _ K' ?_ p p' d).mp (h p p' d ?_ ?_)⟩
    · calc K' * C = K' * C * (1000000 * (1000000 : α)⁻¹) := by rw [j]; constructive_ring
        _ = _ := by constructive_ring
    all_goals rcases hd with rfl | rfl <;> constructive_linarith
  · rintro ⟨K, h⟩
    have hK : 1000000 * K * C⁻¹ * C = 1000000 * K := by
      calc _ = 1000000 * K * (C * C⁻¹) := by constructive_ring
        _ = _ := by rw [i]; constructive_ring
    refine ⟨1000000 * K * C⁻¹, fun p p' d h1 h2 => ?_⟩
    -- the size of the difference is one of the two, and the tolerance only grows with d
    have grow : ∀ e : α, e ≤ d → (52 * e + 1000000 * K * C⁻¹ * (f p * f p + f p' * f p') : α) ≤
        52 * d + 1000000 * K * C⁻¹ * (f p * f p + f p' * f p') := by
      intro e he
      generalize 1000000 * K * C⁻¹ * (f p * f p + f p' * f p') = w
      constructive_linarith
    rcases le_total (a := (0 : α)) (b := f p - f p') with s | s
    · have := (side _ _ hK p p' _).mpr (h p p' _ (.inl rfl) s)
      exact ⟨le_trans this.1 (grow _ h1), le_trans this.2 (grow _ h1)⟩
    · have := (side _ _ hK p p' _).mpr (h p p' _ (.inr rfl) (by constructive_linarith))
      exact ⟨le_trans this.1 (grow _ h2), le_trans this.2 (grow _ h2)⟩

theorem G5_iff : Goals.G5 cs g ↔
    0 < cs.c ∧ (∃ p, g.potential p = 0) ∧
    (∀ ε : α, 0 < ε → ∃ p, g.potential p ≠ 0 ∧ -ε ≤ g.potential p ∧ g.potential p ≤ ε) ∧
    ∃ K : α, ∀ p p', ∀ d : α,
      (d = g.potential p - g.potential p' ∨ d = g.potential p' - g.potential p) → 0 ≤ d →
      Near (sc := F) (g.clockRate p - g.clockRate p') ((g.potential p - g.potential p') / (cs.c * cs.c) : α)
        (52 * d / ((ofInt (10^6) : (F).S) * (cs.c * cs.c)) +
          K * (g.potential p * g.potential p + g.potential p' * g.potential p') / (cs.c * cs.c * cs.c * cs.c) : α) := by
  refine and_congr_right fun hc => and_congr_right fun _ => and_congr ?_ ?_
  · simp only [apart_iff_ne (α := α)]
  unfold NearPart Near
  rw [show (ofInt (10^6) : (F).S) = (1000000 : α) from ofInt_ofNat 1000000,
    show (cs.c * cs.c * cs.c * cs.c : α) = cs.c * cs.c * (cs.c * cs.c) by constructive_ring]
  exact G5_allowance (α := α) (fun p => g.potential p) (fun p => g.clockRate p) (mul_pos hc hc)

/-! ## Light and quantum behaviour -/

theorem L5_iff : Goals.L5 cs k ↔
    0 < cs.c ∧
    (∃ v, 1024 * (cs.c * cs.c) ≤ 10000 * k.speedSq v ∧ 10000 * k.speedSq v ≤ 1225 * (cs.c * cs.c)) ∧
    (∀ v, k.speedSq v < cs.c * cs.c → 0 < k.clockRate v) ∧
    (∀ v, 1089 * (cs.c * cs.c) ≤ 10000 * k.speedSq v → 10000 * k.speedSq v ≤ 1225 * (cs.c * cs.c) →
      Near (sc := F) (k.clockRate v * k.clockRate v * (cs.c * cs.c)) (cs.c * cs.c - k.speedSq v)
        (5 * (cs.c * cs.c) / (ofInt (10^9) : (F).S) : α)) ∧
    ∀ v d, k.speedSq v < cs.c * cs.c → k.distSq d = 0 → k.time (k.boost v d) * k.clockRate v = k.time d := by
  simp only [Goals.L5, nearPart_iff (α := α) (n := 10^9) (by decide)]

theorem Q3_iff : Goals.Q3 q ↔
    (∀ o r a b c, ∀ x y z : α, 0 ≤ x → x * x = q.pairTerm o r a b * q.pairTerm o r a b →
      0 ≤ y → y * y = q.pairTerm o r a c * q.pairTerm o r a c →
      0 ≤ z → z * z = q.pairTerm o r b c * q.pairTerm o r b c →
      Near (sc := F) (q.third o r a b c) 0 (36 * (x + y + z) / 10000 : α)) ∧
    Goals.Q2 q := by
  simp only [Goals.Q3, nearPart_iff' (α := α) 10000 (by decide)]

/-- Q6 for a theory that hands over the state after every outcome, whether or not it can occur (`after'`). -/
theorem Q6_iff (after' : q.Obs → q.Outcome → q.State → q.State) (e : ∀ o r s h, q.after o r s h = after' o r s) :
    Goals.Q6 q ↔ (∃ o r s, 0 < q.prob o r s ∧ q.prob o r s < 1) ∧
      ∀ o r s, q.prob o r s ≠ 0 → q.prob o r (after' o r s) = 1 := by
  simp only [Goals.Q6, e, apart_iff_ne (α := α)]

/-- Q1 for such a theory. -/
theorem Q1_iff (after' : q.Obs → q.Outcome → q.State → q.State) (e : ∀ o r s h, q.after o r s h = after' o r s) :
    Goals.Q1 q ↔ ∃ o o' r r' s, 0 < q.prob o r s ∧ q.prob o r (after' o r s) = 1 ∧
      0 < q.prob o' r' (after' o r s) ∧ q.prob o r (after' o' r' (after' o r s)) < 1 := by
  constructor
  · rintro ⟨o, o', r, r', s, h, h', h1, h2, h3, h4⟩
    rw [e] at h2 h3 h4; rw [e] at h4
    exact ⟨o, o', r, r', s, h1, h2, h3, h4⟩
  · rintro ⟨o, o', r, r', s, h1, h2, h3, h4⟩
    have a : Apart (q.prob o r s) 0 := .inr h1
    have b : Apart (q.prob o' r' (q.after o r s a)) 0 := .inr (by rw [e]; exact h3)
    exact ⟨o, o', r, r', s, a, b, h1, by rw [e]; exact h2, by rw [e]; exact h3, by rw [e, e]; exact h4⟩

theorem Q7_iff : Goals.Q7 q ↔
    (∀ n, q.hydrogenLevel n < q.hydrogenLevel (n + 1) ∧ q.hydrogenLevel n < 0) ∧
    (∀ ε : α, 0 < ε → ∃ n, -ε < q.hydrogenLevel n) ∧
    (∀ x : α, q.boundEnergy x ↔ ∃ n, x = q.hydrogenLevel n) ∧
    ∀ n : Nat, 1 ≤ n → n ≤ 5 →
      Near (sc := F) ((q.hydrogenLevel n - q.hydrogenLevel 0) * ofInt (3 * ((n + 1) * (n + 1))))
        ((q.hydrogenLevel 1 - q.hydrogenLevel 0) * ofInt (4 * ((n + 1) * (n + 1) - 1)))
        ((q.hydrogenLevel 1 - q.hydrogenLevel 0) * (ofInt (4 * ((n + 1) * (n + 1) - 1)) : (F).S) / 500000 : α) := by
  simp only [Goals.Q7, nearPart_iff' (α := α) 500000 (by decide)]

/-! ## What is conserved -/

theorem C1_iff : Goals.C1 c ↔
    c.flow ∧ c.parts ∧ (∀ t p, c.energyOf (c.alone t p) = c.energyOf p) ∧
    (∀ t x, c.energy (c.evolve t x) = c.energy x) ∧ (∃ x y, c.energy x ≠ c.energy y) ∧
    ∃ t x, c.between x = 0 ∧ c.between (c.evolve t x) = 0 ∧
      c.energyOf (c.part 0 (c.evolve t x)) ≠ c.energyOf (c.part 0 x) := by
  simp only [Goals.C1, apart_iff_ne (α := α)]

theorem C2_iff : Goals.C2 c ↔
    c.flow ∧ c.parts ∧ (∀ t p i, c.momentumOf (c.alone t p) i = c.momentumOf p i) ∧
    (∀ t x i, c.momentum (c.evolve t x) i = c.momentum x i) ∧ (∃ x y i, c.momentum x i ≠ c.momentum y i) ∧
    ∃ t x i, c.momentumOf (c.part 0 (c.evolve t x)) i ≠ c.momentumOf (c.part 0 x) i := by
  simp only [Goals.C2, apart_iff_ne (α := α)]

theorem C3_iff : Goals.C3 c ↔
    c.flow ∧ c.parts ∧ (∀ t p i, c.angMomOf (c.alone t p) i = c.angMomOf p i) ∧
    (∀ t x i, c.angMom (c.evolve t x) i = c.angMom x i) ∧ (∃ x y i, c.angMom x i ≠ c.angMom y i) ∧
    ∃ t x i, c.angMomOf (c.part 0 (c.evolve t x)) i ≠ c.angMomOf (c.part 0 x) i := by
  simp only [Goals.C3, apart_iff_ne (α := α)]

theorem C4_iff : Goals.C4 q ↔
    (∀ a b, q.becomes a b → (a.map q.charge).sum = (b.map q.charge).sum) ∧
    (∀ k ch, ch ∈ q.decays k → q.becomes [k] ch) ∧
    (∃ a b, q.becomes a b ∧ a ≠ b ∧ ∃ k, k ∈ a ∧ q.charge k ≠ 0) ∧
    ∃ k, q.free k ∧ q.charge k ≠ 0 ∧ q.decays k = [] := by
  simp only [Goals.C4, apart_iff_ne (α := α)]

/-! ## The universe as a whole -/

theorem K1_iff : Goals.K1 u ↔
    0 < u.scale u.now ∧
    (∃ H : α, 0 < H ∧ u.growsAt H ∧ u.hubble H) ∧
    ∀ t h, t ≤ u.now → u.scale u.now ≤ (22 * u.scale t / 10 : α) →
      Near (sc := F) (u.stretch t h * u.scale t) (u.scale u.now) (2 * u.scale u.now / 100 : α) := by
  have ten : (0 : α) < 10 := ofNat_pos 9
  simp only [Goals.K1, nearPart_iff' (α := α) 100 (by decide), mul_le_iff_le_div ten]

/-- The photon law read through n: 1 + 1/n multiplies exactly when n₀·n·(n₁ + 1) = n₁·(n₀ + 1)·(n + 1). -/
theorem photon_law {n₀ n n₁ : α} (h₀ : 0 < n₀) (h : 0 < n) (h₁ : 0 < n₁) :
    n₀ * n * (n₁ + 1) = n₁ * (n₀ + 1) * (n + 1) ↔ 1 + 1 / n₁ = (1 + 1 / n₀) * (1 + 1 / n) := by
  have i₀ := mul_inv_cancel n₀ (ne_of_gt h₀)
  have i := mul_inv_cancel n (ne_of_gt h)
  have i₁ := mul_inv_cancel n₁ (ne_of_gt h₁)
  have pos : n₀ * n * n₁ ≠ 0 := ne_of_gt (mul_pos (mul_pos h₀ h) h₁)
  have l : n₀ * n * n₁ * (1 + 1 / n₁) = n₀ * n * (n₁ + 1) := by
    rw [div_def]; calc _ = n₀ * n * (n₁ + n₁ * n₁⁻¹) := by constructive_ring
      _ = _ := by rw [i₁]
  have r : n₀ * n * n₁ * ((1 + 1 / n₀) * (1 + 1 / n)) = n₁ * (n₀ + 1) * (n + 1) := by
    rw [div_def, div_def]
    calc _ = n₁ * (n₀ + n₀ * n₀⁻¹) * (n + n * n⁻¹) := by constructive_ring
      _ = _ := by rw [i₀, i]
  constructor
  · intro e; exact mul_left_cancel_of_ne_zero pos (by rw [l, r, e])
  · intro e; rw [← l, ← r, e]

theorem K3_iff : Goals.K3 u ↔
    (∀ T ν hT hν, 0 < u.occupancyT T ν hT hν) ∧
    (∀ T ν ν' hT hν hν', ν ≤ ν' → u.occupancyT T ν' hT hν' ≤ u.occupancyT T ν hT hν) ∧
    (∀ T hT, ∃ ν₀ h₀, ∀ ν hν h,
      (1 + 1 / u.occupancyT T (ν + ν₀) hT h : α) = (1 + 1 / u.occupancyT T ν₀ hT h₀) * (1 + 1 / u.occupancyT T ν hT hν)) ∧
    (∀ l T ν hT hν hT' hν', 0 < l → u.occupancyT (l * T) (l * ν) hT' hν' = u.occupancyT T ν hT hν) ∧
    (∀ d d', 0 < u.afterglowTemp d ∧
      Near (sc := F) (u.afterglowTemp d) (u.afterglowTemp d') (u.afterglowTemp d / 1000 : α)) ∧
    ∃ d d', u.afterglowTemp d ≠ u.afterglowTemp d' := by
  simp only [Goals.K3, nearPart_iff' (α := α) 1000 (by decide), apart_iff_ne (α := α)]
  refine and_congr_right fun pos => and_congr_right fun _ => and_congr_left fun _ => ?_
  exact forall_congr' fun T => forall_congr' fun hT => exists_congr fun ν₀ => exists_congr fun h₀ =>
    forall_congr' fun ν => forall_congr' fun hν => forall_congr' fun h =>
      photon_law (pos T ν₀ hT h₀) (pos T ν hT hν) (pos T _ hT h)

theorem K5_iff : Goals.K5 u ↔
    u.matterStart < u.matterEnd ∧ 0 < u.contrast u.matterStart ∧ 0 < u.scale u.matterStart ∧
    (∀ t t', u.matterStart ≤ t → t < t' → t' ≤ u.matterEnd → u.contrast t < u.contrast t') ∧
    ∀ t, u.matterStart ≤ t → t ≤ u.matterEnd →
      Near (sc := F) (u.contrast t * u.scale u.matterStart) (u.contrast u.matterStart * u.scale t)
        (u.contrast u.matterStart * u.scale t / 10 : α) := by
  simp only [Goals.K5, nearPart_iff' (α := α) 10 (by decide)]

/-- K6's tolerance multiplied by 10000·c². -/
theorem K6_tol {c x y t : α} (hc : 0 < c) :
    10000 * (x * (c * c) - y * (c * c)) ≤ t ↔ x - y ≤ t / (10000 * c * c) := by
  rw [← mul_le_iff_le_div (mul_pos (mul_pos (ofNat_pos 9999) hc) hc),
    show 10000 * (x * (c * c) - y * (c * c)) = 10000 * c * c * (x - y) by constructive_ring]

theorem K6_iff : Goals.K6 cs u ↔
    0 < cs.c ∧ ∃ H : α, 0 < H ∧ u.hubble H ∧ ∀ L : α, 0 < L → H * L ≤ cs.c →
      Near (sc := F) (u.angleExcess L) 0 (44 * (H * L) * (H * L) / (10000 * cs.c * cs.c) : α) := by
  refine and_congr_right fun hc => exists_congr fun H => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun L => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have side : ∀ x y t : α, 10000 * (x * (cs.c * cs.c) - y * (cs.c * cs.c)) ≤ t ↔ x - y ≤ t / (10000 * cs.c * cs.c) :=
    fun _ _ _ => K6_tol (α := α) hc
  unfold NearPart Near
  rw [show (ofInt 10000 : (F).S) = (10000 : α) from ofInt_ofNat 10000]
  have z : (0 : α) = 0 * (cs.c * cs.c) := (zero_mul _).symm
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(side _ 0 _).mp (by rw [← z]; exact h1), (side 0 _ _).mp (by rw [← z]; exact h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by have := (side _ 0 _).mpr h1; rwa [← z] at this, by have := (side 0 _ _).mpr h2; rwa [← z] at this⟩

end RealityCheck.Agreement
