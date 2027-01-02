import RealityCheck.WaveRules

/-!
# Spreads read on a grid close in on the wave's

On a grid of step h, momentum is read from a wave's two neighbours: −i·c times the height one step up less the height one step down, with c = 1/(2h)
(`gridMomentum`, `GridWaves.momentum` away from the ends). Add up the squared spreads read that way over the grid's places, and the sums settle on the
wave's own squared spread in momentum over the stretch (`grid_momentum`). For place the grid's sum is a step sum already, and `Area.HasArea` says
what it settles on. The average momentum settles too (`grid_average`). This is one stretch of fixed length, and the places next to its two
ends read the wave just outside it, where `GridWaves.momentum` reads 0. Passing the grid's own bound to the whole line takes grids that widen as they
get finer: `WideGrid`.

The picture: from one place to the one two steps on, a smooth wave goes along its slope at the first of them, with a miss of the size of h². So what
the grid reads at a place is the slope one step back, with a miss of the size of h (`near_slope`), and a row of boxes read one step back differs from
the row by its two ends only.

Known mathematics (the central difference). On any numbers a theory can bring; core Lean only, no choice.
-/

namespace RealityCheck.GridLimit

open Lean.Grind Constructive ConstructiveOrderedField Exchange Slope Area WaveUncertainty

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

variable {V : Type} (K : InnerProduct α V)

/-- **Momentum read from the two neighbours**, a step h away: −i·c·(f(x + h) − f(x − h)), with c = 1/(2h). -/
def gridMomentum (c h : α) (f : α → V) (x : α) : V :=
  K.smul (-(Cx.I * Cx.ofScalar c)) (K.add (f (x + h)) (K.smul (-1) (f (x - h))))

/-- States that overlap alike with every state have the same size. -/
theorem size_of_overlaps {d g : V} (same : ∀ u, K.inner u d = K.inner u g) : (K.inner d d).re = (K.inner g g).re := by
  rw [same d, K.inner_conj g d, same g]; rfl

/-- The size of y, from z and what y has beyond it. -/
theorem size_from (y z : V) : (K.inner y y).re = (K.inner z z).re + (K.inner (K.add y (K.smul (-1) z)) (K.add y (K.smul (-1) z))).re
    + 2 * (K.inner z (K.add y (K.smul (-1) z))).re := by
  rw [K.inner_add z, K.inner_smul z, K.inner_add, K.inner_smul, K.add_inner, K.add_inner, K.smul_inner, K.smul_inner, K.inner_conj z y]
  generalize K.inner y y = a; generalize K.inner z z = b; generalize K.inner z y = w
  show a.re = b.re + (a.re + (-1 * w.re - - -(0 : α) * w.im)
      + (-1 * (w.re + (-1 * b.re - - -(0 : α) * b.im)) - -(0 : α) * (-w.im + (-1 * b.im + - -(0 : α) * b.re))))
    + 2 * (w.re + (-1 * b.re - -(0 : α) * b.im))
  constructive_ring

variable {K} {f f' : α → V}

/-- **What the grid reads at x is what the wave has at x − h, to within the step**: off any centre q, the two differ by a value whose squared size is a
fixed number times h². M bounds the two steps on from x − h, and B the slope there. -/
theorem near_slope_at {M B : α} (M0 : 0 ≤ M) (q : α) {x h c : α} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hc : 2 * (h * c) = 1)
    (one : ∃ e, f x = K.add (K.add (f (x - h)) (K.smul (Cx.ofScalar h) (f' (x - h)))) e ∧ (K.inner e e).re ≤ M * (h * h * (h * h)))
    (twice : ∃ e, f (x + h) = K.add (K.add (f (x - h)) (K.smul (Cx.ofScalar (2 * h)) (f' (x - h)))) e ∧
      (K.inner e e).re ≤ M * (2 * h * (2 * h) * (2 * h * (2 * h))))
    (slope : (K.inner (f' (x - h)) (f' (x - h))).re ≤ B) :
    (K.inner (K.add (K.about q (gridMomentum K c h f x) (f x)) (K.smul (-1) (offMomentum K q f f' (x - h))))
      (K.add (K.about q (gridMomentum K c h f x) (f x)) (K.smul (-1) (offMomentum K q f f' (x - h))))).re
      ≤ (2 * (4 * M) + 2 * (2 * (q * q * B) + 2 * (q * q * M))) * (h * h) := by
  have two : (0 : α) ≤ 2 := le_of_lt two_pos
  have four : (0 : α) ≤ 4 := le_of_lt four_pos
  have qq := mul_self_nonneg q
  obtain ⟨e, step, small⟩ := one; obtain ⟨e', step', small'⟩ := twice
  have same : ∀ u, K.inner u (K.add (K.about q (gridMomentum K c h f x) (f x)) (K.smul (-1) (offMomentum K q f f' (x - h))))
      = K.inner u (K.add (K.smul (-(Cx.I * Cx.ofScalar c)) e')
        (K.add (K.smul (Cx.ofScalar (-(q * h))) (f' (x - h))) (K.smul (Cx.ofScalar (-q)) e))) := fun u => by
    unfold gridMomentum offMomentum InnerProduct.about
    rw [step, step']
    simp only [K.inner_add, K.inner_smul]
    generalize K.inner u (f (x - h)) = a; generalize K.inner u (f' (x - h)) = b
    generalize K.inner u e = d; generalize K.inner u e' = d'
    have k : Cx.ofScalar c * Cx.ofScalar (2 * h) = (1 : Cx α) := by
      have k : Cx.ofScalar c * Cx.ofScalar (2 * h) = Cx.ofScalar 1 := by
        rw [← Cx.ofScalar_mul, show c * (2 * h) = 2 * (h * c) by constructive_ring, hc]
      exact k
    rw [show Cx.ofScalar (-(q * h)) = -(Cx.ofScalar q * Cx.ofScalar h) by rw [Cx.ofScalar_neg, Cx.ofScalar_mul], Cx.ofScalar_neg]
    generalize Cx.ofScalar (2 * h) = t at *; generalize Cx.ofScalar c = c' at *; generalize Cx.ofScalar q = q'; generalize Cx.ofScalar h = h'
    calc -(Cx.I * c') * (a + t * b + d' + -1 * a) + -q' * (a + h' * b + d) + -1 * (-Cx.I * b + -q' * a)
        = -Cx.I * (c' * t) * b + Cx.I * b + (-(Cx.I * c') * d' + (-(q' * h') * b + -q' * d)) := by constructive_ring
      _ = -(Cx.I * c') * d' + (-(q' * h') * b + -q' * d) := by rw [k]; constructive_ring
  rw [size_of_overlaps K same]
  have hh := mul_self_nonneg h
  have outer := size_add_le K (K.smul (-(Cx.I * Cx.ofScalar c)) e')
    (K.add (K.smul (Cx.ofScalar (-(q * h))) (f' (x - h))) (K.smul (Cx.ofScalar (-q)) e))
  have inner := size_add_le K (K.smul (Cx.ofScalar (-(q * h))) (f' (x - h))) (K.smul (Cx.ofScalar (-q)) e)
  rw [size_smul K (-(Cx.I * Cx.ofScalar c)), Cx.normSq_neg, Cx.normSq_mul, Cx.normSq_I, Cx.normSq_ofScalar] at outer
  rw [size_scaled, size_scaled] at inner
  generalize (K.inner (K.add (K.smul (Cx.ofScalar (-(q * h))) (f' (x - h))) (K.smul (Cx.ofScalar (-q)) e))
    (K.add (K.smul (Cx.ofScalar (-(q * h))) (f' (x - h))) (K.smul (Cx.ofScalar (-q)) e))).re = i at *
  refine le_trans outer ?_
  generalize (K.inner e e).re = z at *; generalize (K.inner e' e').re = z' at *; generalize (K.inner (f' (x - h)) (f' (x - h))).re = r at *
  -- c²·(2h)⁴ is 4h²
  have big : c * c * (M * (2 * h * (2 * h) * (2 * h * (2 * h)))) = 4 * M * (h * h) := by
    calc c * c * (M * (2 * h * (2 * h) * (2 * h * (2 * h)))) = 2 * (h * c) * (2 * (h * c)) * (4 * M * (h * h)) := by constructive_ring
      _ = 4 * M * (h * h) := by rw [hc]; constructive_ring
  have p1 := mul_nonneg (mul_self_nonneg c) (le_iff_sub_nonneg.mp small')
  rw [show c * c * (M * (2 * h * (2 * h) * (2 * h * (2 * h))) - z') = c * c * (M * (2 * h * (2 * h) * (2 * h * (2 * h)))) - c * c * z' by
    constructive_ring, big] at p1
  have p2 := mul_nonneg (mul_nonneg qq hh) (le_iff_sub_nonneg.mp slope)
  have p3 := mul_nonneg qq (le_iff_sub_nonneg.mp small)
  -- a step no longer than 1 has h⁴ at most h²
  have short := le_iff_sub_nonneg.mp (mul_self_le_of_within h1 (le_trans (le_of_eq_add (c := 1) (by constructive_ring) (le_of_lt zero_lt_one)) h0))
  have p4 := mul_nonneg (mul_nonneg qq (mul_nonneg M0 hh)) short
  have p5 := le_iff_sub_nonneg.mp inner
  exact le_of_eq_add (c := 2 * (4 * M * (h * h) - c * c * z') + 2 * (2 * (-(q * h) * -(q * h) * r) + 2 * (-q * -q * z) - i)
      + 4 * (q * q * (h * h) * (B - r)) + 4 * (q * q * (M * (h * h * (h * h)) - z)) + 4 * (q * q * (M * (h * h)) * (1 * 1 - h * h)))
    (by constructive_ring)
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg two p1) (mul_nonneg two p5)) (mul_nonneg four p2)) (mul_nonneg four p3))
      (mul_nonneg four p4))

/-- The number that stands before h² is not below 0. -/
theorem miss_nonneg {M B : α} (M0 : 0 ≤ M) (B0 : 0 ≤ B) (q : α) : 0 ≤ 2 * (4 * M) + 2 * (2 * (q * q * B) + 2 * (q * q * M)) := by
  have two : (0 : α) ≤ 2 := le_of_lt two_pos
  have qq := mul_self_nonneg q
  exact add_nonneg (mul_nonneg two (mul_nonneg (le_of_lt four_pos) M0))
    (mul_nonneg two (add_nonneg (mul_nonneg two (mul_nonneg qq B0)) (mul_nonneg two (mul_nonneg qq M0))))

/-- So on every stretch one number C does, for any smooth wave. -/
theorem near_slope (wave : SmoothWave K f f') (q : α) {L : α} (L0 : 0 ≤ L) : ∃ C, 0 ≤ C ∧ ∀ x h c, 0 ≤ h → h ≤ 1 → 2 * (h * c) = 1 →
    -L ≤ x - h → x + h ≤ L →
    (K.inner (K.add (K.about q (gridMomentum K c h f x) (f x)) (K.smul (-1) (offMomentum K q f f' (x - h))))
      (K.add (K.about q (gridMomentum K c h f x) (f x)) (K.smul (-1) (offMomentum K q f f' (x - h))))).re ≤ C * (h * h) := by
  obtain ⟨M, M0, even⟩ := wave.even L L0; obtain ⟨B, bounded⟩ := wave.bounded L L0
  have B0 : 0 ≤ B := le_trans (K.inner_nonneg _) (bounded L (stretch L0) (le_refl L)).1
  refine ⟨_, miss_nonneg M0 B0 q, fun x h c h0 h1 hc lo hi => ?_⟩
  have up : x - h ≤ x := le_of_eq_add (c := h) (by constructive_ring) h0
  have on : x ≤ x + h := le_of_eq_add rfl h0
  have one := even (x - h) x lo up (le_trans on hi)
  have twice := even (x - h) (x + h) lo (le_trans up on) hi
  rw [show x - (x - h) = h by constructive_ring] at one
  rw [show x + h - (x - h) = 2 * h by constructive_ring] at twice
  exact near_slope_at M0 q h0 h1 hc one twice (bounded (x - h) lo (le_trans up (le_trans on hi))).2

/-- Off any centre, the wave's part in momentum is no larger than its slope and its height allow. -/
theorem size_offMomentum_le (q : α) (x : α) {B : α} (height : (K.inner (f x) (f x)).re ≤ B) (slope : (K.inner (f' x) (f' x)).re ≤ B) :
    (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re ≤ 2 * B + 2 * (q * q * B) := by
  have two : (0 : α) ≤ 2 := le_of_lt two_pos
  have k := size_add_le K (K.smul (-Cx.I) (f' x)) (K.smul (-(Cx.ofScalar q)) (f x))
  rw [size_smul, size_smul, Cx.normSq_neg, Cx.normSq_neg, Cx.normSq_I, Cx.normSq_ofScalar] at k
  refine le_trans k ?_
  exact le_of_eq_add (c := 2 * (B - (K.inner (f' x) (f' x)).re) + 2 * (q * q * (B - (K.inner (f x) (f x)).re))) (by constructive_ring)
    (add_nonneg (mul_nonneg two (le_iff_sub_nonneg.mp slope)) (mul_nonneg two (mul_nonneg (mul_self_nonneg q) (le_iff_sub_nonneg.mp height))))

/-- A row read one step back is the row but for its two ends. -/
theorem sumTo_back (g : Nat → α) : ∀ n, sumTo n (fun k => g (k + 1)) + g 0 = sumTo n g + g n
  | 0 => rfl
  | n + 1 => by
    have ih := sumTo_back g n
    show sumTo n (fun k => g (k + 1)) + g (n + 1) + g 0 = sumTo n g + g n + g (n + 1)
    calc sumTo n (fun k => g (k + 1)) + g (n + 1) + g 0 = sumTo n (fun k => g (k + 1)) + g 0 + g (n + 1) := by constructive_ring
      _ = sumTo n g + g n + g (n + 1) := by rw [ih]

/-- **The squared spread in momentum, read on the grid, settles on the wave's**, over any stretch and about any centre q. In plain words: read momentum
from neighbours at each place of a fine enough grid, square, and add up; the sum is as near to the wave's own as you like. -/
theorem grid_momentum (wave : SmoothWave K f f') (q : α) {L W : α} (L0 : 0 ≤ L)
    (area : HasArea (fun x => (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re) (-L) L W) {ε : α} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (n : Nat) (h c : α), 0 ≤ h → h < δ → 2 * (h * c) = 1 → (n : α) * h = L - -L →
      Within (boxes (fun x => (K.inner (K.about q (gridMomentum K c h f x) (f x)) (K.about q (gridMomentum K c h f x) (f x))).re) (-L) h n)
        W ε := by
  have o := le_of_lt (zero_lt_one (α := α))
  have two : (0 : α) ≤ 2 := le_of_lt two_pos
  have l0 := add_nonneg L0 o
  have qq := mul_self_nonneg q
  obtain ⟨C, C0, near⟩ := near_slope wave q l0
  obtain ⟨B, bounded⟩ := wave.bounded (L + 1) l0
  have B0 : 0 ≤ B := le_trans (K.inner_nonneg _) (bounded (L + 1) (stretch l0) (le_refl _)).1
  obtain ⟨Z, eZ⟩ : ∃ Z, Z = 2 * B + 2 * (q * q * B) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [eZ]; exact add_nonneg (mul_nonneg two B0) (mul_nonneg two (mul_nonneg qq B0))
  -- the wave's own part off q is bounded
  have size : ∀ x, -(L + 1) ≤ x → x ≤ L + 1 → (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re ≤ Z := fun x lo hi => by
    rw [eZ]; exact size_offMomentum_le q x (bounded x lo hi).1 (bounded x lo hi).2
  obtain ⟨D, eD⟩ : ∃ D, D = C + 2 * (Z + C) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [eD]; exact add_nonneg C0 (mul_nonneg two (add_nonneg Z0 C0))
  have LL := add_nonneg L0 L0
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨κ, hκ, share⟩ := exists_share hη (add_nonneg (mul_nonneg D0 LL) Z0)
  obtain ⟨δ, hδ, settle⟩ := area η hη
  obtain ⟨δ', hδ', dκ, d1⟩ := exists_below_both hκ (zero_lt_one (α := α))
  obtain ⟨d, hd, dδ, dδ'⟩ := exists_below_both hδ hδ'
  refine ⟨d, hd, fun n h c h0 hh hc fill => ?_⟩
  have hκ' := le_of_lt (lt_trans (lt_trans hh dδ') dκ)
  have h1 := le_of_lt (lt_trans (lt_trans hh dδ') d1)
  have g1 := le_iff_sub_nonneg.mp h1
  obtain ⟨S, eS⟩ : ∃ S : α → α, S = fun x => (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re := ⟨_, rfl⟩
  obtain ⟨G, eG⟩ : ∃ G : α → α, G = fun x => (K.inner (K.about q (gridMomentum K c h f x) (f x)) (K.about q (gridMomentum K c h f x) (f x))).re :=
    ⟨_, rfl⟩
  rw [← eS] at settle
  rw [← eG]
  have S0 : ∀ x, 0 ≤ S x := fun x => by rw [eS]; exact K.inner_nonneg _
  have Sz : ∀ x, -(L + 1) ≤ x → x ≤ L + 1 → S x ≤ Z := fun x lo hi => by rw [eS]; exact size x lo hi
  -- at each place the grid reads the wave one step back, to within D·h
  have read : ∀ x, -L ≤ x → x ≤ L → Within (G x) (S (x - h)) (D * h) := fun x lo hi => by
    have lo := le_iff_sub_nonneg.mp lo; have hi := le_iff_sub_nonneg.mp hi
    have left : -(L + 1) ≤ x - h := le_of_eq_add (c := (x - -L) + (1 - h)) (by constructive_ring) (add_nonneg lo g1)
    have right : x + h ≤ L + 1 := le_of_eq_add (c := (L - x) + (1 - h)) (by constructive_ring) (add_nonneg hi g1)
    have back : x - h ≤ L + 1 := le_trans (le_of_eq_add (c := h + h) (by constructive_ring) (add_nonneg h0 h0)) right
    have miss := near x h c h0 h1 hc left right
    have Zs := size (x - h) left back
    obtain ⟨up, down⟩ := overlap_within K Zs miss (mul_nonneg (add_nonneg Z0 C0) h0) (le_of_eq_add
      (c := (Z * Z + C * C + Z * C) * (h * h)) (by constructive_ring)
      (mul_nonneg (add_nonneg (add_nonneg (mul_self_nonneg Z) (mul_self_nonneg C)) (mul_nonneg Z0 C0)) (mul_self_nonneg h)))
    have tail := K.inner_nonneg (K.add (K.about q (gridMomentum K c h f x) (f x)) (K.smul (-1) (offMomentum K q f f' (x - h))))
    have split := size_from K (K.about q (gridMomentum K c h f x) (f x)) (offMomentum K q f f' (x - h))
    rw [eS, eG, eD]
    show Within (K.inner (K.about q (gridMomentum K c h f x) (f x)) (K.about q (gridMomentum K c h f x) (f x))).re
      (K.inner (offMomentum K q f f' (x - h)) (offMomentum K q f f' (x - h))).re _
    rw [split]
    generalize K.add (K.about q (gridMomentum K c h f x) (f x)) (K.smul (-1) (offMomentum K q f f' (x - h))) = v at *
    generalize offMomentum K q f f' (x - h) = z at *
    have miss := le_iff_sub_nonneg.mp miss; have up := le_iff_sub_nonneg.mp up; have down := le_iff_sub_nonneg.mp down
    have short := mul_nonneg (mul_nonneg C0 h0) g1
    generalize (K.inner z z).re = s at *; generalize (K.inner v v).re = t at *; generalize (K.inner z v).re = w at *
    constructor
    · exact le_of_eq_add (c := (C * (h * h) - t) + 2 * ((Z + C) * h - w) + C * h * (1 - h)) (by constructive_ring)
        (add_nonneg (add_nonneg miss (mul_nonneg two up)) short)
    · exact le_of_eq_add (c := t + 2 * (w - -((Z + C) * h)) + C * h) (by constructive_ring)
        (add_nonneg (add_nonneg tail (mul_nonneg two down)) (mul_nonneg C0 h0))
  -- so the grid's row is near the wave's row read one step back
  have rows := walk (u := fun k => h * sumTo k (fun j => G (stop (-L) h j))) (g := fun k => S (stop (-L) h k - h)) (h := h) (c := h * (D * h)) n
    fun k hk => by
      have inside := stop_inside h0 fill (Nat.le_of_lt hk)
      obtain ⟨a, b⟩ := (read _ inside.1 inside.2).gaps
      show Within (h * (sumTo k (fun j => G (stop (-L) h j)) + G (stop (-L) h k)))
        (h * sumTo k (fun j => G (stop (-L) h j)) + h * S (stop (-L) h k - h)) (h * (D * h))
      generalize sumTo k (fun j => G (stop (-L) h j)) = T; generalize G (stop (-L) h k) = y at *; generalize S (stop (-L) h k - h) = z at *
      exact ⟨le_of_eq_add (c := h * (z + D * h - y)) (by constructive_ring) (mul_nonneg h0 a),
        le_of_eq_add (c := h * (y + D * h - z)) (by constructive_ring) (mul_nonneg h0 b)⟩
  have rows : Within (h * sumTo n (fun j => G (stop (-L) h j))) (h * 0 + h * sumTo n (fun k => S (stop (-L) h k - h))) ((n : α) * (h * (D * h))) :=
    rows
  have ends := sumTo_back (fun k => S (stop (-L) h k - h)) n
  have ends : sumTo n (fun k => S (stop (-L) h k)) + S (stop (-L) h 0 - h) = sumTo n (fun k => S (stop (-L) h k - h)) + S (stop (-L) h n - h) := by
    rw [← ends, show (fun k => S (stop (-L) h k)) = fun k => S (stop (-L) h (k + 1) - h) from funext fun k => congrArg S
      (show stop (-L) h k = stop (-L) h (k + 1) - h by rw [stop_succ]; constructive_ring)]
  have first := stop_inside h0 fill (Nat.zero_le n); have last := stop_inside h0 fill (Nat.le_refl n)
  have inRange : ∀ x, -L ≤ x → x ≤ L → S (x - h) ≤ Z := fun x lo hi => Sz _
    (le_of_eq_add (c := (x - -L) + (1 - h)) (by constructive_ring) (add_nonneg (le_iff_sub_nonneg.mp lo) g1))
    (le_of_eq_add (c := (L - x) + h + 1) (by constructive_ring) (add_nonneg (add_nonneg (le_iff_sub_nonneg.mp hi) h0) o))
  have a1 := inRange _ first.1 first.2; have b1 := inRange _ last.1 last.2
  have a0 := S0 (stop (-L) h 0 - h); have b0 := S0 (stop (-L) h n - h)
  have whole : Within (h * sumTo n (fun k => S (stop (-L) h k))) W η := settle n h h0 (lt_trans hh dδ) fill
  have room : (D * (L + L) + Z) * h ≤ η := le_trans
    (le_of_eq_add (c := (D * (L + L) + Z) * (κ - h)) (by constructive_ring)
      (mul_nonneg (add_nonneg (mul_nonneg D0 LL) Z0) (le_iff_sub_nonneg.mp hκ'))) share
  have count : (n : α) * (h * (D * h)) = D * (L + L) * h := by
    calc (n : α) * (h * (D * h)) = (n : α) * h * (D * h) := by constructive_ring
      _ = D * (L + L) * h := by rw [fill]; constructive_ring
  rw [count] at rows
  show Within (h * sumTo n (fun j => G (stop (-L) h j))) W ε
  obtain ⟨r1, r2⟩ := rows.gaps; obtain ⟨w1, w2⟩ := whole.gaps
  have a1 := mul_nonneg h0 (le_iff_sub_nonneg.mp a1); have b1 := mul_nonneg h0 (le_iff_sub_nonneg.mp b1)
  have a0 := mul_nonneg h0 a0; have b0 := mul_nonneg h0 b0
  have room := le_iff_sub_nonneg.mp room; have fits := le_iff_sub_nonneg.mp fits
  generalize sumTo n (fun j => G (stop (-L) h j)) = g at *; generalize sumTo n (fun k => S (stop (-L) h k)) = s at *
  generalize sumTo n (fun k => S (stop (-L) h k - h)) = s' at *
  generalize S (stop (-L) h 0 - h) = a at *; generalize S (stop (-L) h n - h) = b at *
  have e : s' = s + a - b := by
    calc s' = s' + b - b := by constructive_ring
      _ = s + a - b := by rw [← ends]
  subst e
  exact ⟨le_of_eq_add (c := (h * 0 + h * (s + a - b) + D * (L + L) * h - h * g) + (W + η - h * s) + h * (Z - a) + h * b
        + (η - (D * (L + L) + Z) * h) + (ε - 2 * η)) (by constructive_ring)
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg r1 w1) a1) b0) room) fits),
    le_of_eq_add (c := (h * g + D * (L + L) * h - (h * 0 + h * (s + a - b))) + (h * s + η - W) + h * (Z - b) + h * a
        + (η - (D * (L + L) + Z) * h) + (ε - 2 * η)) (by constructive_ring)
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg r2 w2) b1) a0) room) fits)⟩

/-- **The average momentum, read on the grid, settles on the wave's too.** The picture: move the centre from 0 to 1, and the squared spread changes
by the size less twice the average, on the grid as on the line, so the two spreads and the size say what the average is. -/
theorem grid_average (wave : SmoothWave K f f') {L N W M : α} (L0 : 0 ≤ L) (size : HasArea (fun x => (K.inner (f x) (f x)).re) (-L) L N)
    (square : HasArea (fun x => (K.inner (K.smul (-Cx.I) (f' x)) (K.smul (-Cx.I) (f' x))).re) (-L) L W)
    (mean : HasArea (fun x => (K.inner (K.smul (-Cx.I) (f' x)) (f x)).re) (-L) L M) {ε : α} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (n : Nat) (h c : α), 0 ≤ h → h < δ → 2 * (h * c) = 1 → (n : α) * h = L - -L →
      Within (boxes (fun x => (K.inner (gridMomentum K c h f x) (f x)).re) (-L) h n) M ε := by
  have about : ∀ q, HasArea (fun x => (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re) (-L) L
      (W + q * q * N + 2 * (-q * M)) := fun q => by
    have k := (square.add (size.scaled (q * q))).add ((mean.scaled (-q)).scaled 2)
    have same : (fun x => (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re)
        = fun x => (K.inner (K.smul (-Cx.I) (f' x)) (K.smul (-Cx.I) (f' x))).re + q * q * (K.inner (f x) (f x)).re
          + 2 * (-q * (K.inner (K.smul (-Cx.I) (f' x)) (f x)).re) := funext fun x => size_about K q (K.smul (-Cx.I) (f' x)) (f x)
    rw [same]; exact k
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨δ₀, h₀, near₀⟩ := grid_momentum wave 0 L0 (about 0) hη
  obtain ⟨δ₁, h₁, near₁⟩ := grid_momentum wave 1 L0 (about 1) hη
  obtain ⟨δ₂, h₂, near₂⟩ := size η hη
  obtain ⟨d, hd, d0, d1⟩ := exists_below_both h₀ h₁
  obtain ⟨δ, hδ, dd, d2⟩ := exists_below_both hd h₂
  refine ⟨δ, hδ, fun n h c w0 hh hc fill => ?_⟩
  -- on the grid, too, a new centre changes the spread by the size and the average only
  have split : ∀ q, boxes (fun x => (K.inner (K.about q (gridMomentum K c h f x) (f x)) (K.about q (gridMomentum K c h f x) (f x))).re) (-L) h n
      = boxes (fun x => (K.inner (gridMomentum K c h f x) (gridMomentum K c h f x)).re) (-L) h n
        + q * q * boxes (fun x => (K.inner (f x) (f x)).re) (-L) h n
        + 2 * (-q * boxes (fun x => (K.inner (gridMomentum K c h f x) (f x)).re) (-L) h n) := fun q => by
    unfold boxes
    rw [show (fun k => (K.inner (K.about q (gridMomentum K c h f (stop (-L) h k)) (f (stop (-L) h k)))
        (K.about q (gridMomentum K c h f (stop (-L) h k)) (f (stop (-L) h k)))).re)
      = fun k => (K.inner (gridMomentum K c h f (stop (-L) h k)) (gridMomentum K c h f (stop (-L) h k))).re
        + q * q * (K.inner (f (stop (-L) h k)) (f (stop (-L) h k))).re
        + 2 * (-q * (K.inner (gridMomentum K c h f (stop (-L) h k)) (f (stop (-L) h k))).re) from
      funext fun k => size_about K q (gridMomentum K c h f (stop (-L) h k)) (f (stop (-L) h k))]
    simp only [sumTo_add, sumTo_scale]
    constructive_ring
  have a := near₀ n h c w0 (lt_trans hh (lt_trans dd d0)) hc fill
  have b := near₁ n h c w0 (lt_trans hh (lt_trans dd d1)) hc fill
  have s : Within (boxes (fun x => (K.inner (f x) (f x)).re) (-L) h n) N η := near₂ n h w0 (lt_trans hh d2) fill
  rw [split 0] at a; rw [split 1] at b
  obtain ⟨a1, a2⟩ := a.gaps; obtain ⟨b1, b2⟩ := b.gaps; obtain ⟨s1, s2⟩ := s.gaps
  have fits := le_iff_sub_nonneg.mp fits
  have rest := add_nonneg (add_nonneg fits fits) (le_of_lt hη)
  generalize boxes (fun x => (K.inner (gridMomentum K c h f x) (f x)).re) (-L) h n = m at *
  generalize boxes (fun x => (K.inner (f x) (f x)).re) (-L) h n = r at *
  generalize boxes (fun x => (K.inner (gridMomentum K c h f x) (gridMomentum K c h f x)).re) (-L) h n = z at *
  constructor
  · refine le_iff_sub_nonneg.mpr (of_twice (le_trans (add_nonneg (add_nonneg (add_nonneg a1 s1) b2) rest) (le_of_eq ?_)))
    constructive_ring
  · refine le_iff_sub_nonneg.mpr (of_twice (le_trans (add_nonneg (add_nonneg (add_nonneg a2 s2) b1) rest) (le_of_eq ?_)))
    constructive_ring

end RealityCheck.GridLimit
