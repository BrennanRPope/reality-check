import RealityCheck.GridLimit
import RealityCheck.GridWaves
import RealityCheck.BumpWave
import RealityCheck.PlaneArea

/-!
# A grid that gets wider as it gets finer

Put a wave on n steps of width h from −L to L, and read it as the grid does: nothing comes in past the two ends (`GridWaves.up`, `GridWaves.momentum`).
Let the grid get wider as it gets finer, with half its width times its step held at one number κ (`Row`). Then all that the grid reads settles on what
the wave has on the whole line:

- its size (`wide_size`), and how much it looks like itself moved by one step, which is the left side of the grid's own bound
  (`wide_up`, `GridWaves.grid_uncertainty`),
- its squared spread in place and in momentum about any centres (`wide_place`, `wide_momentum`),
- its average place and momentum (`place_average`, `momentum_average`), which are not divided by its size: for a wave of size 1 they are its
  averages as they stand,
- and its spreads about the averages the grid itself reads (`place_own_centre`, `momentum_own_centre`), which are divided by the grid's own
  size; every fine enough grid has them (`exists_own_average`).

So the grid's exact bound reaches the line's as the grid grows (`bound_from_grids`), and on the constructive reals there are such grids as fine as you
like (`fine_rows`). Held at κ = π, the step is √(2π/n) for n steps, the grid on which the ring's phases are
the line's (`RingPhase`).

**Why wider and finer together.** At the two ends the grid sees the wave cut off: reading 0 past the end L costs about |f(L)|²/(4h). On a fixed
stretch that grows without limit as h shrinks. Here it is L·|f(L)|²/(4κ), and a wave that dies away makes that as small as you like.
Inside, the grid's slope misses by the size of h at each place, and the squares of the misses add to about 2κ·h.

**What is handed over**: a smooth wave (`SmoothWave`) with one bound for all places (`EvenWave`), and its areas with one step length for every stretch
(`Area.WideArea`). The bump wave has both (`wave_even`, `BumpWave.wave_wholes`, `wave_means`).

Known mathematics and physics (Schwinger 1960 for the finite spaces; the central difference). On any numbers a theory can bring, the example on the
constructive reals; core Lean only, no choice.
-/

namespace RealityCheck.WideGrid

open Lean.Grind Constructive ConstructiveOrderedField Exchange Slope Area WaveUncertainty GridLimit GridWaves

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

/-! ## Rows that widen as they get finer -/

/-- **A row of n steps of width h from −L to L**, with half its width times its step held at κ, and c = 1/(2h). -/
structure Row (κ : α) (n : Nat) (h L c : α) : Prop where
  pos : 0 < h
  fill : (n : α) * h = L - -L
  wide : L * h = κ
  half : 2 * (h * c) = 1

/-- **S settles on A along such rows**: fine enough rows, which are then wide ones too, have S as near to A as you like. -/
def Settles (κ : α) (S : Nat → α → α → α → α) (A : α) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ n h L c, Row κ n h L c → h < δ → Within (S n h L c) A ε

variable {κ : α}

/-- Fine rows are as wide as you like. -/
theorem exists_wide (hκ : 0 < κ) {L₀ : α} (L0 : 0 ≤ L₀) : ∃ δ, 0 < δ ∧ ∀ n h L c, Row κ n h L c → h < δ → L₀ ≤ L := by
  obtain ⟨δ, hδ, fits⟩ := exists_share hκ L0
  refine ⟨δ, hδ, fun n h L c row hh => (mul_le_mul_left row.pos).mp ?_⟩
  rw [show h * L = L * h by constructive_ring, row.wide]
  exact le_trans (le_of_eq_add (c := L₀ * (δ - h)) (by constructive_ring) (mul_nonneg L0 (le_of_lt (lt_iff_sub_pos.mp hh)))) fits

/-- **There are such rows, as fine as you like**: with n steps, the width is the root of 2κ/n. It takes a whole number above each
number, and roots. -/
theorem exists_row (above : ∀ a : α, ∃ N : Nat, a ≤ (N : α)) (roots : ∀ a : α, 0 ≤ a → ∃ h, 0 ≤ h ∧ h * h = a) {κ δ : α} (hκ : 0 < κ) (hδ : 0 < δ) : ∃ n h L c, Row κ n h L c ∧ h < δ := by
  have k2 := mul_pos two_pos hκ
  have dd := mul_pos hδ hδ
  -- a whole number of steps n with 2κ < n·δ²
  obtain ⟨q, hq, eq⟩ : ∃ q, 0 < q ∧ δ * δ * q = 1 := ⟨recip _ dd, recip_pos _ dd, mul_recip _ dd⟩
  obtain ⟨N, hN⟩ := above (2 * κ * q)
  have n0 : (0 : α) < ((N + 1 : Nat) : α) := natCast_pos N
  have few : 2 * κ < ((N + 1 : Nat) : α) * (δ * δ) := by
    have g := mul_nonneg (le_of_lt dd) (le_iff_sub_nonneg.mp hN)
    rw [Semiring.natCast_succ]
    generalize ((N : Nat) : α) = M at *
    have e : δ * δ * (M - 2 * κ * q) = M * (δ * δ) - 2 * κ * (δ * δ * q) := by constructive_ring
    rw [e, eq] at g
    exact lt_of_lt_of_le (lt_of_eq_add (c := δ * δ) rfl dd) (le_of_eq_add (c := M * (δ * δ) - 2 * κ * 1) (by constructive_ring) g)
  obtain ⟨w, hw, ew⟩ : ∃ w, 0 < w ∧ ((N + 1 : Nat) : α) * w = 1 := ⟨recip _ n0, recip_pos _ n0, mul_recip _ n0⟩
  have sq := mul_pos k2 hw
  obtain ⟨h, h0, hh⟩ : ∃ h : α, 0 ≤ h ∧ h * h = 2 * κ * w := roots _ (le_of_lt sq)
  have pos : 0 < h := by
    rw [← hh] at sq
    have wide := le_iff_sub_nonneg.mp (size_below h).1
    exact pos_of_mul_pos (add_pos sq zero_lt_one)
      (lt_of_lt_of_le sq (le_of_eq_add (c := (h * h + 1 - h) * h) (by constructive_ring) (mul_nonneg wide h0)))
  obtain ⟨u, hu, eu⟩ : ∃ u, 0 < u ∧ h * u = 1 := ⟨recip _ pos, recip_pos _ pos, mul_recip _ pos⟩
  obtain ⟨t, et⟩ : ∃ t : α, 2 * t = 1 := ⟨recip _ two_pos, mul_recip _ two_pos⟩
  refine ⟨N + 1, h, κ * u, t * u, ⟨pos, ?_, ?_, ?_⟩, ?_⟩
  · calc ((N + 1 : Nat) : α) * h = ((N + 1 : Nat) : α) * h * (h * u) := by rw [eu]; constructive_ring
      _ = ((N + 1 : Nat) : α) * (h * h) * u := by constructive_ring
      _ = ((N + 1 : Nat) : α) * w * (2 * κ * u) := by rw [hh]; constructive_ring
      _ = κ * u - -(κ * u) := by rw [ew]; constructive_ring
  · calc κ * u * h = κ * (h * u) := by constructive_ring
      _ = κ := by rw [eu]; constructive_ring
  · calc 2 * (h * (t * u)) = 2 * t * (h * u) := by constructive_ring
      _ = 1 := by rw [et, eu]; constructive_ring
  · -- δ² − h² = (δ + h)(δ − h) is above 0
    have less : 0 < (δ + h) * (δ - h) := by
      have g := mul_pos hw (lt_iff_sub_pos.mp few)
      rwa [show w * (((N + 1 : Nat) : α) * (δ * δ) - 2 * κ) = ((N + 1 : Nat) : α) * w * (δ * δ) - 2 * κ * w by constructive_ring, ew, ← hh,
        show 1 * (δ * δ) - h * h = (δ + h) * (δ - h) by constructive_ring] at g
    exact lt_iff_sub_pos.mpr (pos_of_mul_pos (add_pos hδ pos) less)

theorem settles_const (A : α) : Settles κ (fun _ _ _ _ => A) A := fun _ hε =>
  ⟨1, zero_lt_one, fun _ _ _ _ _ _ => Within.of_eq rfl (le_of_lt hε)⟩

theorem Settles.add {S T : Nat → α → α → α → α} {A B : α} (hS : Settles κ S A) (hT : Settles κ T B) :
    Settles κ (fun n h L c => S n h L c + T n h L c) (A + B) := by
  intro ε hε
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨δ, hδ, k⟩ := hS η hη; obtain ⟨δ', hδ', k'⟩ := hT η hη
  obtain ⟨d, hd, dδ, dδ'⟩ := exists_below_both hδ hδ'
  refine ⟨d, hd, fun n h L c row hh => ((k n h L c row (lt_trans hh dδ)).add (k' n h L c row (lt_trans hh dδ'))).wider ?_⟩
  rwa [show η + η = 2 * η by constructive_ring]

theorem Settles.scaled {S : Nat → α → α → α → α} {A : α} (hS : Settles κ S A) (m : α) : Settles κ (fun n h L c => m * S n h L c) (m * A) := by
  intro ε hε
  obtain ⟨η, hη, fits⟩ := exists_share hε (add_nonneg (mul_self_nonneg m) (le_of_lt zero_lt_one))
  obtain ⟨δ, hδ, k⟩ := hS η hη
  exact ⟨δ, hδ, fun n h L c row hh => ((k n h L c row hh).scaled m).wider fits⟩

/-- What two kinds of readings settle on multiplies with them. -/
theorem Settles.mul {S T : Nat → α → α → α → α} {A B : α} (hS : Settles κ S A) (hT : Settles κ T B) :
    Settles κ (fun n h L c => S n h L c * T n h L c) (A * B) := by
  intro ε hε
  have o := le_of_lt (zero_lt_one (α := α))
  obtain ⟨η, hη, small, fits⟩ := exists_small_share hε
    (add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg A) o) o) (add_nonneg (mul_self_nonneg B) o))
  obtain ⟨δ, hδ, k⟩ := hS η hη; obtain ⟨δ', hδ', k'⟩ := hT η hη
  obtain ⟨d, hd, dδ, dδ'⟩ := exists_below_both hδ hδ'
  refine ⟨d, hd, fun n h L c row hh => ?_⟩
  have a : Within (S n h L c) A η := k n h L c row (lt_trans hh dδ)
  have b : Within (T n h L c) B η := k' n h L c row (lt_trans hh dδ')
  exact (a.mul b small).wider fits

/-- **What holds on every row holds for what the rows settle on**, as long as there are rows as fine as you like. -/
theorem Settles.le (rows : ∀ δ, 0 < δ → ∃ n h L c, Row κ n h L c ∧ h < δ) {S T : Nat → α → α → α → α} {A B : α} (hS : Settles κ S A)
    (hT : Settles κ T B) (under : ∀ n h L c, Row κ n h L c → S n h L c ≤ T n h L c) : A ≤ B := by
  refine le_of_margins fun ε hε => ?_
  obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt two_pos)
  obtain ⟨δ, hδ, k⟩ := hS η hη; obtain ⟨δ', hδ', k'⟩ := hT η hη
  obtain ⟨d, hd, dδ, dδ'⟩ := exists_below_both hδ hδ'
  obtain ⟨n, h, L, c, row, hh⟩ := rows d hd
  have a := (k n h L c row (lt_trans hh dδ)).gaps.2; have b := (k' n h L c row (lt_trans hh dδ')).gaps.1
  have u := le_iff_sub_nonneg.mp (under n h L c row); have f := le_iff_sub_nonneg.mp fits
  generalize S n h L c = s at *; generalize T n h L c = t at *
  exact le_of_eq_add (c := (s + η - A) + (B + η - t) + (t - s) + (ε - 2 * η)) (by constructive_ring)
    (add_nonneg (add_nonneg (add_nonneg a b) u) f)

/-- A step times a fixed number settles on 0. -/
theorem settles_step {C : α} (C0 : 0 ≤ C) : Settles κ (fun _ h _ _ => C * h) 0 := by
  intro ε hε
  obtain ⟨δ, hδ, fits⟩ := exists_share hε C0
  refine ⟨δ, hδ, fun n h L c row hh => ?_⟩
  have low := mul_nonneg C0 (le_of_lt row.pos)
  show Within (C * h) 0 ε
  constructor
  · exact le_trans (le_of_eq_add (c := C * (δ - h)) (by constructive_ring) (mul_nonneg C0 (le_of_lt (lt_iff_sub_pos.mp hh))))
      (le_trans fits (le_of_eq (by constructive_ring)))
  · exact le_of_eq_add (c := C * h + ε) (by constructive_ring) (add_nonneg low (le_of_lt hε))

/-- **What stays near settles with it**: for every margin η, S′ is within η of S but for a part that settles on 0. Only rows with short steps and
ends past 2 count. -/
theorem Settles.near (hκ : 0 < κ) {S S' : Nat → α → α → α → α} {A : α} (hS : Settles κ S A)
    (close : ∀ η, 0 < η → ∃ E : Nat → α → α → α → α, Settles κ E 0 ∧
      ∀ n h L c, Row κ n h L c → h + h ≤ 1 → 2 ≤ L → Within (S' n h L c) (S n h L c) (η + E n h L c)) : Settles κ S' A := by
  intro ε hε
  have two0 : (0 : α) ≤ 2 := le_of_lt two_pos
  obtain ⟨t, ht, e⟩ : ∃ t : α, 0 < t ∧ 2 * t = 1 := ⟨recip _ two_pos, recip_pos _ two_pos, mul_recip _ two_pos⟩
  obtain ⟨η, hη, fits⟩ := exists_share hε (add_nonneg two0 (le_of_lt zero_lt_one))
  obtain ⟨E, hE, near⟩ := close η hη
  obtain ⟨δ₁, h₁, k₁⟩ := hS η hη; obtain ⟨δ₂, h₂, k₂⟩ := hE η hη
  obtain ⟨δ₃, h₃, k₃⟩ := exists_wide hκ two0
  obtain ⟨d, hd, d1, d2⟩ := exists_below_both h₁ h₂
  obtain ⟨d', hd', d3, dt⟩ := exists_below_both h₃ ht
  obtain ⟨δ, hδ, δd, δd'⟩ := exists_below_both hd hd'
  refine ⟨δ, hδ, fun n h L c row hh => ?_⟩
  have hd := lt_trans hh δd; have hd' := lt_trans hh δd'
  have short : h + h ≤ 1 := by
    have g := le_of_lt (lt_iff_sub_pos.mp (lt_trans hd' dt))
    rw [← e]; exact le_of_eq_add (c := (t - h) + (t - h)) (by constructive_ring) (add_nonneg g g)
  have a := near n h L c row short (k₃ n h L c row (lt_trans hd' d3))
  have b := k₁ n h L c row (lt_trans hd d1)
  have z := le_iff_sub_nonneg.mp (k₂ n h L c row (lt_trans hd d2)).1
  refine (a.trans b).wider (le_trans (le_of_eq_add (c := 0 + η - E n h L c) (by constructive_ring) z) fits)

/-- What is not below 0 and stays below a fixed number of times something that settles on 0 settles on 0. -/
theorem Settles.below (hκ : 0 < κ) {E T : Nat → α → α → α → α} (hE : Settles κ E 0) (m : α)
    (under : ∀ n h L c, Row κ n h L c → h + h ≤ 1 → 2 ≤ L → 0 ≤ T n h L c ∧ T n h L c ≤ m * E n h L c) : Settles κ T 0 := by
  refine (settles_const (0 : α)).near hκ fun η hη => ⟨fun n h L c => m * E n h L c, ?_, fun n h L c row short far => ?_⟩
  · have k := hE.scaled m
    rwa [show m * (0 : α) = 0 by constructive_ring] at k
  · obtain ⟨low, high⟩ := under n h L c row short far
    have g := le_iff_sub_nonneg.mp high
    show Within (T n h L c) 0 (η + m * E n h L c)
    exact ⟨le_of_eq_add (c := m * E n h L c - T n h L c + η) (by constructive_ring) (add_nonneg g (le_of_lt hη)),
      le_of_eq_add (c := T n h L c + (η + (m * E n h L c - T n h L c) + T n h L c)) (by constructive_ring)
        (add_nonneg low (add_nonneg (add_nonneg (le_of_lt hη) g) low))⟩

/-- Areas with one step length for every stretch settle along the rows. -/
theorem settles_boxes (hκ : 0 < κ) {F : α → α} {A : α} (area : WideArea F A) : Settles κ (fun n h L _ => boxes F (-L) h n) A := by
  intro ε hε
  obtain ⟨δ, L₀, hδ, L0, k⟩ := area ε hε
  obtain ⟨δ', hδ', far⟩ := exists_wide hκ L0
  obtain ⟨d, hd, dδ, dδ'⟩ := exists_below_both hδ hδ'
  exact ⟨d, hd, fun n h L c row hh => k n h L (le_of_lt row.pos) (lt_trans hh dδ) (far n h L c row (lt_trans hh dδ')) row.fill⟩

/-! ## The two ends -/

/-- A height that dies away faster than 1/L gives an end that settles on 0, at the end and one step before it. -/
theorem settles_end (hκ : 0 < κ) {F : α → α} (up : ∀ x, 0 ≤ F x) (fade : ∀ ε, 0 < ε → ∃ L₀, 0 ≤ L₀ ∧ ∀ L, L₀ ≤ L → L * F L ≤ ε) :
    Settles κ (fun _ _ L _ => L * F L) 0 ∧ Settles κ (fun _ h L _ => L * F (L - h)) 0 := by
  have two0 : (0 : α) ≤ 2 := le_of_lt two_pos
  have o := le_of_lt (zero_lt_one (α := α))
  constructor
  · intro ε hε
    obtain ⟨L₀, L0, k⟩ := fade ε hε
    obtain ⟨δ, hδ, far⟩ := exists_wide hκ L0
    refine ⟨δ, hδ, fun n h L c row hh => ?_⟩
    have l := far n h L c row hh
    show Within (L * F L) 0 ε
    exact ⟨le_trans (k L l) (le_of_eq (by constructive_ring)),
      le_of_eq_add (c := L * F L + ε) (by constructive_ring) (add_nonneg (mul_nonneg (le_trans L0 l) (up L)) (le_of_lt hε))⟩
  · intro ε hε
    obtain ⟨η, hη, fits⟩ := exists_share hε two0
    obtain ⟨L₀, L0, k⟩ := fade η hη
    obtain ⟨δ', hδ', far⟩ := exists_wide hκ (add_nonneg L0 two0)
    obtain ⟨δ, hδ, dδ, d1⟩ := exists_below_both hδ' (zero_lt_one (α := α))
    refine ⟨δ, hδ, fun n h L c row hh => ?_⟩
    have l := le_iff_sub_nonneg.mp (far n h L c row (lt_trans hh dδ))
    have g := le_of_lt (lt_iff_sub_pos.mp (lt_trans hh d1))
    have back : L₀ ≤ L - h := le_of_eq_add (c := (L - (L₀ + 2)) + (1 - h) + 1) (by constructive_ring) (add_nonneg (add_nonneg l g) o)
    have z := up (L - h)
    have m := k (L - h) back
    have half : 0 ≤ L - h - h := le_of_eq_add (c := (L - (L₀ + 2)) + L₀ + (1 - h) + (1 - h)) (by constructive_ring)
      (add_nonneg (add_nonneg (add_nonneg l L0) g) g)
    have L1 : 0 ≤ L := le_of_eq_add (c := (L - (L₀ + 2)) + L₀ + 2) (by constructive_ring) (add_nonneg (add_nonneg l L0) two0)
    show Within (L * F (L - h)) 0 ε
    constructor
    · refine le_trans ?_ (le_trans fits (le_of_eq (by constructive_ring)))
      exact le_of_eq_add (c := 2 * (η - (L - h) * F (L - h)) + (L - h - h) * F (L - h)) (by constructive_ring)
        (add_nonneg (mul_nonneg two0 (le_iff_sub_nonneg.mp m)) (mul_nonneg half z))
    · exact le_of_eq_add (c := L * F (L - h) + ε) (by constructive_ring) (add_nonneg (mul_nonneg L1 z) (le_of_lt hε))

/-! ## A wave with one bound for all places -/

/-- **A wave that keeps near its slope evenly over the whole line**: one number bounds the miss of every step no longer than 1, and one bounds the
wave and its slope. -/
structure EvenWave {V : Type} (K : InnerProduct α V) (f f' : α → V) : Prop where
  even : ∃ M, 0 ≤ M ∧ ∀ x h, 0 ≤ h → h ≤ 1 → ∃ e : V, f (x + h) = K.add (K.add (f x) (K.smul (Cx.ofScalar h) (f' x))) e ∧
    (K.inner e e).re ≤ M * (h * h * (h * h))
  bounded : ∃ B, ∀ x, (K.inner (f x) (f x)).re ≤ B ∧ (K.inner (f' x) (f' x)).re ≤ B

/-! ## The wave on the row -/

variable {V : Type} {K : InnerProduct α V} {f f' : α → V}

/-- The wave at the row's places: f(−L + k·h) at the k-th. -/
def onRow (f : α → V) (L h : α) (k : Nat) : V := f (stop (-L) h k)

omit [LE α] [LT α] [ConstructiveOrderedField α] in
theorem sumTo_re (g : Nat → Cx α) : ∀ n, (sumTo n g).re = sumTo n fun k => (g k).re
  | 0 => rfl
  | n + 1 => congrArg (· + (g n).re) (sumTo_re g n)

omit [LE α] [ConstructiveOrderedField α] in
/-- The row ends at L. -/
theorem Row.last {n : Nat} {h L c : α} (row : Row κ n h L c) : stop (-L) h n = L := by
  show -L + (n : α) * h = L
  rw [row.fill]; constructive_ring

/-- **A row with its last place counted too**: if the height at the end settles on 0 times the step, the whole row settles on the area. -/
theorem settles_row (hκ : 0 < κ) {F : α → α} {A : α} (up : ∀ x, 0 ≤ F x) (area : WideArea F A)
    (ends : Settles κ (fun _ h L _ => h * F L) 0) : Settles κ (fun n h L _ => h * sumTo (n + 1) fun k => F (stop (-L) h k)) A := by
  refine (settles_boxes hκ area).near hκ fun η hη => ⟨_, ends, fun n h L c row _ _ => ?_⟩
  have z := mul_nonneg (le_of_lt row.pos) (up L)
  show Within (h * (sumTo n (fun k => F (stop (-L) h k)) + F (stop (-L) h n))) (h * sumTo n (fun k => F (stop (-L) h k))) (η + h * F L)
  rw [row.last]
  generalize sumTo n (fun k => F (stop (-L) h k)) = S
  exact ⟨le_of_eq_add (c := η) (by constructive_ring) (le_of_lt hη),
    le_of_eq_add (c := h * F L + (η + h * F L)) (by constructive_ring) (add_nonneg z (add_nonneg (le_of_lt hη) z))⟩

/-- How a smooth wave's two ends settle. -/
theorem ends_settle (hκ : 0 < κ) (wave : SmoothWave K f f') :
    (Settles κ (fun _ _ L _ => L * (K.inner (f L) (f L)).re) 0 ∧ Settles κ (fun _ h L _ => L * (K.inner (f (L - h)) (f (L - h))).re) 0) ∧
      Settles κ (fun _ _ L _ => L * (K.inner (f (-L)) (f (-L))).re) 0 ∧
        Settles κ (fun _ h L _ => L * (K.inner (f (-(L - h))) (f (-(L - h)))).re) 0 :=
  ⟨settles_end hκ (F := fun x => (K.inner (f x) (f x)).re) (fun x => K.inner_nonneg (f x)) fun ε hε => by
      obtain ⟨L₀, L0, k⟩ := wave.fades ε hε; exact ⟨L₀, L0, fun L hL => (k L hL).1⟩,
    settles_end hκ (F := fun x => (K.inner (f (-x)) (f (-x))).re) (fun x => K.inner_nonneg (f (-x))) fun ε hε => by
      obtain ⟨L₀, L0, k⟩ := wave.fades ε hε; exact ⟨L₀, L0, fun L hL => (k L hL).2⟩⟩

/-- **The grid reads the wave's size.** -/
theorem wide_size (hκ : 0 < κ) (wave : SmoothWave K f f') {N : α} (area : WideArea (fun x => (K.inner (f x) (f x)).re) N) :
    Settles κ (fun n h L _ => h * ((onGrid K (n + 1)).inner (onRow f L h) (onRow f L h)).re) N := by
  have k := settles_row hκ (fun x => K.inner_nonneg (f x)) area ((ends_settle hκ wave).1.1.below hκ 1 fun n h L c row short far => by
    have h0 := le_of_lt row.pos
    have z := K.inner_nonneg (f L)
    refine ⟨mul_nonneg h0 z, ?_⟩
    show h * (K.inner (f L) (f L)).re ≤ 1 * (L * (K.inner (f L) (f L)).re)
    exact le_of_eq_add (c := ((L - 2) + (1 - (h + h)) + 1 + h) * (K.inner (f L) (f L)).re) (by constructive_ring)
      (mul_nonneg (add_nonneg (add_nonneg (add_nonneg (le_iff_sub_nonneg.mp far) (le_iff_sub_nonneg.mp short)) (le_of_lt zero_lt_one)) h0) z))
  intro ε hε
  obtain ⟨δ, hδ, near⟩ := k ε hε
  refine ⟨δ, hδ, fun n h L c row hh => ?_⟩
  show Within (h * (sumTo (n + 1) fun k => K.inner (onRow f L h k) (onRow f L h k)).re) N ε
  rw [sumTo_re]; exact near n h L c row hh

/-- **The grid reads the wave's squared spread in place**, about any centre p. -/
theorem wide_place (hκ : 0 < κ) (wave : SmoothWave K f f') (p : α) {U : α}
    (area : WideArea (fun x => (K.inner (offPlace K p f x) (offPlace K p f x)).re) U) :
    Settles κ (fun n h L _ => h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about p (place K (stop (-L) h) (onRow f L h)) (onRow f L h))
      ((onGrid K (n + 1)).about p (place K (stop (-L) h) (onRow f L h)) (onRow f L h))).re) U := by
  have k := settles_row hκ (fun x => K.inner_nonneg (offPlace K p f x)) area
    ((ends_settle hκ wave).1.1.below hκ (2 * κ + 2 * (p * p)) fun n h L c row short far => by
      have h0 := le_of_lt row.pos
      have z := K.inner_nonneg (f L)
      have two0 : (0 : α) ≤ 2 := le_of_lt two_pos
      have room : 0 ≤ L - h := le_of_eq_add (c := (L - 2) + (1 - (h + h)) + 1 + h) (by constructive_ring)
        (add_nonneg (add_nonneg (add_nonneg (le_iff_sub_nonneg.mp far) (le_iff_sub_nonneg.mp short)) (le_of_lt zero_lt_one)) h0)
      refine ⟨mul_nonneg h0 (K.inner_nonneg _), ?_⟩
      show h * (K.inner (offPlace K p f L) (offPlace K p f L)).re ≤ (2 * κ + 2 * (p * p)) * (L * (K.inner (f L) (f L)).re)
      rw [size_offPlace, ← row.wide]
      exact le_of_eq_add (c := (h * ((L + p) * (L + p)) + 2 * (p * p * (L - h))) * (K.inner (f L) (f L)).re) (by constructive_ring)
        (mul_nonneg (add_nonneg (mul_nonneg h0 (mul_self_nonneg _)) (mul_nonneg two0 (mul_nonneg (mul_self_nonneg p) room))) z))
  intro ε hε
  obtain ⟨δ, hδ, near⟩ := k ε hε
  refine ⟨δ, hδ, fun n h L c row hh => ?_⟩
  show Within (h * (sumTo (n + 1) fun k => K.inner (offPlace K p f (stop (-L) h k)) (offPlace K p f (stop (-L) h k))).re) U ε
  rw [sumTo_re]; exact near n h L c row hh

/-! ## Momentum on the row -/

/-- **A small change of a state changes its size little**, weighed by any t with reciprocal s: by at most t of the size and 1 + s of the change's. -/
theorem size_near (y z : V) {t s : α} (t0 : 0 ≤ t) (s0 : 0 ≤ s) (e : t * s = 1) : Within (K.inner y y).re (K.inner z z).re
    (t * (K.inner z z).re + (1 + s) * (K.inner (K.add y (K.smul (-1) z)) (K.add y (K.smul (-1) z))).re) := by
  have split := size_from K y z
  rw [split]
  generalize K.add y (K.smul (-1) z) = v at *
  have v0 := K.inner_nonneg v
  -- both squares t·z + v and t·z − v have a size, and 2⟨z | v⟩ is what sets them apart
  have both : ∀ r : α, r * r = 1 → 0 ≤ t * (K.inner z z).re + s * (K.inner v v).re + 2 * (r * (K.inner z v).re) := fun r hr => by
    have k := K.inner_nonneg (K.add (K.smul (Cx.ofScalar t) z) (K.smul (Cx.ofScalar r) v))
    rw [size_add, size_scaled, size_scaled, K.inner_smul, K.smul_inner, hr] at k
    generalize (K.inner v v).re = b at *; generalize (K.inner z z).re = a at *; generalize K.inner z v = w at *
    have k : 0 ≤ t * t * a + 1 * b + 2 * (r * (t * w.re - -(0 : α) * w.im) - 0 * (t * w.im + -(0 : α) * w.re)) := k
    have k := mul_nonneg s0 k
    have e' : s * (t * t * a + 1 * b + 2 * (r * (t * w.re - -(0 : α) * w.im) - 0 * (t * w.im + -(0 : α) * w.re)))
        = t * s * (t * a) + s * b + t * s * (2 * (r * w.re)) := by constructive_ring
    rw [e', e] at k
    exact le_trans k (le_of_eq (by constructive_ring))
  have a := both (-1) (by constructive_ring); have b := both 1 (by constructive_ring)
  generalize (K.inner v v).re = d at *; generalize (K.inner z z).re = a' at *; generalize (K.inner z v).re = w at *
  exact ⟨le_of_eq_add (by constructive_ring) a,
    le_of_eq_add (c := t * a' + s * d + 2 * (1 * w) + d + d) (by constructive_ring) (add_nonneg (add_nonneg b v0) v0)⟩

/-- What the cut row reads at an end, off q, is at most this. -/
theorem end_small (c q : α) {d g y : V} (same : ∀ u, K.inner u d = K.inner u g) :
    (K.inner (K.about q (K.smul (-(Cx.I * Cx.ofScalar c)) d) y) (K.about q (K.smul (-(Cx.I * Cx.ofScalar c)) d) y)).re
      ≤ 2 * (c * c * (K.inner g g).re) + 2 * (q * q * (K.inner y y).re) := by
  have k := size_add_le K (K.smul (-(Cx.I * Cx.ofScalar c)) d) (K.smul (-(Cx.ofScalar q)) y)
  rw [size_smul K (-(Cx.I * Cx.ofScalar c)), size_smul K (-(Cx.ofScalar q)), Cx.normSq_neg, Cx.normSq_neg, Cx.normSq_mul, Cx.normSq_I,
    Cx.normSq_ofScalar, Cx.normSq_ofScalar, size_of_overlaps K same] at k
  exact le_trans k (le_of_eq (by constructive_ring))

/-- At a place with a neighbour on each side, the row reads as `gridMomentum` does. -/
theorem inside (L h c : α) {m k : Nat} (hk : k < m) :
    momentum K (m + 1) c (onRow f L h) (k + 1) = gridMomentum K c h f (stop (-L) h (k + 1)) := by
  have next : up K (m + 1) (onRow f L h) (k + 1) = onRow f L h (k + 1 + 1) := if_pos (Nat.succ_lt_succ hk)
  have on : up K (m + 1) (onRow f L h) (k + 1) = f (stop (-L) h (k + 1) + h) := next.trans (congrArg f (stop_succ (-L) h (k + 1)))
  have back : onRow f L h k = f (stop (-L) h (k + 1) - h) := congrArg f (by rw [stop_succ]; constructive_ring)
  show K.smul (-(Cx.I * Cx.ofScalar c)) (K.add (up K (m + 1) (onRow f L h) (k + 1)) (K.smul (-1) (onRow f L h k))) = _
  rw [on, back]; rfl

/-- **The grid reads the wave's squared spread in momentum**, about any centre q, with nothing read past the two ends. In plain words: put the wave on a
row that gets wider as it gets finer, read momentum from neighbours, square, and add up; what comes out closes in on the wave's own. -/
theorem wide_momentum (hκ : 0 < κ) (wave : SmoothWave K f f') (whole : EvenWave K f f') (q : α) {W : α}
    (area : WideArea (fun x => (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re) W) :
    Settles κ (fun n h L c => h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about q (momentum K n c (onRow f L h)) (onRow f L h))
      ((onGrid K (n + 1)).about q (momentum K n c (onRow f L h)) (onRow f L h))).re) W := by
  have o := le_of_lt (zero_lt_one (α := α))
  have two0 : (0 : α) ≤ 2 := le_of_lt two_pos
  have κ0 := le_of_lt hκ
  have qq := mul_self_nonneg q
  obtain ⟨M, M0, even⟩ := whole.even; obtain ⟨B, bounded⟩ := whole.bounded
  have B0 : 0 ≤ B := le_trans (K.inner_nonneg _) (bounded 0).1
  obtain ⟨C, eC⟩ : ∃ C, C = 2 * (4 * M) + 2 * (2 * (q * q * B) + 2 * (q * q * M)) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [eC]; exact miss_nonneg M0 B0 q
  obtain ⟨Z, eZ⟩ : ∃ Z, Z = 2 * B + 2 * (q * q * B) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [eZ]; exact add_nonneg (mul_nonneg two0 B0) (mul_nonneg two0 (mul_nonneg qq B0))
  obtain ⟨S, eS⟩ : ∃ S : α → α, S = fun x => (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re := ⟨_, rfl⟩
  have S0 : ∀ x, 0 ≤ S x := fun x => by rw [eS]; exact K.inner_nonneg _
  have Sz : ∀ x, S x ≤ Z := fun x => by rw [eS, eZ]; exact size_offMomentum_le q x (bounded x).1 (bounded x).2
  rw [← eS] at area
  obtain ⟨r, hr, er⟩ : ∃ r, 0 < r ∧ κ * r = 1 := ⟨recip _ hκ, recip_pos _ hκ, mul_recip _ hκ⟩
  refine (settles_boxes hκ area).near hκ fun η hη => ?_
  -- t weighs the miss inside against the spread itself
  obtain ⟨t, ht, small⟩ := exists_share hη (add_nonneg (mul_self_nonneg W) o)
  obtain ⟨s, hs, ts⟩ : ∃ s, 0 < s ∧ t * s = 1 := ⟨recip _ ht, recip_pos _ ht, mul_recip _ ht⟩
  have s1 : 0 ≤ 1 + s := add_nonneg o (le_of_lt hs)
  have R0 : 0 ≤ 2 * (κ * ((1 + s) * C)) + 4 * (q * q * B) + Z := add_nonneg (add_nonneg (mul_nonneg two0 (mul_nonneg κ0 (mul_nonneg s1 C0)))
    (mul_nonneg (le_of_lt four_pos) (mul_nonneg qq B0))) Z0
  have left := ((ends_settle hκ wave).2.2).scaled r; have right := ((ends_settle hκ wave).1.2).scaled r
  have E := ((((settles_boxes hκ area).add (settles_const (-W))).scaled t).add (left.add right)).add (settles_step R0)
  rw [show t * (W + -W) + (r * 0 + r * 0) + 0 = 0 by constructive_ring] at E
  refine ⟨_, E, fun n h L c row short far => ?_⟩
  have h0 := le_of_lt row.pos
  have h1 : h ≤ 1 := le_trans (le_of_eq_add rfl h0) short
  have L1 := le_iff_sub_nonneg.mp far
  -- a row this wide has at least one step
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | zero =>
      have fill := row.fill
      rw [Semiring.natCast_zero] at fill
      have wide : 0 < L - -L := lt_of_lt_of_le four_pos (le_of_eq_add (c := (L - 2) + (L - 2)) (by constructive_ring) (add_nonneg L1 L1))
      rw [← fill, show (0 : α) * h = 0 by constructive_ring] at wide
      exact absurd wide (ConstructiveOrderedField.lt_irrefl _)
    | succ m => exact ⟨m, rfl⟩
  have count : (m : α) * h + h = L - -L := by
    have fill := row.fill
    rw [Semiring.natCast_succ] at fill
    rw [← fill]; constructive_ring
  have before : stop (-L) h m = L - h := by
    have l := row.last
    rw [stop_succ] at l
    calc stop (-L) h m = stop (-L) h m + h - h := by constructive_ring
      _ = L - h := by rw [l]
  have first : stop (-L) h 1 = -(L - h) := by rw [show 1 = 0 + 1 from rfl, stop_succ, stop_zero]; constructive_ring
  obtain ⟨G, eG⟩ : ∃ G : Nat → α, G = fun k => (K.inner (K.about q (momentum K (m + 1) c (onRow f L h) k) (onRow f L h k))
    (K.about q (momentum K (m + 1) c (onRow f L h) k) (onRow f L h k))).re := ⟨_, rfl⟩
  have G0 : ∀ k, 0 ≤ G k := fun k => by rw [eG]; exact K.inner_nonneg _
  -- inside, each place reads what the wave has one step back
  have mid : ∀ k, k < m → Within (G (k + 1)) (S (stop (-L) h k)) (t * S (stop (-L) h k) + (1 + s) * C * (h * h)) := fun k hk => by
    obtain ⟨x, ex⟩ : ∃ x, x = stop (-L) h (k + 1) := ⟨_, rfl⟩
    have back : stop (-L) h k = x - h := by rw [ex, stop_succ]; constructive_ring
    have one := even (x - h) h h0 h1
    have twice := even (x - h) (2 * h) (mul_nonneg two0 h0) (le_trans (le_of_eq (by constructive_ring)) short)
    rw [show x - h + h = x by constructive_ring] at one
    rw [show x - h + 2 * h = x + h by constructive_ring] at twice
    have miss := near_slope_at M0 q h0 h1 row.half one twice (bounded (x - h)).2
    have near := size_near (K := K) (K.about q (gridMomentum K c h f x) (f x)) (offMomentum K q f f' (x - h)) (le_of_lt ht) (le_of_lt hs) ts
    rw [eG, eS, back]
    show Within (K.inner (K.about q (momentum K (m + 1) c (onRow f L h) (k + 1)) (f (stop (-L) h (k + 1))))
        (K.about q (momentum K (m + 1) c (onRow f L h) (k + 1)) (f (stop (-L) h (k + 1))))).re
      (K.inner (offMomentum K q f f' (x - h)) (offMomentum K q f f' (x - h))).re
      (t * (K.inner (offMomentum K q f f' (x - h)) (offMomentum K q f f' (x - h))).re + (1 + s) * C * (h * h))
    rw [inside L h c hk, ← ex]
    rw [← eC] at miss
    have g := mul_nonneg s1 (le_iff_sub_nonneg.mp miss)
    exact near.wider (le_of_eq_add (by constructive_ring) g)
  have middle := within_sum m mid
  have margins : sumTo m (fun k => t * S (stop (-L) h k) + (1 + s) * C * (h * h))
      = t * sumTo m (fun k => S (stop (-L) h k)) + (m : α) * ((1 + s) * C * (h * h)) := by
    rw [sumTo_add m (fun k => t * S (stop (-L) h k)) (fun _ => (1 + s) * C * (h * h)), sumTo_scale m t (fun k => S (stop (-L) h k)), sumTo_same]
  rw [margins] at middle
  -- the two ends see the wave cut off
  have low : G 0 ≤ 2 * (c * c * (K.inner (f (-(L - h))) (f (-(L - h)))).re) + 2 * (q * q * B) := by
    have k := end_small (K := K) c q (d := K.add (up K (m + 1) (onRow f L h) 0) (K.smul (-1) (dn K (onRow f L h) 0))) (g := onRow f L h 1) (y := onRow f L h 0) fun u => by
      show K.inner u (K.add (up K (m + 1) (onRow f L h) 0) (K.smul (-1) (K.smul 0 (onRow f L h 0)))) = _
      rw [show up K (m + 1) (onRow f L h) 0 = onRow f L h 1 from if_pos (Nat.succ_pos m), K.inner_add, K.inner_smul, K.inner_smul]
      constructive_ring
    rw [eG]
    refine le_trans k ?_
    rw [show onRow f L h 1 = f (-(L - h)) from congrArg f first]
    exact le_of_eq_add (c := 2 * (q * q * (B - (K.inner (onRow f L h 0) (onRow f L h 0)).re))) (by constructive_ring)
      (mul_nonneg two0 (mul_nonneg qq (le_iff_sub_nonneg.mp (bounded (stop (-L) h 0)).1)))
  have high : G (m + 1) ≤ 2 * (c * c * (K.inner (f (L - h)) (f (L - h))).re) + 2 * (q * q * B) := by
    have k := end_small (K := K) c q (d := K.add (up K (m + 1) (onRow f L h) (m + 1)) (K.smul (-1) (dn K (onRow f L h) (m + 1)))) (g := K.smul (-1) (onRow f L h m))
      (y := onRow f L h (m + 1)) fun u => by
        show K.inner u (K.add (up K (m + 1) (onRow f L h) (m + 1)) (K.smul (-1) (onRow f L h m))) = _
        rw [show up K (m + 1) (onRow f L h) (m + 1) = K.smul 0 (onRow f L h (m + 1)) from if_neg (Nat.lt_irrefl _), K.inner_add, inner_nothing]
        constructive_ring
    rw [eG]
    refine le_trans k ?_
    rw [size_smul, Cx.normSq_neg, Cx.normSq_one, show onRow f L h m = f (L - h) from congrArg f before]
    exact le_of_eq_add (c := 2 * (q * q * (B - (K.inner (onRow f L h (m + 1)) (onRow f L h (m + 1))).re))) (by constructive_ring)
      (mul_nonneg two0 (mul_nonneg qq (le_iff_sub_nonneg.mp (bounded (stop (-L) h (m + 1))).1)))
  -- h·c² is L/(4κ)
  have weigh : ∀ F : α, r * (L * F) = 4 * (h * (c * c)) * F := fun F => by
    calc r * (L * F) = 2 * (h * c) * (2 * (h * c)) * (r * (L * F)) := by rw [row.half]; constructive_ring
      _ = 4 * (h * (c * c)) * (L * h * r) * F := by constructive_ring
      _ = 4 * (h * (c * c)) * F := by rw [row.wide, er]; constructive_ring
  have Fl := K.inner_nonneg (f (-(L - h))); have Fr := K.inner_nonneg (f (L - h))
  have cc := mul_nonneg h0 (mul_self_nonneg c)
  have tail := S0 (stop (-L) h m); have top := Sz (stop (-L) h m)
  have g0 := G0 0; have g1 := G0 (m + 1)
  -- the whole row
  have parts : ((onGrid K (m + 1 + 1)).inner ((onGrid K (m + 1 + 1)).about q (momentum K (m + 1) c (onRow f L h)) (onRow f L h))
      ((onGrid K (m + 1 + 1)).about q (momentum K (m + 1) c (onRow f L h)) (onRow f L h))).re
      = sumTo m (fun k => G (k + 1)) + G 0 + G (m + 1) := by
    rw [sumTo_back G m]
    show (sumTo (m + 1 + 1) fun k => K.inner (K.about q (momentum K (m + 1) c (onRow f L h) k) (onRow f L h k))
      (K.about q (momentum K (m + 1) c (onRow f L h) k) (onRow f L h k))).re = sumTo (m + 1 + 1) G
    rw [sumTo_re, eG]
  have near : t * W ≤ η := by
    have w := le_iff_sub_nonneg.mp (size_below W).1
    exact le_trans (le_of_eq_add (c := t * (W * W + 1 - W)) (by constructive_ring) (mul_nonneg (le_of_lt ht) w)) small
  show Within (h * _) (h * (sumTo m (fun k => S (stop (-L) h k)) + S (stop (-L) h m)))
    (η + (t * (h * (sumTo m (fun k => S (stop (-L) h k)) + S (stop (-L) h m)) + -W)
      + (r * (L * (K.inner (f (-(L - h))) (f (-(L - h)))).re) + r * (L * (K.inner (f (L - h)) (f (L - h))).re))
      + (2 * (κ * ((1 + s) * C)) + 4 * (q * q * B) + Z) * h))
  rw [parts, weigh, weigh]
  generalize (K.inner (f (-(L - h))) (f (-(L - h)))).re = a at *; generalize (K.inner (f (L - h)) (f (L - h))).re = b at *
  generalize S (stop (-L) h m) = e at *; generalize G 0 = p at *; generalize G (m + 1) = p' at *
  generalize sumTo m (fun k => S (stop (-L) h k)) = T₁ at *; generalize sumTo m (fun k => G (k + 1)) = T₂ at *
  have D0 : 0 ≤ (1 + s) * C := mul_nonneg s1 C0
  generalize (1 + s) * C = D at *
  have inner : h * ((m : α) * (D * (h * h))) ≤ 2 * (κ * D) * h := by
    rw [← row.wide]
    refine le_of_eq_add (c := h * h * (D * h)) ?_ (mul_nonneg (mul_nonneg h0 h0) (mul_nonneg D0 h0))
    calc 2 * (L * h * D) * h = (L - -L) * (D * (h * h)) := by constructive_ring
      _ = ((m : α) * h + h) * (D * (h * h)) := by rw [count]
      _ = h * ((m : α) * (D * (h * h))) + h * h * (D * h) := by constructive_ring
  obtain ⟨u, v⟩ := middle.gaps
  have u := mul_nonneg h0 u; have v := mul_nonneg h0 v
  have low := mul_nonneg h0 (le_iff_sub_nonneg.mp low); have high := mul_nonneg h0 (le_iff_sub_nonneg.mp high)
  have inner := le_iff_sub_nonneg.mp inner; have near := le_iff_sub_nonneg.mp near
  have te := mul_nonneg (le_of_lt ht) (mul_nonneg h0 tail)
  have top := mul_nonneg h0 (le_iff_sub_nonneg.mp top)
  have pp := mul_nonneg h0 g0; have pp' := mul_nonneg h0 g1; have he := mul_nonneg h0 tail; have hZ := mul_nonneg Z0 h0
  have ca := mul_nonneg two0 (mul_nonneg cc Fl); have cb := mul_nonneg two0 (mul_nonneg cc Fr)
  have four : 0 ≤ 4 * (q * q * B) * h := mul_nonneg (mul_nonneg (le_of_lt four_pos) (mul_nonneg qq B0)) h0
  constructor
  · refine le_of_eq_add (c := h * (T₁ + (t * T₁ + (m : α) * (D * (h * h))) - T₂)
      + h * (2 * (c * c * a) + 2 * (q * q * B) - p) + h * (2 * (c * c * b) + 2 * (q * q * B) - p')
      + (2 * (κ * D) * h - h * ((m : α) * (D * (h * h)))) + (η - t * W) + t * (h * e) + h * e + Z * h
      + 2 * (h * (c * c) * a) + 2 * (h * (c * c) * b)) (by constructive_ring) ?_
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg u low) high) inner) near) te)
      he) hZ) ca) cb
  · refine le_of_eq_add (c := h * (T₂ + (t * T₁ + (m : α) * (D * (h * h))) - T₁) + (2 * (κ * D) * h - h * ((m : α) * (D * (h * h))))
      + (η - t * W) + t * (h * e) + h * (Z - e) + h * p + h * p' + 4 * (q * q * B) * h
      + (2 * (h * (c * c) * a) + 2 * (h * (c * c) * a)) + (2 * (h * (c * c) * b) + 2 * (h * (c * c) * b))) (by constructive_ring) ?_
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg v inner) near) te) top)
      pp) pp') four) (add_nonneg ca ca)) (add_nonneg cb cb)

/-! ## How much the wave looks like itself moved by one step -/

/-- What sets two states apart, squared: their sizes less twice their overlap. -/
theorem size_change (a b : V) : (K.inner (K.add b (K.smul (-1) a)) (K.add b (K.smul (-1) a))).re
    = (K.inner a a).re + (K.inner b b).re - 2 * (K.inner a b).re := by
  rw [K.inner_add, K.inner_smul, K.add_inner, K.add_inner, K.smul_inner, K.smul_inner, K.inner_conj a b]
  generalize K.inner a a = x; generalize K.inner b b = y; generalize K.inner a b = w
  show y.re + (-1 * w.re - - -(0 : α) * w.im)
      + (-1 * (w.re + (-1 * x.re - - -(0 : α) * x.im)) - -(0 : α) * (-w.im + (-1 * x.im + - -(0 : α) * x.re))) = x.re + y.re - 2 * w.re
  constructive_ring

/-- **The left side of the grid's bound settles on the wave's size**: moved by one step, the wave looks more and more like itself. -/
theorem wide_up (hκ : 0 < κ) (wave : SmoothWave K f f') (whole : EvenWave K f f') {N : α}
    (area : WideArea (fun x => (K.inner (f x) (f x)).re) N) :
    Settles κ (fun n h L _ => h * ((onGrid K (n + 1)).inner (onRow f L h) (up K n (onRow f L h))).re) N := by
  have two0 : (0 : α) ≤ 2 := le_of_lt two_pos
  obtain ⟨M, M0, even⟩ := whole.even; obtain ⟨B, bounded⟩ := whole.bounded
  have B0 : 0 ≤ B := le_trans (K.inner_nonneg _) (bounded 0).1
  have R0 : 0 ≤ 2 * B + 2 * M := add_nonneg (mul_nonneg two0 B0) (mul_nonneg two0 M0)
  refine (settles_boxes hκ area).near hκ fun η hη => ?_
  have E := ((ends_settle hκ wave).1.1.add (ends_settle hκ wave).2.1).add
    (settles_step (κ := κ) (mul_nonneg two0 (mul_nonneg (le_of_lt hκ) R0)))
  rw [show (0 : α) + 0 + 0 = 0 by constructive_ring] at E
  refine ⟨_, E, fun n h L c row short far => ?_⟩
  have h0 := le_of_lt row.pos
  have h1 : h ≤ 1 := le_trans (le_of_eq_add rfl h0) short
  obtain ⟨F, eF⟩ : ∃ F : Nat → α, F = fun k => (K.inner (f (stop (-L) h k)) (f (stop (-L) h k))).re := ⟨_, rfl⟩
  have each : ∀ k, k < n → Within (2 * (K.inner (onRow f L h k) (onRow f L h (k + 1))).re) (F k + F (k + 1)) ((2 * B + 2 * M) * (h * h)) := fun k _ => by
    rw [eF]
    show Within (2 * (K.inner (f (stop (-L) h k)) (f (stop (-L) h (k + 1)))).re)
      ((K.inner (f (stop (-L) h k)) (f (stop (-L) h k))).re + (K.inner (f (stop (-L) h (k + 1))) (f (stop (-L) h (k + 1)))).re) _
    rw [stop_succ]
    generalize stop (-L) h k = x
    have apart := size_change (K := K) (f x) (f (x + h))
    have d0 := K.inner_nonneg (K.add (f (x + h)) (K.smul (-1) (f x)))
    obtain ⟨e, step, small⟩ := even x h h0 h1
    have slope := le_iff_sub_nonneg.mp (bounded x).2
    have same : ∀ u, K.inner u (K.add (f (x + h)) (K.smul (-1) (f x))) = K.inner u (K.add (K.smul (Cx.ofScalar h) (f' x)) e) := fun u => by
      rw [step]; simp only [K.inner_add, K.inner_smul]; constructive_ring
    have size := size_add_le K (K.smul (Cx.ofScalar h) (f' x)) e
    rw [← size_of_overlaps K same, size_scaled] at size
    rw [apart] at size d0
    have small := le_iff_sub_nonneg.mp small; have size := le_iff_sub_nonneg.mp size
    have hh := mul_self_nonneg h
    have flat := le_iff_sub_nonneg.mp (mul_self_le_of_within h1 (le_trans (le_of_eq_add (c := 1) (by constructive_ring) (le_of_lt zero_lt_one)) h0))
    have g := mul_nonneg (mul_nonneg two0 hh) slope
    have g' := mul_nonneg (mul_nonneg two0 M0) (mul_nonneg hh flat)
    have top := mul_nonneg R0 hh
    generalize (K.inner (f x) (f (x + h))).re = w at *; generalize (K.inner (f x) (f x)).re = a at *
    generalize (K.inner (f (x + h)) (f (x + h))).re = b at *; generalize (K.inner (f' x) (f' x)).re = r at *
    generalize (K.inner e e).re = z at *
    constructor
    · exact le_of_eq_add (c := a + b - 2 * w + (2 * B + 2 * M) * (h * h)) (by constructive_ring) (add_nonneg d0 top)
    · exact le_of_eq_add (c := (2 * (h * h * r) + 2 * z - (a + b - 2 * w)) + 2 * (M * (h * h * (h * h)) - z) + 2 * (h * h) * (B - r)
        + 2 * M * (h * h * (1 * 1 - h * h))) (by constructive_ring)
        (add_nonneg (add_nonneg (add_nonneg size (mul_nonneg two0 small)) g) g')
  have row2 := within_sum n each
  rw [sumTo_same, sumTo_add n F (fun k => F (k + 1)),
    sumTo_scale n 2 (fun k => (K.inner (onRow f L h k) (onRow f L h (k + 1))).re)] at row2
  have shift := sumTo_back F n
  have first : F 0 = (K.inner (f (-L)) (f (-L))).re := by rw [eF]; show (K.inner (f (stop (-L) h 0)) (f (stop (-L) h 0))).re = _; rw [stop_zero]
  have final : F n = (K.inner (f L) (f L)).re := by rw [eF]; show (K.inner (f (stop (-L) h n)) (f (stop (-L) h n))).re = _; rw [row.last]
  show Within (h * ((onGrid K (n + 1)).inner (onRow f L h) (up K n (onRow f L h))).re) (h * sumTo n fun k => (K.inner (f (stop (-L) h k)) (f (stop (-L) h k))).re)
    (η + (L * (K.inner (f L) (f L)).re + L * (K.inner (f (-L)) (f (-L))).re + 2 * (κ * (2 * B + 2 * M)) * h))
  rw [inner_up, sumTo_re, ← first, ← final, show (fun k => (K.inner (f (stop (-L) h k)) (f (stop (-L) h k))).re) = F from eF.symm]
  have f0 : 0 ≤ F 0 := by rw [first]; exact K.inner_nonneg _
  have fn : 0 ≤ F n := by rw [final]; exact K.inner_nonneg _
  have all : h * ((n : α) * ((2 * B + 2 * M) * (h * h))) = 2 * (κ * (2 * B + 2 * M)) * h := by
    rw [← row.wide]
    calc h * ((n : α) * ((2 * B + 2 * M) * (h * h))) = (n : α) * h * ((2 * B + 2 * M) * (h * h)) := by constructive_ring
      _ = 2 * (L * h * (2 * B + 2 * M)) * h := by rw [row.fill]; constructive_ring
  have room : 0 ≤ L - h := le_of_eq_add (c := (L - 2) + (1 - (h + h)) + 1 + h) (by constructive_ring)
    (add_nonneg (add_nonneg (add_nonneg (le_iff_sub_nonneg.mp far) (le_iff_sub_nonneg.mp short)) (le_of_lt zero_lt_one)) h0)
  have L0 : 0 ≤ L := le_trans two0 far
  have e : sumTo n (fun k => F (k + 1)) = sumTo n F + F n - F 0 := by rw [← shift]; constructive_ring
  rw [e] at row2
  obtain ⟨u, v⟩ := row2.gaps
  have u := mul_nonneg h0 u; have v := mul_nonneg h0 v
  have top : 0 ≤ h * ((n : α) * ((2 * B + 2 * M) * (h * h))) :=
    mul_nonneg h0 (mul_nonneg (ExponentialDecay.whole_nonneg n) (mul_nonneg R0 (mul_self_nonneg h)))
  rw [← all]
  have p := mul_nonneg room fn; have p' := mul_nonneg room f0; have q := mul_nonneg L0 fn; have q' := mul_nonneg L0 f0
  have r := mul_nonneg h0 fn; have r' := mul_nonneg h0 f0
  have hη := le_of_lt hη
  have nn := add_nonneg hη hη
  generalize sumTo n (fun k => (K.inner (onRow f L h k) (onRow f L h (k + 1))).re) = T at *
  generalize sumTo n F = S at *; generalize F 0 = a at *; generalize F n = b at *
  generalize (n : α) * ((2 * B + 2 * M) * (h * h)) = X at *
  constructor
  · refine le_iff_sub_nonneg.mpr (of_twice (le_trans (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg u top) nn) (add_nonneg p q)) (add_nonneg q' q')) r')
      (le_of_eq ?_)))
    constructive_ring
  · refine le_iff_sub_nonneg.mpr (of_twice (le_trans (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg v top) nn) (add_nonneg p' q')) (add_nonneg q q)) r)
      (le_of_eq ?_)))
    constructive_ring

/-! ## The line's bound, reached by the grids' -/

/-- **The grids' exact bound reaches the line's**: on every row N² ≤ 4·U·W holds with the row's own readings (`GridWaves.grid_uncertainty`), all three
settle on the line's, and so the line's bound is their limit. `WaveUncertainty.wave_uncertainty` gives the same bound straight from the slopes and
asks less of the wave; this is the road from finitely many places. -/
theorem bound_from_grids (hκ : 0 < κ) (rows : ∀ δ, 0 < δ → ∃ n h L c, Row κ n h L c ∧ h < δ) (wave : SmoothWave K f f')
    (whole : EvenWave K f f') (p q : α) {N U W : α} (size : WideArea (fun x => (K.inner (f x) (f x)).re) N)
    (inPlace : WideArea (fun x => (K.inner (offPlace K p f x) (offPlace K p f x)).re) U)
    (inMomentum : WideArea (fun x => (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re) W) : N * N ≤ 4 * (U * W) := by
  have left := wide_up hκ wave whole size
  have right := ((wide_place hκ wave p inPlace).mul (wide_momentum hκ wave whole q inMomentum)).scaled 4
  refine (left.mul left).le rows right fun n h L c row => ?_
  have g := grid_uncertainty (K := K) n (x := stop (-L) h) (stop_succ (-L) h) row.half (onRow f L h) p q
  have hh := mul_nonneg (le_of_lt row.pos) (le_of_lt row.pos)
  show h * ((onGrid K (n + 1)).inner (onRow f L h) (up K n (onRow f L h))).re * (h * ((onGrid K (n + 1)).inner (onRow f L h) (up K n (onRow f L h))).re)
    ≤ 4 * (h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about p (place K (stop (-L) h) (onRow f L h)) (onRow f L h))
        ((onGrid K (n + 1)).about p (place K (stop (-L) h) (onRow f L h)) (onRow f L h))).re
      * (h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about q (momentum K n c (onRow f L h)) (onRow f L h))
        ((onGrid K (n + 1)).about q (momentum K n c (onRow f L h)) (onRow f L h))).re))
  generalize ((onGrid K (n + 1)).inner (onRow f L h) (up K n (onRow f L h))).re = a at *
  generalize ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about p (place K (stop (-L) h) (onRow f L h)) (onRow f L h))
    ((onGrid K (n + 1)).about p (place K (stop (-L) h) (onRow f L h)) (onRow f L h))).re = b at *
  generalize ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about q (momentum K n c (onRow f L h)) (onRow f L h))
    ((onGrid K (n + 1)).about q (momentum K n c (onRow f L h)) (onRow f L h))).re = d at *
  exact le_of_eq_add (c := h * h * (4 * (b * d) - a * a)) (by constructive_ring) (mul_nonneg hh (le_iff_sub_nonneg.mp g))

/-! ## Averages, and the grid's own centres -/

/-- **The averages settle with the spreads**, for place, for momentum, or for any reading y: when the squared spread about 0 and about 1 settle on
W and on W + N − 2M, N the size, the average settles on M. -/
theorem average_settles {y : Nat → α → α → α → Nat → V} {N W M : α}
    (size : Settles κ (fun n h L _ => h * ((onGrid K (n + 1)).inner (onRow f L h) (onRow f L h)).re) N)
    (spread : ∀ q, Settles κ (fun n h L c => h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about q (y n h L c) (onRow f L h))
      ((onGrid K (n + 1)).about q (y n h L c) (onRow f L h))).re) (W + q * q * N + 2 * (-q * M))) :
    Settles κ (fun n h L c => h * ((onGrid K (n + 1)).inner (y n h L c) (onRow f L h)).re) M := by
  obtain ⟨t, _, e⟩ : ∃ t : α, 0 < t ∧ 2 * t = 1 := ⟨recip _ two_pos, recip_pos _ two_pos, mul_recip _ two_pos⟩
  have k := (((spread 0).add size).add ((spread 1).scaled (-1))).scaled t
  have value : t * (W + 0 * 0 * N + 2 * (-0 * M) + N + -1 * (W + 1 * 1 * N + 2 * (-1 * M))) = M := by
    calc t * (W + 0 * 0 * N + 2 * (-0 * M) + N + -1 * (W + 1 * 1 * N + 2 * (-1 * M))) = 2 * t * M := by constructive_ring
      _ = M := by rw [e]; constructive_ring
  rw [value] at k
  intro ε hε
  obtain ⟨δ, hδ, near⟩ := k ε hε
  refine ⟨δ, hδ, fun n h L c row hh => ?_⟩
  have near := near n h L c row hh
  have s0 := size_about (onGrid K (n + 1)) 0 (y n h L c) (onRow f L h)
  have s1 := size_about (onGrid K (n + 1)) 1 (y n h L c) (onRow f L h)
  show Within (h * ((onGrid K (n + 1)).inner (y n h L c) (onRow f L h)).re) M ε
  have near : Within (t * (h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about 0 (y n h L c) (onRow f L h))
      ((onGrid K (n + 1)).about 0 (y n h L c) (onRow f L h))).re + h * ((onGrid K (n + 1)).inner (onRow f L h) (onRow f L h)).re
      + -1 * (h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about 1 (y n h L c) (onRow f L h))
        ((onGrid K (n + 1)).about 1 (y n h L c) (onRow f L h))).re))) M ε := near
  rw [s0, s1] at near
  generalize ((onGrid K (n + 1)).inner (y n h L c) (onRow f L h)).re = m at *
  generalize ((onGrid K (n + 1)).inner (onRow f L h) (onRow f L h)).re = r at *
  generalize ((onGrid K (n + 1)).inner (y n h L c) (y n h L c)).re = z at *
  have same : t * (h * (z + 0 * 0 * r + 2 * (-0 * m)) + h * r + -1 * (h * (z + 1 * 1 * r + 2 * (-1 * m)))) = h * m := by
    calc t * (h * (z + 0 * 0 * r + 2 * (-0 * m)) + h * r + -1 * (h * (z + 1 * 1 * r + 2 * (-1 * m)))) = 2 * t * (h * m) := by constructive_ring
      _ = h * m := by rw [e]; constructive_ring
  rwa [same] at near

/-- **A spread about the average read on the row itself**, said for any readings: when a row's size S settles on 1, its square Q on W and its average A
on M, then for k the average over the size, Q − k·A settles on W − M². -/
theorem own_settles {S Q A : Nat → α → α → α → α} {W M : α} (size : Settles κ S 1) (square : Settles κ Q W) (average : Settles κ A M) {ε : α}
    (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ n h L c, Row κ n h L c → h < δ → ∀ k, k * S n h L c = A n h L c →
      Within (Q n h L c - k * A n h L c) (W - M * M) ε := by
  have o := le_of_lt (zero_lt_one (α := α))
  have two0 : (0 : α) ≤ 2 := le_of_lt two_pos
  have MM := mul_self_nonneg M
  obtain ⟨t, ht, e⟩ : ∃ t : α, 0 < t ∧ 2 * t = 1 := ⟨recip _ two_pos, recip_pos _ two_pos, mul_recip _ two_pos⟩
  obtain ⟨C, eC⟩ : ∃ C, C = M * M + 1 + 1 + (M * M + 1) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [eC]; exact add_nonneg (add_nonneg (add_nonneg MM o) o) (add_nonneg MM o)
  obtain ⟨κ', hκ', fits⟩ := exists_share hε (add_nonneg (add_nonneg (mul_nonneg two0 (add_nonneg MM C0)) C0) o)
  obtain ⟨η₀, h₀, ηκ, ηt⟩ := exists_below_both hκ' ht
  obtain ⟨η, hη, η0, η1⟩ := exists_below_both h₀ (zero_lt_one (α := α))
  obtain ⟨δ₁, d₁, k₁⟩ := size η hη; obtain ⟨δ₂, d₂, k₂⟩ := square η hη; obtain ⟨δ₃, d₃, k₃⟩ := average η hη
  obtain ⟨d, hd, a1, a2⟩ := exists_below_both d₁ d₂
  obtain ⟨δ, hδ, b1, b2⟩ := exists_below_both hd d₃
  refine ⟨δ, hδ, fun n h L c row hh k own => ?_⟩
  have r := k₁ n h L c row (lt_trans hh (lt_trans b1 a1)); have z := k₂ n h L c row (lt_trans hh (lt_trans b1 a2))
  have m := k₃ n h L c row (lt_trans hh b2)
  have r : Within (S n h L c) 1 η := r
  have z : Within (Q n h L c) W η := z
  have m : Within (A n h L c) M η := m
  generalize A n h L c = b at *; generalize S n h L c = a at *; generalize Q n h L c = s at *
  -- what is taken off, k·b, is b² over the size a, and a is near 1
  have bb := m.mul m (le_of_lt η1)
  rw [← eC] at bb
  have sq := mul_self_nonneg b
  have whole : k * b * a = b * b := by
    calc k * b * a = k * a * b := by constructive_ring
      _ = b * b := by rw [own]
  obtain ⟨r1, r2⟩ := r.gaps
  have half : 1 ≤ 2 * a := by
    have g := le_of_lt (lt_iff_sub_pos.mp (lt_trans η0 ηt))
    refine le_of_eq_add (c := 2 * (a + η - 1) + 2 * (t - η)) ?_ (add_nonneg (mul_nonneg two0 r2) (mul_nonneg two0 g))
    calc 2 * a = 1 + (2 * (a + η - 1) + 2 * (t - η)) + (1 - 2 * t) := by constructive_ring
      _ = _ := by rw [e]; constructive_ring
  have pos : 0 < 2 * a := lt_of_lt_of_le zero_lt_one half
  have up : 0 ≤ k * b := (mul_le_mul_left pos).mp (by
    rw [show 2 * a * 0 = 0 by constructive_ring, show 2 * a * (k * b) = 2 * (k * b * a) by constructive_ring, whole]
    exact mul_nonneg two0 sq)
  have top : 0 ≤ 2 * (b * b) - k * b := by
    have g := mul_nonneg up (le_iff_sub_nonneg.mp half)
    rw [show k * b * (2 * a - 1) = 2 * (k * b * a) - k * b by constructive_ring, whole] at g
    exact g
  have hη := le_of_lt hη
  obtain ⟨z1, z2⟩ := z.gaps; obtain ⟨b1, b2⟩ := bb.gaps
  have lowη := mul_nonneg hη top; have g1 := mul_nonneg up r1; have g2 := mul_nonneg up r2
  rw [show k * b * (1 + η - a) = k * b + k * b * η - k * b * a by constructive_ring, whole] at g1
  rw [show k * b * (a + η - 1) = k * b * a + k * b * η - k * b by constructive_ring, whole] at g2
  have big := mul_nonneg (mul_nonneg two0 hη) b1
  have flat := mul_nonneg (mul_nonneg two0 (mul_nonneg C0 hη)) (le_iff_sub_nonneg.mp (le_of_lt η1))
  have room : (2 * (M * M + C) + C + 1) * η ≤ ε := le_trans (le_of_eq_add (c := (2 * (M * M + C) + C + 1) * (κ' - η)) (by constructive_ring)
    (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg two0 (add_nonneg MM C0)) C0) o) (le_of_lt (lt_iff_sub_pos.mp (lt_trans η0 ηκ))))) fits
  have room := le_iff_sub_nonneg.mp room
  generalize k * b = x at *
  constructor
  · exact le_of_eq_add (c := (W + η - s) + (x + x * η - b * b) + (b * b + C * η - M * M) + η * (2 * (b * b) - x)
      + 2 * η * (M * M + C * η - b * b) + 2 * (C * η) * (1 - η) + (ε - (2 * (M * M + C) + C + 1) * η)) (by constructive_ring)
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg z1 g1) b2) lowη) big) flat) room)
  · exact le_of_eq_add (c := (s + η - W) + (b * b + x * η - x) + (M * M + C * η - b * b) + η * (2 * (b * b) - x)
      + 2 * η * (M * M + C * η - b * b) + 2 * (C * η) * (1 - η) + (ε - (2 * (M * M + C) + C + 1) * η)) (by constructive_ring)
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg z2 g2) b1) lowη) big) flat) room)

/-- **Every fine enough row has an average of its own.** In plain words: what it reads for the size S is near N, which is above 0, so it can be
divided by. Formally: for any reading y there is a k with k times the size equal to y. -/
theorem exists_own_average {S : Nat → α → α → α → α} {N : α} (hN : 0 < N) (size : Settles κ S N) :
    ∃ δ, 0 < δ ∧ ∀ n h L c, Row κ n h L c → h < δ → ∀ y, ∃ k, k * S n h L c = y := by
  obtain ⟨t, t0, e⟩ : ∃ t : α, 0 < t ∧ 2 * t = 1 := ⟨recip _ two_pos, recip_pos _ two_pos, mul_recip _ two_pos⟩
  have half := mul_pos hN t0
  obtain ⟨δ, hδ, near⟩ := size _ half
  refine ⟨δ, hδ, fun n h L c row hh y => ?_⟩
  have g := le_iff_sub_nonneg.mp (near n h L c row hh).2
  generalize S n h L c = s at g ⊢
  have pos : 0 < s := by
    refine lt_of_lt_of_le half (le_iff_sub_nonneg.mpr ?_)
    rwa [show s + N * t - N = s - N * t + N * (2 * t - 1) by constructive_ring, e,
      show s - N * t + N * (1 - 1) = s - N * t by constructive_ring] at g
  exact ⟨y * recip s pos, by
    rw [show y * recip s pos * s = y * (s * recip s pos) by constructive_ring, mul_recip]; constructive_ring⟩

/-- **The grid's own centres do as well**, for place, for momentum, or for any reading y. Take the spread about the average the row itself reads: k, its
average over its size (`exists_own_average`). It still settles on the spread about the wave's own average, W − r·M², with r one over the wave's size N. For a wave of
size 1 that is W − M². -/
theorem own_centre {y : Nat → α → α → α → Nat → V} {N W M r : α} (hr : N * r = 1)
    (size : Settles κ (fun n h L _ => h * ((onGrid K (n + 1)).inner (onRow f L h) (onRow f L h)).re) N)
    (spread : ∀ q, Settles κ (fun n h L c => h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about q (y n h L c) (onRow f L h))
      ((onGrid K (n + 1)).about q (y n h L c) (onRow f L h))).re) (W + q * q * N + 2 * (-q * M))) {ε : α} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ n h L c, Row κ n h L c → h < δ → ∀ k, k * (h * ((onGrid K (n + 1)).inner (onRow f L h) (onRow f L h)).re)
      = h * ((onGrid K (n + 1)).inner (y n h L c) (onRow f L h)).re →
      Within (h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about k (y n h L c) (onRow f L h))
        ((onGrid K (n + 1)).about k (y n h L c) (onRow f L h))).re) (W - r * (M * M)) ε := by
  obtain ⟨η, hη, fits⟩ := exists_share hε (add_nonneg (mul_self_nonneg N) (le_of_lt zero_lt_one))
  -- scaled to size 1, and back at the end
  have one := size.scaled r
  rw [show r * N = N * r by constructive_ring, hr] at one
  obtain ⟨δ, hδ, near⟩ := own_settles one ((spread 0).scaled r) ((average_settles size spread).scaled r) hη
  refine ⟨δ, hδ, fun n h L c row hh k own => ?_⟩
  have near := near n h L c row hh k (by
    show k * (r * (h * ((onGrid K (n + 1)).inner (onRow f L h) (onRow f L h)).re)) = r * (h * ((onGrid K (n + 1)).inner (y n h L c) (onRow f L h)).re)
    rw [← own]; constructive_ring)
  have near : Within (r * (h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about 0 (y n h L c) (onRow f L h))
      ((onGrid K (n + 1)).about 0 (y n h L c) (onRow f L h))).re) - k * (r * (h * ((onGrid K (n + 1)).inner (y n h L c) (onRow f L h)).re)))
    (r * (W + 0 * 0 * N + 2 * (-0 * M)) - r * M * (r * M)) η := near
  have back := (near.scaled N).wider fits
  rw [size_about (onGrid K (n + 1)) 0 (y n h L c) (onRow f L h)] at back
  rw [size_about (onGrid K (n + 1)) k (y n h L c) (onRow f L h)]
  generalize ((onGrid K (n + 1)).inner (y n h L c) (onRow f L h)).re = m at *
  generalize ((onGrid K (n + 1)).inner (onRow f L h) (onRow f L h)).re = s at *
  generalize ((onGrid K (n + 1)).inner (y n h L c) (y n h L c)).re = z at *
  have left : N * (r * (h * (z + 0 * 0 * s + 2 * (-0 * m))) - k * (r * (h * m))) = h * (z + k * k * s + 2 * (-k * m)) := by
    calc N * (r * (h * (z + 0 * 0 * s + 2 * (-0 * m))) - k * (r * (h * m))) = N * r * (h * z - k * (h * m)) := by constructive_ring
      _ = h * z + k * (h * m) - 2 * (k * (h * m)) := by rw [hr]; constructive_ring
      _ = h * z + k * (k * (h * s)) - 2 * (k * (h * m)) := by rw [own]
      _ = h * (z + k * k * s + 2 * (-k * m)) := by constructive_ring
  have right : N * (r * (W + 0 * 0 * N + 2 * (-0 * M)) - r * M * (r * M)) = W - r * (M * M) := by
    calc N * (r * (W + 0 * 0 * N + 2 * (-0 * M)) - r * M * (r * M)) = N * r * (W - r * (M * M)) := by constructive_ring
      _ = W - r * (M * M) := by rw [hr]; constructive_ring
  rwa [left, right] at back

/-! ## The same for a wave, from its areas -/

/-- The squared spread about any centre q, from the one about 0, the size N and the average M, with one step length for every stretch.
`WaveUncertainty.spread_about` says it for areas over the line. -/
theorem wide_about {y f : α → V} {N W M : α} (square : WideArea (fun x => (K.inner (K.about 0 (y x) (f x)) (K.about 0 (y x) (f x))).re) W)
    (size : WideArea (fun x => (K.inner (f x) (f x)).re) N) (mean : WideArea (fun x => (K.inner (y x) (f x)).re) M) (q : α) :
    WideArea (fun x => (K.inner (K.about q (y x) (f x)) (K.about q (y x) (f x))).re) (W + q * q * N + 2 * (-q * M)) :=
  ((square.add (size.scaled (q * q))).add ((mean.scaled (-q)).scaled 2)).congr fun x => by
    show (K.inner (K.about 0 (y x) (f x)) (K.about 0 (y x) (f x))).re + q * q * (K.inner (f x) (f x)).re + 2 * (-q * (K.inner (y x) (f x)).re) = _
    rw [size_about K 0 (y x) (f x), size_about K q (y x) (f x)]; constructive_ring

section Centres
variable {N W M : α} (hκ : 0 < κ) (wave : SmoothWave K f f') (size : WideArea (fun x => (K.inner (f x) (f x)).re) N)
include hκ wave size

/-- The squared spreads in place about every centre, read on the row, from three of the wave's areas. -/
theorem place_about (square : WideArea (fun x => (K.inner (offPlace K 0 f x) (offPlace K 0 f x)).re) W)
    (mean : WideArea (fun x => (K.inner (K.smul (Cx.ofScalar x) (f x)) (f x)).re) M) (q : α) :
    Settles κ (fun n h L _ => h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about q (place K (stop (-L) h) (onRow f L h)) (onRow f L h))
      ((onGrid K (n + 1)).about q (place K (stop (-L) h) (onRow f L h)) (onRow f L h))).re) (W + q * q * N + 2 * (-q * M)) :=
  wide_place hκ wave q (wide_about (y := fun x => K.smul (Cx.ofScalar x) (f x)) square size mean q)

/-- **The average place the grid reads settles on the wave's own.** -/
theorem place_average (square : WideArea (fun x => (K.inner (offPlace K 0 f x) (offPlace K 0 f x)).re) W)
    (mean : WideArea (fun x => (K.inner (K.smul (Cx.ofScalar x) (f x)) (f x)).re) M) :
    Settles κ (fun n h L _ => h * ((onGrid K (n + 1)).inner (place K (stop (-L) h) (onRow f L h)) (onRow f L h)).re) M :=
  average_settles (y := fun _ h L _ => place K (stop (-L) h) (onRow f L h)) (wide_size hκ wave size) (place_about hκ wave size square mean)

/-- **And the squared spread in place about the grid's own average settles on the wave's about its own.** -/
theorem place_own_centre {r : α} (hr : N * r = 1) (square : WideArea (fun x => (K.inner (offPlace K 0 f x) (offPlace K 0 f x)).re) W)
    (mean : WideArea (fun x => (K.inner (K.smul (Cx.ofScalar x) (f x)) (f x)).re) M) {ε : α} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ n h L c, Row κ n h L c → h < δ → ∀ k, k * (h * ((onGrid K (n + 1)).inner (onRow f L h) (onRow f L h)).re)
      = h * ((onGrid K (n + 1)).inner (place K (stop (-L) h) (onRow f L h)) (onRow f L h)).re →
      Within (h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about k (place K (stop (-L) h) (onRow f L h)) (onRow f L h))
        ((onGrid K (n + 1)).about k (place K (stop (-L) h) (onRow f L h)) (onRow f L h))).re) (W - r * (M * M)) ε :=
  own_centre (y := fun _ h L _ => place K (stop (-L) h) (onRow f L h)) hr (wide_size hκ wave size) (place_about hκ wave size square mean) hε

variable (whole : EvenWave K f f')
include whole

/-- The squared spreads in momentum about every centre, read on the row, from three of the wave's areas. -/
theorem momentum_about (square : WideArea (fun x => (K.inner (offMomentum K 0 f f' x) (offMomentum K 0 f f' x)).re) W)
    (mean : WideArea (fun x => (K.inner (K.smul (-Cx.I) (f' x)) (f x)).re) M) (q : α) :
    Settles κ (fun n h L c => h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about q (momentum K n c (onRow f L h)) (onRow f L h))
      ((onGrid K (n + 1)).about q (momentum K n c (onRow f L h)) (onRow f L h))).re) (W + q * q * N + 2 * (-q * M)) :=
  wide_momentum hκ wave whole q (wide_about (y := fun x => K.smul (-Cx.I) (f' x)) square size mean q)

/-- **The average momentum the grid reads settles on the wave's own.** -/
theorem momentum_average (square : WideArea (fun x => (K.inner (offMomentum K 0 f f' x) (offMomentum K 0 f f' x)).re) W)
    (mean : WideArea (fun x => (K.inner (K.smul (-Cx.I) (f' x)) (f x)).re) M) :
    Settles κ (fun n h L c => h * ((onGrid K (n + 1)).inner (momentum K n c (onRow f L h)) (onRow f L h)).re) M :=
  average_settles (y := fun n h L c => momentum K n c (onRow f L h)) (wide_size hκ wave size) (momentum_about hκ wave size whole square mean)

/-- **And the squared spread in momentum about the grid's own average settles on the wave's about its own.** -/
theorem momentum_own_centre {r : α} (hr : N * r = 1) (square : WideArea (fun x => (K.inner (offMomentum K 0 f f' x) (offMomentum K 0 f f' x)).re) W)
    (mean : WideArea (fun x => (K.inner (K.smul (-Cx.I) (f' x)) (f x)).re) M) {ε : α} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ n h L c, Row κ n h L c → h < δ → ∀ k, k * (h * ((onGrid K (n + 1)).inner (onRow f L h) (onRow f L h)).re)
      = h * ((onGrid K (n + 1)).inner (momentum K n c (onRow f L h)) (onRow f L h)).re →
      Within (h * ((onGrid K (n + 1)).inner ((onGrid K (n + 1)).about k (momentum K n c (onRow f L h)) (onRow f L h))
        ((onGrid K (n + 1)).about k (momentum K n c (onRow f L h)) (onRow f L h))).re) (W - r * (M * M)) ε :=
  own_centre (y := fun n h L c => momentum K n c (onRow f L h)) hr (wide_size hκ wave size) (momentum_about hκ wave size whole square mean) hε

end Centres

/-! ## One such wave -/

section Example
open ConstructiveReal BumpWave TameCurve
local notation "R" => ConstructiveReal

/-- On the constructive reals there are rows as fine as you like, for every κ above 0. -/
theorem fine_rows {κ δ : R} (hκ : 0 < κ) (hδ : 0 < δ) : ∃ n h L c, Row κ n h L c ∧ h < δ :=
  exists_row exists_whole_above (fun a a0 => ⟨root 1 a, root_nonneg _ _, root_mul_self a0⟩) hκ hδ

/-- **The bump wave has one bound for all places.** -/
theorem wave_even : EvenWave amplitude wave waveSlope := by
  have past : ∀ x : R, bump aboveZero x = 0 → bump aboveZero x * bump aboveZero x = 0 ∧ -4 * (x * bump aboveZero x) = 0 := fun x z => by
    rw [z]; exact ⟨by constructive_ring, by constructive_ring⟩
  obtain ⟨M, M0, step, near⟩ := (tame_square aboveZero_part).every_step (fun x hx => past x (bump_far aboveZero_part hx).1)
    (fun x hx => past x (bump_before aboveZero_part hx))
  refine ⟨⟨M * M, mul_nonneg M0 M0, fun x h h0 h1 => ?_⟩, ⟨M * M, fun x => ?_⟩⟩
  · obtain ⟨e, far, small⟩ := plain_step (step x h h0 h1)
    exact ⟨e, far, le_trans small (le_of_eq (by constructive_ring))⟩
  · obtain ⟨a, b⟩ := near x
    have a := within_zero_iff.mp a; have b := within_zero_iff.mp b
    show (amplitude.inner (Cx.ofScalar (bump aboveZero x * bump aboveZero x)) (Cx.ofScalar (bump aboveZero x * bump aboveZero x))).re ≤ M * M ∧
      (amplitude.inner (Cx.ofScalar (-4 * (x * bump aboveZero x))) (Cx.ofScalar (-4 * (x * bump aboveZero x)))).re ≤ M * M
    rw [size_plain, size_plain]
    exact ⟨mul_self_le_of_within a.1 a.2, mul_self_le_of_within b.1 b.2⟩

/-- **Its squared spread in momentum, read on a row that gets wider as it gets finer, settles on 256/105**, the number worked out on the line. -/
theorem wave_momentum_read {κ : R} (hκ : 0 < κ) : Settles κ (fun n h L c =>
    h * ((onGrid amplitude (n + 1)).inner ((onGrid amplitude (n + 1)).about 0 (momentum amplitude n c (onRow wave L h)) (onRow wave L h))
      ((onGrid amplitude (n + 1)).about 0 (momentum amplitude n c (onRow wave L h)) (onRow wave L h))).re) (ofFraction (256 / 105)) :=
  wide_momentum hκ wave_smooth wave_even 0 wave_wholes.2.2.2

/-- Its average place is 0 and so is its average momentum, with one step length for every stretch. -/
theorem wave_means : WideArea (fun x => (amplitude.inner (amplitude.smul (Cx.ofScalar x) (wave x)) (wave x)).re) 0 ∧
    WideArea (fun x => (amplitude.inner (amplitude.smul (-Cx.I) (waveSlope x)) (wave x)).re) 0 := by
  refine ⟨wave_average.2.congr fun x => ?_, wideArea_nothing.congr fun x => ?_⟩
  · rw [amplitude.smul_inner]
    generalize amplitude.inner (wave x) (wave x) = z
    show x * z.re = x * z.re - -(0 : R) * z.im
    constructive_ring
  · -- a real wave's momentum is off by a quarter turn from it at every place
    show (0 : R) = (-(0 : R) * (-4 * (x * bump aboveZero x)) - -1 * 0) * (bump aboveZero x * bump aboveZero x)
      - -(-(0 : R) * 0 + -1 * (-4 * (x * bump aboveZero x))) * 0
    constructive_ring

/-! The bump wave has all that the theorems above ask for: its bound is the limit of the grids', and the averages and the spreads about them that the
grids read close in on its own, with r one over its size. -/

example : ofFraction (256 / 315) * ofFraction (256 / 315) ≤ 4 * (ofFraction (256 / 3465) * ofFraction (256 / 105)) :=
  bound_from_grids zero_lt_one (fun _ => fine_rows zero_lt_one) wave_smooth wave_even 0 0 wave_wholes.1.2 wave_wholes.2.1.2 wave_wholes.2.2.2

example {κ : R} (hκ : 0 < κ) :
    Settles κ (fun n h L c => h * ((onGrid amplitude (n + 1)).inner (momentum amplitude n c (onRow wave L h)) (onRow wave L h)).re) 0 :=
  momentum_average hκ wave_smooth wave_wholes.1.2 wave_even wave_wholes.2.2.2 wave_means.2

example {κ r ε : R} (hκ : 0 < κ) (hr : ofFraction (256 / 315) * r = 1) (hε : 0 < ε) := And.intro
  (place_own_centre hκ wave_smooth wave_wholes.1.2 hr wave_wholes.2.1.2 wave_means.1 hε)
  (momentum_own_centre hκ wave_smooth wave_wholes.1.2 wave_even hr wave_wholes.2.2.2 wave_means.2 hε)

end Example

end RealityCheck.WideGrid
