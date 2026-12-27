import RealityCheck.Area
import RealityCheck.Uncertainty

/-!
# The uncertainty bound for every smooth wave on the line, without choice

A wave on the line has a value at each place: a number, a spinor, or anything with an inner product (`InnerProduct`). Position
multiplies the value by its place, and momentum is −i times the wave's slope. For every smooth wave that dies away, with N its size,
U its squared spread in place about any centre p and W its squared spread in momentum about any centre q,

  N² ≤ 4·U·W   (`wave_uncertainty`),

which for a wave of size 1 is the usual bound with ħ = 1.

The proof is one picture. Take the wave's part off p in place and its part off q in momentum, mix s of the first with t·i of the
second, and look at the mix's size, which is nowhere below 0. Opened up it is s² of the first size, t² of the second, and s·t of a
cross term, 2(x − p)·Re⟨f | f′⟩. That cross term with |f|² added is the slope of (x − p)·|f|² (`EvenSlope.times_place`), and a curve
that dies away both ways has no area under its slope. So the cross term's area is −N, and s²U + t²W − stN is not below 0 for any s and
t. That leaves no room for N² above 4UW (`le_of_mixes`).

The centre q drops out, since a wave and i times itself have no real overlap. Nothing here is a limit of grids, and no root is taken.

`SmoothWave` says what is asked of the wave: over each stretch its slope is even and both it and its slope are bounded, and L·|f(±L)|²
goes to 0. The three areas are asked for as numbers (`LineArea`): a wave hands them over with it.

Known mathematics and physics (Weyl 1928; Kennard 1927; Robertson 1929). It hands over no wave. On any numbers a theory can bring; core
Lean only, no choice.
-/

namespace RealityCheck.WaveUncertainty

open Lean.Grind Constructive ConstructiveOrderedField Slope Area

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

/-! ## Even slopes -/

/-- **The slope of a curve multiplied by its distance from p**: (x − p)·F has slope F + (x − p)·F′, evenly, when F has the even slope
F′ and F′ is bounded. Familiar name: the product rule, for one factor a line. -/
theorem _root_.RealityCheck.Area.EvenSlope.times_place {F F' : α → α} {a b C B P p : α} (even : EvenSlope F F' a b C)
    (steep : ∀ x, a ≤ x → x ≤ b → F' x ≤ B ∧ -B ≤ F' x) (far : ∀ y, a ≤ y → y ≤ b → y - p ≤ P ∧ -P ≤ y - p) :
    EvenSlope (fun x => (x - p) * F x) (fun x => F x + (x - p) * F' x) a b (P * C + B) := by
  intro x y ax xy yb
  have ay := le_trans ax xy
  have xb := le_trans xy yb
  have miss := (even x y ax xy yb).times (far y ay yb).1 (far y ay yb).2
  have hh := mul_self_nonneg (y - x)
  have u := mul_nonneg hh (le_iff_sub_nonneg.mp (steep x ax xb).1)
  have d := mul_nonneg hh (le_iff_sub_nonneg.mp (steep x ax xb).2)
  -- what the product of the two small steps leaves
  have corner : Within ((y - p) * (F x + (y - x) * F' x)) ((x - p) * F x + (y - x) * (F x + (x - p) * F' x))
      (B * ((y - x) * (y - x))) :=
    ⟨le_of_eq_add (c := (y - x) * (y - x) * (B - F' x)) (by constructive_ring) u,
      le_of_eq_add (c := (y - x) * (y - x) * (F' x - -B)) (by constructive_ring) d⟩
  exact (miss.trans corner).wider (le_of_eq (by constructive_ring))

/-! ## Sizes of values -/

section Sizes
variable {V : Type} (K : InnerProduct α V)

/-- The size of a sum, multiplied out. -/
theorem size_add (s t : V) : (K.inner (K.add s t) (K.add s t)).re
    = (K.inner s s).re + (K.inner t t).re + 2 * (K.inner s t).re := by
  rw [K.inner_add, K.add_inner, K.add_inner, K.inner_conj s t]
  show (K.inner s s).re + (K.inner s t).re + ((K.inner s t).re + (K.inner t t).re) = _
  constructive_ring

theorem size_scaled (h : α) (s : V) : (K.inner (K.smul (Cx.ofScalar h) s) (K.smul (Cx.ofScalar h) s)).re = h * h * (K.inner s s).re := by
  rw [K.inner_smul, K.smul_inner]
  generalize K.inner s s = z
  show h * (h * z.re - -(0 : α) * z.im) - 0 * (h * z.im + -(0 : α) * z.re) = h * h * z.re
  constructive_ring

/-- The overlap of two values is no larger than c, either way, when their sizes are at most A and B with A·B ≤ c². -/
theorem overlap_within {s t : V} {A B c : α} (hs : (K.inner s s).re ≤ A) (ht : (K.inner t t).re ≤ B) (hc : 0 ≤ c)
    (fits : A * B ≤ c * c) : (K.inner s t).re ≤ c ∧ -c ≤ (K.inner s t).re := by
  have cs := K.cauchy_schwarz s t
  have s0 := K.inner_nonneg s; have t0 := K.inner_nonneg t
  have cs : (K.inner s t).re * (K.inner s t).re + (K.inner s t).im * (K.inner s t).im ≤ (K.inner s s).re * (K.inner t t).re := cs
  generalize (K.inner s s).re = S at *; generalize (K.inner t t).re = T at *
  have ab : S * T ≤ A * B := le_of_eq_add (c := (A - S) * B + S * (B - T)) (by constructive_ring)
    (add_nonneg (mul_nonneg (le_iff_sub_nonneg.mp hs) (le_trans t0 ht)) (mul_nonneg s0 (le_iff_sub_nonneg.mp ht)))
  refine within_of_mul_self_le hc (le_trans (le_of_eq_add rfl (mul_self_nonneg (K.inner s t).im)) (le_trans cs (le_trans ab fits)))

/-! ## Smooth waves -/

/-- **A smooth wave f with slope f′ that dies away.** In plain words: on every stretch, the wave goes along its slope with a miss no
larger than some number times the step's square; the wave and its slope stay bounded there; and far out the wave is small enough that
its size times the distance goes to nothing. Every wave that is twice differentiable with bounded curvature on each stretch and falls
faster than 1/√|x| is one. -/
structure SmoothWave (f f' : α → V) : Prop where
  even : ∀ L, 0 ≤ L → ∃ M, 0 ≤ M ∧ ∀ x y, -L ≤ x → x ≤ y → y ≤ L → ∃ e : V,
    f y = K.add (K.add (f x) (K.smul (Cx.ofScalar (y - x)) (f' x))) e ∧
      (K.inner e e).re ≤ M * (((y - x) * (y - x)) * ((y - x) * (y - x)))
  bounded : ∀ L, 0 ≤ L → ∃ B, ∀ x, -L ≤ x → x ≤ L → (K.inner (f x) (f x)).re ≤ B ∧ (K.inner (f' x) (f' x)).re ≤ B
  fades : ∀ ε, 0 < ε → ∃ L₀, 0 ≤ L₀ ∧ ∀ L, L₀ ≤ L →
    L * (K.inner (f L) (f L)).re ≤ ε ∧ L * (K.inner (f (-L)) (f (-L))).re ≤ ε

variable {K} {f f' : α → V}

/-- **The size of a smooth wave has an even slope**, 2·Re⟨f | f′⟩, on every stretch, and that slope is bounded there. -/
theorem SmoothWave.size_slope (wave : SmoothWave K f f') {L : α} (hL : 0 ≤ L) : ∃ C B : α, 0 ≤ C ∧ 0 ≤ B ∧
    EvenSlope (fun x => (K.inner (f x) (f x)).re) (fun x => 2 * (K.inner (f x) (f' x)).re) (-L) L C ∧
    ∀ x, -L ≤ x → x ≤ L → 2 * (K.inner (f x) (f' x)).re ≤ B ∧ -B ≤ 2 * (K.inner (f x) (f' x)).re := by
  obtain ⟨M, hM, even⟩ := wave.even L hL
  obtain ⟨B, bounded⟩ := wave.bounded L hL
  have hB : 0 ≤ B := le_trans (K.inner_nonneg _) (bounded L (stretch hL) (le_refl L)).1
  have two : (0 : α) ≤ 2 := le_of_lt two_pos
  have steep : ∀ x, -L ≤ x → x ≤ L → 2 * (K.inner (f x) (f' x)).re ≤ 2 * B ∧ -(2 * B) ≤ 2 * (K.inner (f x) (f' x)).re :=
    fun x lo hi => by
      obtain ⟨u, d⟩ := overlap_within K (bounded x lo hi).1 (bounded x lo hi).2 hB (le_refl _)
      exact ⟨le_of_eq_add (c := 2 * (B - (K.inner (f x) (f' x)).re)) (by constructive_ring) (mul_nonneg two (le_iff_sub_nonneg.mp u)),
        le_of_eq_add (c := 2 * ((K.inner (f x) (f' x)).re - -B)) (by constructive_ring) (mul_nonneg two (le_iff_sub_nonneg.mp d))⟩
  -- no step in the stretch is longer than 2L, so its square is at most H = 4L²
  obtain ⟨H, eH⟩ : ∃ H : α, H = (2 * L) * (2 * L) := ⟨_, rfl⟩
  have hH : 0 ≤ H := by rw [eH]; exact mul_self_nonneg _
  obtain ⟨S, eS⟩ : ∃ S : α, S = 2 * (B + H * B) := ⟨_, rfl⟩
  have hS : 0 ≤ S := by rw [eS]; exact mul_nonneg two (add_nonneg hB (mul_nonneg hH hB))
  have hSM : 0 ≤ S + M := add_nonneg hS hM
  refine ⟨B + H * M + 2 * (S + M), 2 * B, add_nonneg (add_nonneg hB (mul_nonneg hH hM)) (mul_nonneg two hSM), mul_nonneg two hB,
    ?_, steep⟩
  intro x y lx xy yl
  obtain ⟨e, step, small⟩ := even x y lx xy yl
  have xl := le_trans xy yl
  obtain ⟨b1, b2⟩ := bounded x lx xl
  have h0 := le_iff_sub_nonneg.mp xy
  have short : (y - x) * (y - x) ≤ H := by
    rw [eH]
    refine mul_self_le_of_within (le_of_eq_add (c := (L - y) + (x - -L)) (by constructive_ring)
      (add_nonneg (le_iff_sub_nonneg.mp yl) (le_iff_sub_nonneg.mp lx))) ?_
    exact le_of_eq_add (c := (y - x) + 2 * L) (by constructive_ring) (add_nonneg h0 (mul_nonneg two hL))
  have hh := mul_self_nonneg (y - x)
  show Within (K.inner (f y) (f y)).re ((K.inner (f x) (f x)).re + (y - x) * (2 * (K.inner (f x) (f' x)).re)) _
  -- the straight step s = f + h·f′, whose size is at most S
  obtain ⟨s, es⟩ : ∃ s : V, s = K.add (f x) (K.smul (Cx.ofScalar (y - x)) (f' x)) := ⟨_, rfl⟩
  have cross : (K.inner (f x) (K.smul (Cx.ofScalar (y - x)) (f' x))).re = (y - x) * (K.inner (f x) (f' x)).re := by
    rw [K.inner_smul]
    show (y - x) * (K.inner (f x) (f' x)).re - 0 * (K.inner (f x) (f' x)).im = _
    constructive_ring
  have size_s : (K.inner s s).re = (K.inner (f x) (f x)).re + (y - x) * (y - x) * (K.inner (f' x) (f' x)).re
      + 2 * ((y - x) * (K.inner (f x) (f' x)).re) := by rw [es, size_add, size_scaled, cross]
  have n1 := K.inner_nonneg (f x); have n2 := K.inner_nonneg (f' x); have n3 := K.inner_nonneg e
  -- 2·h·Re⟨f | f′⟩ is at most |f|² + h²|f′|², since the straight step the other way has a size too
  have other := K.inner_nonneg (K.add (f x) (K.smul (Cx.ofScalar (-(y - x))) (f' x)))
  have cross' : (K.inner (f x) (K.smul (Cx.ofScalar (-(y - x))) (f' x))).re = -(y - x) * (K.inner (f x) (f' x)).re := by
    rw [K.inner_smul]
    show -(y - x) * (K.inner (f x) (f' x)).re - 0 * (K.inner (f x) (f' x)).im = _
    constructive_ring
  rw [size_add, size_scaled, cross'] at other
  rw [← es] at step
  have size_y : (K.inner (f y) (f y)).re = (K.inner s s).re + (K.inner e e).re + 2 * (K.inner s e).re := by rw [step, size_add]
  generalize y - x = h at *
  have s_le : (K.inner s s).re ≤ S := by
    rw [size_s, eS]
    generalize (K.inner (f x) (f x)).re = p at *; generalize (K.inner (f' x) (f' x)).re = r at *
    generalize (K.inner (f x) (f' x)).re = c at *
    exact le_of_eq_add (c := (p + -h * -h * r + 2 * (-h * c)) + 2 * (B - p) + 2 * (H * (B - r) + (H - h * h) * r)) (by constructive_ring)
      (add_nonneg (add_nonneg other (mul_nonneg two (le_iff_sub_nonneg.mp b1)))
        (mul_nonneg two (add_nonneg (mul_nonneg hH (le_iff_sub_nonneg.mp b2)) (mul_nonneg (le_iff_sub_nonneg.mp short) n2))))
  have tail : (K.inner s e).re ≤ (S + M) * (h * h) ∧ -((S + M) * (h * h)) ≤ (K.inner s e).re := by
    refine overlap_within K s_le small (mul_nonneg hSM hh) (le_of_eq_add
      (c := (S * S + M * M + S * M) * ((h * h) * (h * h))) (by constructive_ring) (mul_nonneg ?_ (mul_self_nonneg (h * h))))
    exact add_nonneg (add_nonneg (mul_self_nonneg S) (mul_self_nonneg M)) (mul_nonneg hS hM)
  rw [size_y, size_s]
  obtain ⟨t1, t2⟩ := tail
  have t1 := le_iff_sub_nonneg.mp t1; have t2 := le_iff_sub_nonneg.mp t2
  have b1 := le_iff_sub_nonneg.mp b1; have b2 := le_iff_sub_nonneg.mp b2
  have small := le_iff_sub_nonneg.mp small; have short := le_iff_sub_nonneg.mp short
  generalize (K.inner (f x) (f x)).re = p at *; generalize (K.inner (f' x) (f' x)).re = r at *
  generalize (K.inner (f x) (f' x)).re = c at *; generalize (K.inner s e).re = w at *; generalize (K.inner e e).re = z at *
  have hhr := mul_nonneg hh n2
  have hhb := mul_nonneg hh b2
  have room := mul_nonneg (mul_nonneg hM hh) short
  refine ⟨le_of_eq_add (c := h * h * (B - r) + (M * (h * h * (h * h)) - z) + M * (h * h) * (H - h * h)
      + 2 * ((S + M) * (h * h) - w)) (by constructive_ring) ?_,
    le_of_eq_add (c := h * h * r + z + (B + H * M) * (h * h) + 2 * (w - -((S + M) * (h * h)))) (by constructive_ring) ?_⟩
  · exact add_nonneg (add_nonneg (add_nonneg hhb small) room) (mul_nonneg two t1)
  · exact add_nonneg (add_nonneg (add_nonneg hhr n3) (mul_nonneg (add_nonneg hB (mul_nonneg hH hM)) hh)) (mul_nonneg two t2)

/-- **What dies away has no area under its slope.** For a smooth wave, |f|² + (x − p)·2·Re⟨f | f′⟩, the slope of (x − p)·|f|², has area
0 over the line, whatever the centre p. Familiar name: integration by parts with no boundary term. -/
theorem SmoothWave.no_area (wave : SmoothWave K f f') (p : α) :
    LineArea (fun x => (K.inner (f x) (f x)).re + (x - p) * (2 * (K.inner (f x) (f' x)).re)) 0 := by
  obtain ⟨above, below⟩ := size_below p
  have hp : 0 ≤ p * p + 1 := add_nonneg (mul_self_nonneg p) (le_of_lt zero_lt_one)
  have two : (0 : α) ≤ 2 := le_of_lt two_pos
  have up := le_iff_sub_nonneg.mp above
  have dn := le_iff_sub_nonneg.mp below
  refine ⟨fun L => (L - p) * (K.inner (f L) (f L)).re - (-L - p) * (K.inner (f (-L)) (f (-L))).re, fun L hL => ?_, fun ε hε => ?_⟩
  · obtain ⟨C, B, hC, hB, even, steep⟩ := wave.size_slope hL
    have hP : 0 ≤ L + (p * p + 1) := add_nonneg hL hp
    refine area_of_rise (F := fun x => (x - p) * (K.inner (f x) (f x)).re) (stretch hL) (add_nonneg (mul_nonneg hP hC) hB)
      (even.times_place steep fun y lo hi => ⟨?_, ?_⟩)
    · exact le_of_eq_add (c := (L - y) + (p - -(p * p + 1))) (by constructive_ring) (add_nonneg (le_iff_sub_nonneg.mp hi) dn)
    · exact le_of_eq_add (c := (y - -L) + (p * p + 1 - p)) (by constructive_ring) (add_nonneg (le_iff_sub_nonneg.mp lo) up)
  · obtain ⟨η, hη, fits⟩ := exists_share hε (le_of_lt four_pos)
    obtain ⟨l, l0, small⟩ := wave.fades η hη
    obtain ⟨L₀, L0, lL, pL⟩ := exists_past_both l0 hp
    refine ⟨L₀, L0, fun L hL => ?_⟩
    obtain ⟨s1, s2⟩ := small L (le_trans lL hL)
    have s1 := le_iff_sub_nonneg.mp s1; have s2 := le_iff_sub_nonneg.mp s2
    have wide := le_iff_sub_nonneg.mp (le_trans pL hL)
    have fits := le_iff_sub_nonneg.mp fits
    have n1 := K.inner_nonneg (f L); have n2 := K.inner_nonneg (f (-L))
    show Within ((L - p) * (K.inner (f L) (f L)).re - (-L - p) * (K.inner (f (-L)) (f (-L))).re) 0 ε
    generalize (K.inner (f L) (f L)).re = u at *; generalize (K.inner (f (-L)) (f (-L))).re = v at *
    -- p is between −L and L
    have pl : 0 ≤ L - p := by have := add_nonneg wide up; rwa [show L - (p * p + 1) + (p * p + 1 - p) = L - p by constructive_ring] at this
    have pr : 0 ≤ L + p := by
      have := add_nonneg wide dn; rwa [show L - (p * p + 1) + (p - -(p * p + 1)) = L + p by constructive_ring] at this
    refine ⟨le_of_eq_add (c := 2 * (η - L * u) + 2 * (η - L * v) + (L + p) * u + (L - p) * v + (ε - 4 * η)) (by constructive_ring) ?_,
      le_of_eq_add (c := (L - p) * u + (L + p) * v + ε) (by constructive_ring)
        (add_nonneg (add_nonneg (mul_nonneg pl n1) (mul_nonneg pr n2)) (le_of_lt hε))⟩
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg two s1) (mul_nonneg two s2)) (mul_nonneg pr n1))
      (mul_nonneg pl n2)) fits

end Sizes

/-! ## The bound -/

/-- **If no mix is below 0, the cross term is small.** From s²U + t²W − stN ≥ 0 for every s and t, N² ≤ 4UW. Familiar name: the
discriminant of a form that is never negative. The mix that shows it is s = N, t a little more than 2U. -/
theorem le_of_mixes {U W N : α} (hU : 0 ≤ U) (hW : 0 ≤ W) (mix : ∀ s t : α, 0 ≤ s * s * U + (t * t * W + s * t * (0 + -1 * N))) :
    N * N ≤ 4 * (U * W) := by
  refine le_iff_not_lt.mpr fun gap => ?_
  have gap := lt_iff_sub_pos.mp gap
  obtain ⟨η, hη, fits⟩ := exists_share gap (add_nonneg hW (le_of_lt zero_lt_one))
  have m := mix N (2 * U + η)
  rw [show N * N * U + ((2 * U + η) * (2 * U + η) * W + N * (2 * U + η) * (0 + -1 * N))
    = 0 - (η * η + (U * (N * N - 4 * (U * W)) + η * (N * N - 4 * (U * W) - (W + 1) * η))) by constructive_ring] at m
  refine le_iff_not_lt.mp (le_iff_sub_nonneg.mpr m) (lt_of_lt_of_le (mul_pos hη hη) (le_of_eq_add rfl ?_))
  exact add_nonneg (mul_nonneg hU (le_of_lt gap)) (mul_nonneg (le_of_lt hη) (le_iff_sub_nonneg.mp fits))

variable {V : Type} (K : InnerProduct α V)

/-- Position's part off p at the place x: x·f − p·f. -/
def offPlace (p : α) (f : α → V) (x : α) : V := K.about p (K.smul (Cx.ofScalar x) (f x)) (f x)

/-- Momentum's part off q at the place x: −i·f′ − q·f. -/
def offMomentum (q : α) (f f' : α → V) (x : α) : V := K.about q (K.smul (-Cx.I) (f' x)) (f x)

/-- The two parts' overlap has imaginary part −(x − p)·Re⟨f | f′⟩: the centre q drops out. -/
theorem off_overlap (p q x : α) (f f' : α → V) :
    (K.inner (offPlace K p f x) (offMomentum K q f f' x)).im = -((x - p) * (K.inner (f x) (f' x)).re) := by
  unfold offPlace offMomentum InnerProduct.about
  rw [K.inner_add, K.inner_smul, K.inner_smul, K.add_inner, K.add_inner, K.smul_inner, K.smul_inner, K.smul_inner, K.smul_inner]
  have i0 := K.self_im (f x)
  generalize K.inner (f x) (f x) = n at *; generalize K.inner (f x) (f' x) = D
  simp [i0, show (Cx.I : Cx α).re = 0 from rfl, show (Cx.I : Cx α).im = 1 from rfl]
  constructive_ring

/-- **The uncertainty bound for every smooth wave on the line.** In plain words: a wave that is narrow in place is wide in momentum;
the two squared spreads multiply to at least a quarter of the wave's squared size, about any two centres. Formally: N² ≤ 4·U·W, where N
is the area under |f|², U the area under |x·f − p·f|² and W the area under |−i·f′ − q·f|², for every smooth wave f with slope f′ that dies
away. For N = 1 it is Δx·Δp ≥ ħ/2 with ħ = 1, in squares. -/
theorem wave_uncertainty (above : ∀ c : α, ∃ n : Nat, c ≤ (n : α)) {f f' : α → V} (wave : SmoothWave K f f') {p q N U W : α}
    (size : LineArea (fun x => (K.inner (f x) (f x)).re) N)
    (inPlace : LineArea (fun x => (K.inner (offPlace K p f x) (offPlace K p f x)).re) U)
    (inMomentum : LineArea (fun x => (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re) W) :
    N * N ≤ 4 * (U * W) := by
  refine le_of_mixes (inPlace.nonneg above fun x => K.inner_nonneg _) (inMomentum.nonneg above fun x => K.inner_nonneg _) fun s t => ?_
  refine LineArea.nonneg above ((inPlace.scaled (s * s)).add ((inMomentum.scaled (t * t)).add
    (((wave.no_area p).add (size.scaled (-1))).scaled (s * t)))) fun x => ?_
  show 0 ≤ s * s * (K.inner (offPlace K p f x) (offPlace K p f x)).re
    + (t * t * (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re
      + s * t * ((K.inner (f x) (f x)).re + (x - p) * (2 * (K.inner (f x) (f' x)).re) + -1 * (K.inner (f x) (f x)).re))
  -- the mix of s of the one part and t·i of the other
  have m := K.inner_nonneg (K.add (K.smul (Cx.ofScalar s) (offPlace K p f x))
    (K.smul (Cx.ofScalar t * Cx.I) (offMomentum K q f f' x)))
  have turn : ∀ w : Cx α, (Cx.conj (Cx.ofScalar s) * (Cx.ofScalar t * Cx.I) * w).re = -(s * t * w.im) := fun w => by
    simp [show (Cx.I : Cx α).re = 0 from rfl, show (Cx.I : Cx α).im = 1 from rfl]
    constructive_ring
  rw [K.combo, Cx.normSq_ofScalar, Cx.normSq_mul, Cx.normSq_ofScalar, Cx.normSq_I, turn, off_overlap] at m
  refine le_trans m (le_of_eq ?_)
  constructive_ring

end RealityCheck.WaveUncertainty
