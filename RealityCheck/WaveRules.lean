import RealityCheck.WaveUncertainty

/-!
# What can be done to a smooth wave

The rules that take one smooth wave to another, and what they do to its three areas, on any values that add and scale by the usual rules
(`InnerProduct.VectorRules`).

- **Mix two waves** and the mix is smooth and dies away (`SmoothWave.mix`).
- **Squeeze a wave** by m along the line: it is smooth again (`SmoothWave.squeezed`), and with w = 1/m its size is w times as large, its squared
  spread in place w³ times and its squared spread in momentum m times (`squeezed_areas`). For a wave kept at one size that is w² and m²: what
  place gains, momentum loses, and the two spreads multiplied stay as they were. The picture: press a wave together and its slopes get
  steeper by the same factor.
- **Momentum may act on either side of an overlap** (`SmoothWave.momentum_symmetric`). The picture: the overlap of two waves dies away both
  ways, so there is no area under its slope, and that slope is what the two orders differ by (`SmoothWave.parts`). So a wave's average momentum is a plain number (`SmoothWave.momentum_plain`).
- **Place and momentum differ by i in their order**: x·(pf) − p·(xf) = i·f inside any overlap (`canonical`), where the slope of x·f is
  f + x·f′ (`SmoothWave.times_place`).

Known mathematics and physics (the rules of slopes, integration by parts, the canonical commutation rule). On any numbers a theory can bring;
core Lean only, no choice.
-/

namespace RealityCheck.WaveUncertainty

open Lean.Grind Constructive ConstructiveOrderedField Slope Area

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

variable {V : Type}

/-- **States add and scale by the usual rules.** An `InnerProduct` asks only what overlaps can see; these are the rules of a vector space,
for the places where two states have to be the same state. -/
structure _root_.RealityCheck.InnerProduct.VectorRules (K : InnerProduct α V) : Prop where
  add_comm : ∀ s t, K.add s t = K.add t s
  add_assoc : ∀ s t u, K.add (K.add s t) u = K.add s (K.add t u)
  smul_add : ∀ a s t, K.smul a (K.add s t) = K.add (K.smul a s) (K.smul a t)
  add_smul : ∀ a b s, K.smul (a + b) s = K.add (K.smul a s) (K.smul b s)
  smul_smul : ∀ a b s, K.smul a (K.smul b s) = K.smul (a * b) s

/-- Two sums of two, added crosswise. -/
theorem _root_.RealityCheck.InnerProduct.VectorRules.crosswise {K : InnerProduct α V} (rules : K.VectorRules) (a b c d : V) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [rules.add_assoc a b, ← rules.add_assoc b c d, rules.add_comm b c, rules.add_assoc c b d, ← rules.add_assoc a c]

/-! ## Sizes -/

section Sizes
variable (K : InnerProduct α V)

theorem size_smul (a : Cx α) (s : V) : (K.inner (K.smul a s) (K.smul a s)).re = Cx.normSq a * (K.inner s s).re := by
  rw [K.inner_smul, K.smul_inner]
  have i := K.self_im s
  generalize K.inner s s = z at *
  show a.re * (a.re * z.re - -a.im * z.im) - a.im * (a.re * z.im + -a.im * z.re) = (a.re * a.re + a.im * a.im) * z.re
  rw [i]; constructive_ring

/-- The size of a sum is at most twice the two sizes together. -/
theorem size_add_le (s t : V) :
    (K.inner (K.add s t) (K.add s t)).re ≤ 2 * (K.inner s s).re + 2 * (K.inner t t).re := by
  have k := K.inner_nonneg (K.add s (K.smul (Cx.ofScalar (-1)) t))
  rw [size_add, size_scaled, K.inner_smul] at k
  have k : 0 ≤ (K.inner s s).re + -1 * -1 * (K.inner t t).re + 2 * (-1 * (K.inner s t).re - 0 * (K.inner s t).im) := k
  rw [size_add]
  exact le_of_eq_add (by constructive_ring) k

/-- The size of a state's part off a centre c, opened up. -/
theorem size_about (c : α) (y s : V) : (K.inner (K.about c y s) (K.about c y s)).re
    = (K.inner y y).re + c * c * (K.inner s s).re + 2 * (-c * (K.inner y s).re) := by
  unfold InnerProduct.about
  rw [size_add, size_smul, Cx.normSq_neg, Cx.normSq_ofScalar, K.inner_smul]
  show _ + _ + 2 * (-c * (K.inner y s).re - -(0 : α) * (K.inner y s).im) = _
  constructive_ring

/-- Off p in place, a wave's size is multiplied by the squared distance from p. -/
theorem size_offPlace (p : α) (f : α → V) (x : α) : (K.inner (offPlace K p f x) (offPlace K p f x)).re
    = (x - p) * (x - p) * (K.inner (f x) (f x)).re := by
  unfold offPlace
  rw [size_about, size_smul, Cx.normSq_ofScalar, K.smul_inner]
  generalize K.inner (f x) (f x) = n
  show x * x * n.re + p * p * n.re + 2 * (-p * (x * n.re - -(0 : α) * n.im)) = _
  constructive_ring

/-- Off q in momentum, a wave's size, opened up. -/
theorem size_offMomentum (q : α) (f f' : α → V) (x : α) : (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re
    = (K.inner (f' x) (f' x)).re + q * q * (K.inner (f x) (f x)).re + 2 * (q * (K.inner (f' x) (f x)).im) := by
  unfold offMomentum
  rw [size_about, size_smul, Cx.normSq_neg, Cx.normSq_I, K.smul_inner]
  generalize K.inner (f' x) (f x) = z
  show _ + _ + 2 * (-q * (-(0 : α) * z.re - - -(1 : α) * z.im)) = _
  constructive_ring

/-- The overlap of two states, each scaled by a plain number. -/
theorem inner_scaled (a b : α) (s t : V) :
    (K.inner (K.smul (Cx.ofScalar a) s) (K.smul (Cx.ofScalar b) t)).im = a * b * (K.inner s t).im := by
  rw [K.inner_smul, K.smul_inner]
  generalize K.inner s t = z
  show b * (a * z.im + -(0 : α) * z.re) + 0 * (a * z.re - -(0 : α) * z.im) = _
  constructive_ring

/-- **The squared spread about any centre c**, from the area Y under |y|², the wave's size N and its mean M: Y + c²N − 2cM. For size 1 the mean is
the centre that gives the least, Y − M². For place y is x·f, for momentum −i·f′. -/
theorem spread_about {y f : α → V} {Y N M : α} (square : LineArea (fun x => (K.inner (y x) (y x)).re) Y)
    (size : LineArea (fun x => (K.inner (f x) (f x)).re) N) (mean : LineArea (fun x => (K.inner (y x) (f x)).re) M) (c : α) :
    LineArea (fun x => (K.inner (K.about c (y x) (f x)) (K.about c (y x) (f x))).re) (Y + c * c * N + 2 * (-c * M)) :=
  ((square.add (size.scaled (c * c))).add ((mean.scaled (-c)).scaled 2)).congr fun x => (size_about K c (y x) (f x)).symm

end Sizes

/-! ## Mixing two waves -/

variable {K : InnerProduct α V}

/-- **A mix of two smooth waves is one**, for any amplitude c. -/
theorem SmoothWave.mix (rules : K.VectorRules) {f f' g g' : α → V} (wave : SmoothWave K f f') (wave' : SmoothWave K g g') (c : Cx α) :
    SmoothWave K (fun x => K.add (f x) (K.smul c (g x))) (fun x => K.add (f' x) (K.smul c (g' x))) := by
  have two : (0 : α) ≤ 2 := le_of_lt two_pos
  have n0 := Cx.normSq_nonneg c
  -- a mix of two values is no larger than twice the two bounds together
  have small : ∀ {s t : V} {A B : α}, (K.inner s s).re ≤ A → (K.inner t t).re ≤ B →
      (K.inner (K.add s (K.smul c t)) (K.add s (K.smul c t))).re ≤ 2 * A + 2 * (Cx.normSq c * B) := fun {s t A B} hs ht => by
    have k := size_add_le K s (K.smul c t)
    rw [size_smul] at k
    exact le_trans k (le_of_eq_add (c := 2 * (A - (K.inner s s).re) + 2 * (Cx.normSq c * (B - (K.inner t t).re))) (by constructive_ring)
      (add_nonneg (mul_nonneg two (le_iff_sub_nonneg.mp hs)) (mul_nonneg two (mul_nonneg n0 (le_iff_sub_nonneg.mp ht)))))
  refine ⟨fun L L0 => ?_, fun L L0 => ?_, fun ε hε => ?_⟩
  · obtain ⟨M, M0, even⟩ := wave.even L L0; obtain ⟨M', M0', even'⟩ := wave'.even L L0
    refine ⟨2 * M + 2 * (Cx.normSq c * M'), add_nonneg (mul_nonneg two M0) (mul_nonneg two (mul_nonneg n0 M0')), fun x y lx xy yl => ?_⟩
    obtain ⟨e, step, he⟩ := even x y lx xy yl; obtain ⟨e', step', he'⟩ := even' x y lx xy yl
    refine ⟨K.add e (K.smul c e'), ?_, le_trans (small he he') (le_of_eq (by constructive_ring))⟩
    show K.add (f y) (K.smul c (g y)) = K.add (K.add (K.add (f x) (K.smul c (g x)))
      (K.smul (Cx.ofScalar (y - x)) (K.add (f' x) (K.smul c (g' x))))) (K.add e (K.smul c e'))
    have order : K.smul (Cx.ofScalar (y - x)) (K.smul c (g' x)) = K.smul c (K.smul (Cx.ofScalar (y - x)) (g' x)) := by
      rw [rules.smul_smul, rules.smul_smul, show Cx.ofScalar (y - x) * c = c * Cx.ofScalar (y - x) by constructive_ring]
    rw [step, step', rules.smul_add c, rules.smul_add c, rules.smul_add (Cx.ofScalar (y - x)), order, rules.crosswise _ e, rules.crosswise (f x)]
  · obtain ⟨B, b⟩ := wave.bounded L L0; obtain ⟨B', b'⟩ := wave'.bounded L L0
    exact ⟨2 * B + 2 * (Cx.normSq c * B'), fun x lo hi => ⟨small (b x lo hi).1 (b' x lo hi).1, small (b x lo hi).2 (b' x lo hi).2⟩⟩
  · obtain ⟨η, hη, fits⟩ := exists_share hε (add_nonneg two (mul_nonneg two n0))
    obtain ⟨p, p0, hp⟩ := wave.fades η hη; obtain ⟨q, q0, hq⟩ := wave'.fades η hη
    obtain ⟨L₀, L0, pL, qL⟩ := exists_past_both p0 q0
    refine ⟨L₀, L0, fun L hL => ?_⟩
    have l0 := le_trans L0 hL
    obtain ⟨a, b⟩ := hp L (le_trans pL hL); obtain ⟨a', b'⟩ := hq L (le_trans qL hL)
    have both : ∀ {s t : V}, L * (K.inner s s).re ≤ η → L * (K.inner t t).re ≤ η →
        L * (K.inner (K.add s (K.smul c t)) (K.add s (K.smul c t))).re ≤ ε := fun {s t} hs ht => by
      have k := mul_nonneg l0 (le_iff_sub_nonneg.mp (small (le_refl (K.inner s s).re) (le_refl (K.inner t t).re)))
      refine le_trans (le_of_eq_add rfl k) (le_trans ?_ fits)
      exact le_of_eq_add (c := 2 * (η - L * (K.inner s s).re) + 2 * (Cx.normSq c * (η - L * (K.inner t t).re))) (by constructive_ring)
        (add_nonneg (mul_nonneg two (le_iff_sub_nonneg.mp hs)) (mul_nonneg two (mul_nonneg n0 (le_iff_sub_nonneg.mp ht))))
    exact ⟨both a a', both b b'⟩

/-! ## Momentum on either side -/

/-- The slope of a smooth wave's size has no area under it. -/
theorem SmoothWave.size_level {f f' : α → V} (wave : SmoothWave K f f') : LineArea (fun x => (K.inner (f x) (f' x)).re) 0 := by
  obtain ⟨t, _, e⟩ : ∃ t : α, 0 < t ∧ 2 * t = 1 := ⟨recip _ two_pos, recip_pos _ two_pos, mul_recip _ two_pos⟩
  have k := ((wave.no_area 0).add ((wave.no_area 1).scaled (-1))).scaled t
  rw [show t * (0 + -1 * 0) = 0 by constructive_ring] at k
  refine k.congr fun x => ?_
  show t * ((K.inner (f x) (f x)).re + (x - 0) * (2 * (K.inner (f x) (f' x)).re)
    + -1 * ((K.inner (f x) (f x)).re + (x - 1) * (2 * (K.inner (f x) (f' x)).re))) = _
  generalize (K.inner (f x) (f x)).re = n; generalize (K.inner (f x) (f' x)).re = d
  calc t * (n + (x - 0) * (2 * d) + -1 * (n + (x - 1) * (2 * d))) = 2 * t * d := by constructive_ring
    _ = d := by rw [e]; constructive_ring

/-- **A wave's average momentum is a plain number**: with p = −i times the slope, ⟨f | pf⟩ has no imaginary part left over the line. -/
theorem SmoothWave.momentum_plain {f f' : α → V} (wave : SmoothWave K f f') :
    LineArea (fun x => (K.inner (f x) (K.smul (-Cx.I) (f' x))).im) 0 := by
  have k := wave.size_level.scaled (-1)
  rw [show (-1 : α) * 0 = 0 by constructive_ring] at k
  refine k.congr fun x => ?_
  rw [K.inner_smul]
  generalize K.inner (f x) (f' x) = z
  show -1 * z.re = -(0 : α) * z.im + -1 * z.re
  constructive_ring

/-- **What two waves overlap in dies away, so its slope has no area**: ⟨f′ | g⟩ + ⟨f | g′⟩, times any amplitude c, so its real and its imaginary
part alike. Familiar name: integration by parts for two waves. The mixes f + c·g are smooth waves, and the slopes of their sizes say it. -/
theorem SmoothWave.parts (rules : K.VectorRules) {f f' g g' : α → V} (wave : SmoothWave K f f') (wave' : SmoothWave K g g') (c : Cx α) :
    LineArea (fun x => (c * (K.inner (f' x) (g x) + K.inner (f x) (g' x))).re) 0 := by
  have k := (wave.mix rules wave' c).size_level.add ((wave.size_level.add (wave'.size_level.scaled (Cx.normSq c))).scaled (-1))
  rw [show (0 : α) + -1 * (0 + Cx.normSq c * 0) = 0 by constructive_ring] at k
  refine k.congr fun x => ?_
  show (K.inner (K.add (f x) (K.smul c (g x))) (K.add (f' x) (K.smul c (g' x)))).re
    + -1 * ((K.inner (f x) (f' x)).re + Cx.normSq c * (K.inner (g x) (g' x)).re) = _
  rw [K.inner_add, K.add_inner, K.add_inner, K.inner_smul, K.inner_smul, K.smul_inner, K.smul_inner, K.inner_conj (f' x) (g x)]
  generalize K.inner (f x) (f' x) = a; generalize K.inner (f x) (g' x) = b; generalize K.inner (f' x) (g x) = d
  generalize K.inner (g x) (g' x) = h
  unfold Cx.normSq; simp only [Cx.add_re, Cx.add_im, Cx.mul_re, Cx.mul_im, Cx.conj_re, Cx.conj_im]
  constructive_ring

/-- **Momentum is symmetric**: ⟨pf | g⟩ and ⟨f | pg⟩, with p = −i times the slope, have the same area over the line, in their real and
imaginary parts alike. Said as: their difference, times any amplitude c, has area 0. Place is symmetric at every single place. -/
theorem SmoothWave.momentum_symmetric (rules : K.VectorRules) {f f' g g' : α → V} (wave : SmoothWave K f f') (wave' : SmoothWave K g g')
    (c : Cx α) :
    LineArea (fun x => (c * (K.inner (K.smul (-Cx.I) (f' x)) (g x) - K.inner (f x) (K.smul (-Cx.I) (g' x)))).re) 0 := by
  refine (wave.parts rules wave' (c * Cx.I)).congr fun x => congrArg Cx.re ?_
  rw [K.smul_inner, K.inner_smul, show Cx.conj (-Cx.I) = (Cx.I : Cx α) from
    Cx.ext' (show -(0 : α) = 0 by constructive_ring) (show - -(1 : α) = 1 by constructive_ring)]
  constructive_ring

/-- **Multiplied by the place, a smooth wave has the slope f + x·f′** on every stretch. -/
theorem SmoothWave.times_place (rules : K.VectorRules) {f f' : α → V} (wave : SmoothWave K f f') {L : α} (L0 : 0 ≤ L) :
    ∃ M, 0 ≤ M ∧ ∀ x y, -L ≤ x → x ≤ y → y ≤ L → ∃ e : V, K.smul (Cx.ofScalar y) (f y) = K.add (K.add (K.smul (Cx.ofScalar x) (f x))
        (K.smul (Cx.ofScalar (y - x)) (K.add (f x) (K.smul (Cx.ofScalar x) (f' x))))) e ∧
      (K.inner e e).re ≤ M * (((y - x) * (y - x)) * ((y - x) * (y - x))) := by
  have two : (0 : α) ≤ 2 := le_of_lt two_pos
  obtain ⟨M, M0, even⟩ := wave.even L L0; obtain ⟨B, bounded⟩ := wave.bounded L L0
  have B0 : 0 ≤ B := le_trans (K.inner_nonneg _) (bounded L (stretch L0) (le_refl L)).1
  refine ⟨2 * B + 2 * (L * L * M), add_nonneg (mul_nonneg two B0) (mul_nonneg two (mul_nonneg (mul_self_nonneg L) M0)),
    fun x y lx xy yl => ?_⟩
  obtain ⟨e, step, small⟩ := even x y lx xy yl
  refine ⟨K.add (K.smul (Cx.ofScalar ((y - x) * (y - x))) (f' x)) (K.smul (Cx.ofScalar y) e), ?_, ?_⟩
  · have a : K.smul (Cx.ofScalar y) (f x) = K.add (K.smul (Cx.ofScalar x) (f x)) (K.smul (Cx.ofScalar (y - x)) (f x)) := by
      rw [← rules.add_smul, ← Cx.ofScalar_add, show x + (y - x) = y by constructive_ring]
    have b : K.smul (Cx.ofScalar y) (K.smul (Cx.ofScalar (y - x)) (f' x)) = K.add (K.smul (Cx.ofScalar (y - x)) (K.smul (Cx.ofScalar x) (f' x)))
        (K.smul (Cx.ofScalar ((y - x) * (y - x))) (f' x)) := by
      rw [rules.smul_smul, rules.smul_smul, ← rules.add_smul, ← Cx.ofScalar_mul, ← Cx.ofScalar_mul, ← Cx.ofScalar_add,
        show (y - x) * x + (y - x) * (y - x) = y * (y - x) by constructive_ring]
    rw [step, rules.smul_add, rules.smul_add, rules.smul_add, a, b]
    simp only [rules.add_assoc]
  · have k := size_add_le K (K.smul (Cx.ofScalar ((y - x) * (y - x))) (f' x)) (K.smul (Cx.ofScalar y) e)
    rw [size_scaled, size_scaled] at k
    have hh := mul_self_nonneg ((y - x) * (y - x))
    have slope := mul_nonneg hh (le_iff_sub_nonneg.mp (bounded x lx (le_trans xy yl)).2)
    have far := mul_nonneg (le_iff_sub_nonneg.mp (mul_self_le_of_within yl (le_trans lx xy))) (mul_nonneg M0 hh)
    have rest := mul_nonneg (mul_self_nonneg y) (le_iff_sub_nonneg.mp small)
    refine le_trans k ?_
    generalize (K.inner e e).re = z at *; generalize (K.inner (f' x) (f' x)).re = r at *; generalize (y - x) * (y - x) = h at *
    exact le_of_eq_add (c := 2 * (h * h * (B - r)) + 2 * ((L * L - y * y) * (M * (h * h)) + y * y * (M * (h * h) - z))) (by constructive_ring)
      (add_nonneg (mul_nonneg two slope) (mul_nonneg two (add_nonneg far rest)))

/-- **Place and momentum, in the two orders, differ by i**: inside an overlap with any state u, x·(pf) − p·(xf) is i·f, with p = −i times the
slope and f + x·f′ the slope of x·f. Familiar name: the canonical commutation rule, with ħ = 1. -/
theorem canonical (K : InnerProduct α V) (u : V) (f f' : α → V) (x : α) :
    K.inner u (K.smul (Cx.ofScalar x) (K.smul (-Cx.I) (f' x)))
      - K.inner u (K.smul (-Cx.I) (K.add (f x) (K.smul (Cx.ofScalar x) (f' x)))) = Cx.I * K.inner u (f x) := by
  rw [K.inner_smul, K.inner_smul, K.inner_smul, K.inner_add, K.inner_smul]; constructive_ring

/-! ## Squeezing a wave -/

/-- A wave squeezed by m along the line and c times as high: x ↦ c·f(m·x). Its slope is the slope of f squeezed alike, c·m times as high. -/
def squeeze (K : InnerProduct α V) (c m : α) (f : α → V) (x : α) : V := K.smul (Cx.ofScalar c) (f (m * x))

theorem size_squeezed (K : InnerProduct α V) (c m : α) (f : α → V) (x : α) :
    (K.inner (squeeze K c m f x) (squeeze K c m f x)).re = c * c * (K.inner (f (m * x)) (f (m * x))).re := size_scaled K c _

/-- **A squeezed smooth wave is smooth and dies away.** -/
theorem SmoothWave.squeezed (rules : K.VectorRules) {f f' : α → V} (wave : SmoothWave K f f') {m : α} (hm : 0 < m) (c : α) :
    SmoothWave K (squeeze K c m f) (squeeze K (c * m) m f') := by
  have cc := mul_self_nonneg c; have cm := mul_self_nonneg (c * m)
  have mL : ∀ {L : α}, 0 ≤ L → 0 ≤ m * L := fun h => mul_nonneg (le_of_lt hm) h
  have left : ∀ {L x : α}, -L ≤ x → -(m * L) ≤ m * x := fun {L x} h => by
    have k := (mul_le_mul_left hm).mpr h
    rwa [show m * -L = -(m * L) by constructive_ring] at k
  refine ⟨fun L L0 => ?_, fun L L0 => ?_, fun ε hε => ?_⟩
  · obtain ⟨M, M0, even⟩ := wave.even (m * L) (mL L0)
    refine ⟨c * c * (M * (m * m * (m * m))), mul_nonneg cc (mul_nonneg M0 (mul_self_nonneg (m * m))), fun x y lx xy yl => ?_⟩
    obtain ⟨e, step, small⟩ := even (m * x) (m * y) (left lx) ((mul_le_mul_left hm).mpr xy) ((mul_le_mul_left hm).mpr yl)
    refine ⟨K.smul (Cx.ofScalar c) e, ?_, ?_⟩
    · show K.smul (Cx.ofScalar c) (f (m * y)) = K.add (K.add (K.smul (Cx.ofScalar c) (f (m * x)))
        (K.smul (Cx.ofScalar (y - x)) (K.smul (Cx.ofScalar (c * m)) (f' (m * x))))) (K.smul (Cx.ofScalar c) e)
      rw [step, rules.smul_add, rules.smul_add, rules.smul_smul, rules.smul_smul, ← Cx.ofScalar_mul, ← Cx.ofScalar_mul,
        show c * (m * y - m * x) = (y - x) * (c * m) by constructive_ring]
    · rw [size_scaled]
      exact le_of_eq_add (c := c * c * (M * ((m * y - m * x) * (m * y - m * x) * ((m * y - m * x) * (m * y - m * x))) - (K.inner e e).re))
        (by constructive_ring) (mul_nonneg cc (le_iff_sub_nonneg.mp small))
  · obtain ⟨B, b⟩ := wave.bounded (m * L) (mL L0)
    have B0 : 0 ≤ B := le_trans (K.inner_nonneg _) (b (m * L) (stretch (mL L0)) (le_refl _)).1
    refine ⟨c * c * B + c * m * (c * m) * B, fun x lo hi => ?_⟩
    obtain ⟨b1, b2⟩ := b (m * x) (left lo) ((mul_le_mul_left hm).mpr hi)
    rw [size_squeezed, size_squeezed]
    exact ⟨le_of_eq_add (c := c * c * (B - (K.inner (f (m * x)) (f (m * x))).re) + c * m * (c * m) * B) (by constructive_ring)
        (add_nonneg (mul_nonneg cc (le_iff_sub_nonneg.mp b1)) (mul_nonneg cm B0)),
      le_of_eq_add (c := c * m * (c * m) * (B - (K.inner (f' (m * x)) (f' (m * x))).re) + c * c * B) (by constructive_ring)
        (add_nonneg (mul_nonneg cm (le_iff_sub_nonneg.mp b2)) (mul_nonneg cc B0))⟩
  · obtain ⟨w, hw, e⟩ : ∃ w, 0 < w ∧ m * w = 1 := ⟨recip _ hm, recip_pos _ hm, mul_recip _ hm⟩
    have cw := mul_nonneg cc (le_of_lt hw)
    obtain ⟨η, hη, fits⟩ := exists_share hε cw
    obtain ⟨L₀, L0, k⟩ := wave.fades η hη
    refine ⟨w * L₀, mul_nonneg (le_of_lt hw) L0, fun L hL => ?_⟩
    have far := (mul_le_mul_left hm).mpr hL
    rw [show m * (w * L₀) = m * w * L₀ by constructive_ring, e, show 1 * L₀ = L₀ by constructive_ring] at far
    obtain ⟨a, b⟩ := k (m * L) far
    have back : ∀ {z : α}, m * L * z ≤ η → L * (c * c * z) ≤ ε := fun {z} h => by
      refine le_trans ?_ fits
      refine le_of_eq_add (c := c * c * w * (η - m * L * z)) ?_ (mul_nonneg cw (le_iff_sub_nonneg.mp h))
      calc c * c * w * η = m * w * (L * (c * c * z)) + c * c * w * (η - m * L * z) := by constructive_ring
        _ = L * (c * c * z) + c * c * w * (η - m * L * z) := by rw [e]; constructive_ring
    rw [size_squeezed, size_squeezed, show m * -L = -(m * L) by constructive_ring]
    exact ⟨back a, back b⟩

/-- **What squeezing does to the three areas**, with w = 1/m: the size is c²·w times the old one, the squared spread in place, about w·p,
c²·w³ times, and the squared spread in momentum, about m·q, c²·m times (written m²·w). With c² = m the size stays, and the spreads trade w² for
m². -/
theorem squeezed_areas (K : InnerProduct α V) {f f' : α → V} {p q N U W : α}
    (size : LineArea (fun x => (K.inner (f x) (f x)).re) N)
    (inPlace : LineArea (fun x => (K.inner (offPlace K p f x) (offPlace K p f x)).re) U)
    (inMomentum : LineArea (fun x => (K.inner (offMomentum K q f f' x) (offMomentum K q f f' x)).re) W)
    {m w : α} (hm : 0 < m) (hw : 0 < w) (e : m * w = 1) (c : α) :
    LineArea (fun x => (K.inner (squeeze K c m f x) (squeeze K c m f x)).re) (c * c * (w * N)) ∧
    LineArea (fun x => (K.inner (offPlace K (w * p) (squeeze K c m f) x) (offPlace K (w * p) (squeeze K c m f) x)).re)
      (c * c * (w * w * (w * U))) ∧
    LineArea (fun x => (K.inner (offMomentum K (m * q) (squeeze K c m f) (squeeze K (c * m) m f') x)
      (offMomentum K (m * q) (squeeze K c m f) (squeeze K (c * m) m f') x)).re) (c * c * (m * m * (w * W))) := by
  refine ⟨((size.squeezed hm hw e).scaled (c * c)).congr fun x => (size_squeezed K c m f x).symm,
    (((inPlace.squeezed hm hw e).scaled (w * w)).scaled (c * c)).congr fun x => ?_,
    (((inMomentum.squeezed hm hw e).scaled (m * m)).scaled (c * c)).congr fun x => ?_⟩
  · show c * c * (w * w * (K.inner (offPlace K p f (m * x)) (offPlace K p f (m * x))).re) = _
    rw [size_offPlace, size_offPlace, size_squeezed]
    generalize (K.inner (f (m * x)) (f (m * x))).re = n
    calc c * c * (w * w * ((m * x - p) * (m * x - p) * n)) = (m * w * x - w * p) * (m * w * x - w * p) * (c * c * n) := by constructive_ring
      _ = (x - w * p) * (x - w * p) * (c * c * n) := by rw [e]; constructive_ring
  · show c * c * (m * m * (K.inner (offMomentum K q f f' (m * x)) (offMomentum K q f f' (m * x))).re) = _
    rw [size_offMomentum, size_offMomentum, size_squeezed, size_squeezed,
      show (K.inner (squeeze K (c * m) m f' x) (squeeze K c m f x)).im = c * m * c * (K.inner (f' (m * x)) (f (m * x))).im from
        inner_scaled K _ _ _ _]
    constructive_ring

end RealityCheck.WaveUncertainty
