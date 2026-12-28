import RealityCheck.Area

/-!
# Tame curves, and the rules for their slopes

A curve F with slope f is tame on a stretch when its slope is even there (`Area.EvenSlope`: the miss of a step is at most M times the
step's square) and both F and f are bounded, with one number M for all of it (`TameOn`). It is tame when it is so on every stretch from
−L to L (`Tame`).

Tame curves add, scale and multiply, and times the place they stay tame, each with the slope the usual rules give (`Tame.add`,
`Tame.scaled`, `Tame.times_place`, `TameOn.mul`). A curve that keeps a steady rate evenly is tame by itself (`tame_of_rate`), and two
curves with the same rate keep their ratio (`ratio_of_same_rate`). And a tame
curve that ends as high as it starts, far out both ways, has its area over the line at a glance (`Tame.line_area`).

Known mathematics (the rules of slopes; the even slope is close to Bishop's, *Foundations of Constructive Analysis*, 1967, who asks no
square). On any numbers a theory can bring; core Lean only, no choice.
-/

namespace RealityCheck.TameCurve

open Lean.Grind Constructive ConstructiveOrderedField Slope Area

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

/-- **A curve F tame from a to b, with slope f**: its slope is even there and both are bounded, with one number M for all three. -/
abbrev TameOn (F f : α → α) (a b : α) : Prop := ∃ M, 0 ≤ M ∧ EvenSlope F f a b M ∧
  ∀ x, a ≤ x → x ≤ b → Within (F x) 0 M ∧ Within (f x) 0 M

/-- **A tame curve**: tame on every stretch from −L to L. -/
abbrev Tame (F f : α → α) : Prop := ∀ L, 0 ≤ L → TameOn F f (-L) L

theorem TameOn.narrower {F f : α → α} {a b a' b' : α} (t : TameOn F f a b) (ha : a ≤ a') (hb : b' ≤ b) : TameOn F f a' b' := by
  obtain ⟨M, M0, even, near⟩ := t
  exact ⟨M, M0, fun x y ax xy yb => even x y (le_trans ha ax) xy (le_trans yb hb),
    fun x ax xb => near x (le_trans ha ax) (le_trans xb hb)⟩

/-- A tame curve is tame on any stretch. -/
theorem Tame.on {F f : α → α} (t : Tame F f) (a b : α) : TameOn F f a b := by
  have na := add_nonneg (mul_self_nonneg a) (le_of_lt (zero_lt_one (α := α)))
  have nb := add_nonneg (mul_self_nonneg b) (le_of_lt (zero_lt_one (α := α)))
  refine (t (a * a + 1 + (b * b + 1)) (add_nonneg na nb)).narrower ?_ ?_
  · exact le_trans (le_of_eq_add (c := b * b + 1) (by constructive_ring) nb) (size_below a).2
  · exact le_trans (size_below b).1 (le_of_eq_add (c := a * a + 1) (by constructive_ring) na)

theorem within_zero_iff {y M : α} : Within y 0 M ↔ y ≤ M ∧ -M ≤ y := by
  constructor
  · rintro ⟨a, b⟩
    exact ⟨le_trans a (le_of_eq (by constructive_ring)),
      le_of_eq_add (c := y + M - 0) (by constructive_ring) (le_iff_sub_nonneg.mp b)⟩
  · rintro ⟨a, b⟩
    exact ⟨le_trans a (le_of_eq (by constructive_ring)),
      le_of_eq_add (c := y - -M) (by constructive_ring) (le_iff_sub_nonneg.mp b)⟩

theorem Tame.congr {F F' f f' : α → α} (t : Tame F f) (e : ∀ x, F x = F' x) (e' : ∀ x, f x = f' x) : Tame F' f' := by
  have a : F = F' := funext e
  have b : f = f' := funext e'
  rw [← a, ← b]; exact t

theorem Tame.add {F f G g : α → α} (s : Tame F f) (t : Tame G g) : Tame (fun x => F x + G x) (fun x => f x + g x) := by
  intro L L0
  obtain ⟨M, M0, even, near⟩ := s L L0; obtain ⟨M', M0', even', near'⟩ := t L L0
  refine ⟨M + M', add_nonneg M0 M0', fun x y lx xy yl => ?_, fun x lo hi => ?_⟩
  · have k := (even x y lx xy yl).add (even' x y lx xy yl)
    rw [show F x + (y - x) * f x + (G x + (y - x) * g x) = F x + G x + (y - x) * (f x + g x) by constructive_ring,
      show M * ((y - x) * (y - x)) + M' * ((y - x) * (y - x)) = (M + M') * ((y - x) * (y - x)) by constructive_ring] at k
    exact k
  · have k := (near x lo hi).1.add (near' x lo hi).1; have k' := (near x lo hi).2.add (near' x lo hi).2
    rw [show (0 : α) + 0 = 0 by constructive_ring] at k k'
    exact ⟨k, k'⟩

theorem Tame.scaled {F f : α → α} (s : Tame F f) (m : α) : Tame (fun x => m * F x) (fun x => m * f x) := by
  intro L L0
  obtain ⟨M, M0, even, near⟩ := s L L0
  refine ⟨(m * m + 1) * M, mul_nonneg (add_nonneg (mul_self_nonneg m) (le_of_lt zero_lt_one)) M0, fun x y lx xy yl => ?_,
    fun x lo hi => ?_⟩
  · have k := (even x y lx xy yl).scaled m
    rw [show m * (F x + (y - x) * f x) = m * F x + (y - x) * (m * f x) by constructive_ring,
      show (m * m + 1) * (M * ((y - x) * (y - x))) = (m * m + 1) * M * ((y - x) * (y - x)) by constructive_ring] at k
    exact k
  · have k := (near x lo hi).1.scaled m; have k' := (near x lo hi).2.scaled m
    rw [show m * (0 : α) = 0 by constructive_ring] at k k'
    exact ⟨k, k'⟩

/-- Multiplying by the place keeps a curve tame, with slope F + x·f. -/
theorem Tame.times_place {F f : α → α} (s : Tame F f) : Tame (fun x => x * F x) (fun x => F x + x * f x) := by
  intro L L0
  obtain ⟨M, M0, even, near⟩ := s L L0
  have LM := mul_nonneg L0 M0
  refine ⟨L * M + M, add_nonneg LM M0, fun x y lx xy yl => ?_, fun x lo hi => ?_⟩
  · have k : Within ((y - 0) * F y) ((x - 0) * F x + (y - x) * (F x + (x - 0) * f x)) ((L * M + M) * ((y - x) * (y - x))) :=
      even.times_place (p := 0) (fun z lo hi => within_zero_iff.mp (near z lo hi).2)
        (fun z lo hi => by rw [show z - 0 = z by constructive_ring]; exact ⟨hi, lo⟩) x y lx xy yl
    rw [show (y - 0) * F y = y * F y by constructive_ring,
      show (x - 0) * F x + (y - x) * (F x + (x - 0) * f x) = x * F x + (y - x) * (F x + x * f x) by constructive_ring] at k
    exact k
  · have a := (near x lo hi).1.times hi lo; have b := (near x lo hi).2.times hi lo
    have k := b.add (near x lo hi).1
    rw [show x * (0 : α) = 0 by constructive_ring] at a
    rw [show x * f x + F x = F x + x * f x by constructive_ring, show x * (0 : α) + 0 = 0 by constructive_ring] at k
    exact ⟨a.wider (le_of_eq_add rfl M0), k⟩

theorem tame_one : Tame (fun _ : α => 1) (fun _ => 0) := by
  intro L _
  have o := le_of_lt (zero_lt_one (α := α))
  refine ⟨1, o, fun x y _ _ _ => Within.of_eq (show (1 : α) = 1 + (y - x) * 0 by constructive_ring)
    (mul_nonneg o (mul_self_nonneg _)), fun x _ _ => ⟨?_, ?_⟩⟩
  · exact within_zero_iff.mpr ⟨le_refl 1, show -(1 : α) ≤ 1 from le_of_eq_add (c := 1 + 1) (by constructive_ring) (add_nonneg o o)⟩
  · exact Within.of_eq rfl o

/-- **What has the same height far out both ways has its area at a glance**: if F(L) − F(−L) = A for every L from 1 on, the area under
its slope over the whole line is A. -/
theorem Tame.line_area {F f : α → α} {A : α} (t : Tame F f) (ends : ∀ L, 1 ≤ L → F L - F (-L) = A) : LineArea f A :=
  ⟨fun L => F L - F (-L), fun L L0 => by obtain ⟨M, M0, even, _⟩ := t L L0; exact area_of_rise (stretch L0) M0 even,
    fun ε hε => ⟨1, le_of_lt zero_lt_one, fun L hL => Within.of_eq (ends L hL) (le_of_lt hε)⟩⟩

/-- **Products**: F·G has slope f·G + F·g. Familiar name: the product rule. -/
theorem TameOn.mul {F f G g : α → α} {a b : α} (hab : a ≤ b) (s : TameOn F f a b) (t : TameOn G g a b) :
    TameOn (fun x => F x * G x) (fun x => f x * G x + F x * g x) a b := by
  obtain ⟨M, M0, even, near⟩ := s; obtain ⟨M', M0', even', near'⟩ := t
  obtain ⟨W, eW⟩ : ∃ W, W = b - a := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [eW]; exact le_iff_sub_nonneg.mp hab
  obtain ⟨P, eP⟩ : ∃ P, P = M + W * M := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [eP]; exact add_nonneg M0 (mul_nonneg W0 M0)
  have m := mul_nonneg M0' M0
  have p := mul_nonneg P0 M0'
  refine ⟨M' * M + P * M' + M' * M + (M' * M + M' * M), add_nonneg (add_nonneg (add_nonneg m p) m) (add_nonneg m m),
    fun x y ax xy yb => ?_, fun x ax xb => ?_⟩
  · have h0 := le_iff_sub_nonneg.mp xy
    have hW : y - x ≤ W := by
      rw [eW]
      exact le_of_eq_add (c := (b - y) + (x - a)) (by constructive_ring)
        (add_nonneg (le_iff_sub_nonneg.mp yb) (le_iff_sub_nonneg.mp ax))
    have hW' : -W ≤ y - x := le_of_eq_add (c := y - x + W) (by constructive_ring) (add_nonneg h0 W0)
    have xb := le_trans xy yb; have ay := le_trans ax xy
    have e1 := even x y ax xy yb; have e2 := even' x y ax xy yb
    have Gy := within_zero_iff.mp (near' y ay yb).1
    have straight : Within (F x + (y - x) * f x) 0 P := by
      have k := (near x ax xb).1.add ((near x ax xb).2.times hW hW')
      rw [show (0 : α) + (y - x) * 0 = 0 by constructive_ring, ← eP] at k
      exact k
    have A := within_zero_iff.mp straight
    have fx := within_zero_iff.mp (near x ax xb).2
    have both := (near' x ax xb).2.times fx.1 fx.2
    have hh := mul_self_nonneg (y - x)
    show Within (F y * G y) (F x * G x + (y - x) * (f x * G x + F x * g x)) _
    have k1 := e1.times Gy.1 Gy.2
    have k2 := e2.times A.1 A.2
    -- the two slopes together, over the step's square
    have k3 := both.times (m := (y - x) * (y - x)) (P := (y - x) * (y - x)) (le_refl _)
      (le_of_eq_add (c := (y - x) * (y - x) + (y - x) * (y - x)) (by constructive_ring) (add_nonneg hh hh))
    generalize F y = u at *; generalize G y = v at *; generalize F x = p at *; generalize G x = q at *
    generalize f x = r at *; generalize g x = s at *
    have k3 : Within ((y - x) * (y - x) * (r * s)) 0 ((y - x) * (y - x) * (M * M')) := by
      rw [show (y - x) * (y - x) * (r * (0 : α)) = 0 by constructive_ring] at k3; exact k3
    have k4 : Within ((p + (y - x) * r) * (q + (y - x) * s)) (p * q + (y - x) * (r * q + p * s)) ((y - x) * (y - x) * (M * M')) := by
      obtain ⟨c, d⟩ := within_zero_iff.mp k3
      exact ⟨le_of_eq_add (c := (y - x) * (y - x) * (M * M') - (y - x) * (y - x) * (r * s)) (by constructive_ring)
          (le_iff_sub_nonneg.mp c),
        le_of_eq_add (c := (y - x) * (y - x) * (r * s) - -((y - x) * (y - x) * (M * M'))) (by constructive_ring)
          (le_iff_sub_nonneg.mp d)⟩
    rw [show v * u = u * v by constructive_ring, show v * (p + (y - x) * r) = (p + (y - x) * r) * v by constructive_ring] at k1
    refine ((k1.trans k2).trans k4).wider (le_of_eq_add (c := (M' * M + M' * M) * ((y - x) * (y - x))) (by constructive_ring) ?_)
    exact mul_nonneg (add_nonneg m m) hh
  · have a1 := within_zero_iff.mp (near' x ax xb).1; have a2 := within_zero_iff.mp (near x ax xb).1
    have k := (near x ax xb).1.times a1.1 a1.2
    have k1 := (near x ax xb).2.times a1.1 a1.2
    have k2 := (near' x ax xb).2.times a2.1 a2.2
    rw [show G x * (0 : α) = 0 by constructive_ring] at k k1
    rw [show F x * (0 : α) = 0 by constructive_ring] at k2
    have k3 := k1.add k2
    rw [show (0 : α) + 0 = 0 by constructive_ring, show G x * f x + F x * g x = f x * G x + F x * g x by constructive_ring] at k3
    rw [show G x * F x = F x * G x by constructive_ring] at k
    refine ⟨k.wider ?_, k3.wider ?_⟩
    · exact le_of_eq_add (c := P * M' + M' * M + (M' * M + M' * M)) (by constructive_ring) (add_nonneg (add_nonneg p m) (add_nonneg m m))
    · exact le_of_eq_add (c := P * M' + M' * M + M' * M) (by constructive_ring) (add_nonneg (add_nonneg p m) m)

/-- **A curve that keeps a rate k evenly from a to b is bounded there**: one step from a reaches every place. -/
theorem tame_of_rate {F : α → α} {k a b M : α} (hab : a ≤ b) (M0 : 0 ≤ M) (even : EvenSlope F (fun x => k * F x) a b M) :
    TameOn F (fun x => k * F x) a b := by
  obtain ⟨W, eW⟩ : ∃ W, W = b - a := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [eW]; exact le_iff_sub_nonneg.mp hab
  have o := le_of_lt (zero_lt_one (α := α))
  have n1 := add_nonneg (mul_self_nonneg (F a)) o
  have n2 := mul_nonneg W0 (add_nonneg (mul_self_nonneg (k * F a)) o)
  have n3 := mul_nonneg M0 (mul_nonneg W0 W0)
  obtain ⟨B, eB⟩ : ∃ B, B = M * (W * W) + (F a * F a + 1 + W * (k * F a * (k * F a) + 1)) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [eB]; exact add_nonneg n3 (add_nonneg n1 n2)
  have K0 := add_nonneg (mul_self_nonneg k) o
  have KB := mul_nonneg K0 B0
  have near : ∀ x, a ≤ x → x ≤ b → Within (F x) 0 B := fun x ax xb => by
    have h0 := le_iff_sub_nonneg.mp ax
    have hW : x - a ≤ W := by
      rw [eW]; exact le_of_eq_add (c := b - x) (by constructive_ring) (le_iff_sub_nonneg.mp xb)
    have hW' : -W ≤ x - a := le_of_eq_add (c := x - a + W) (by constructive_ring) (add_nonneg h0 W0)
    have step : Within (F x) (F a + (x - a) * (k * F a)) (M * ((x - a) * (x - a))) := even a x (le_refl a) ax xb
    have start : Within (F a) 0 (F a * F a + 1) := within_zero_iff.mpr (size_below _)
    have slope : Within (k * F a) 0 (k * F a * (k * F a) + 1) := within_zero_iff.mpr (size_below _)
    have line := start.add (slope.times hW hW')
    rw [show (0 : α) + (x - a) * 0 = 0 by constructive_ring] at line
    have sq := mul_nonneg M0 (le_iff_sub_nonneg.mp (mul_self_le_of_within hW hW'))
    refine (step.trans line).wider ?_
    rw [eB]
    exact le_of_eq_add (c := M * (W * W - (x - a) * (x - a))) (by constructive_ring) sq
  refine ⟨M + (B + (k * k + 1) * B), add_nonneg M0 (add_nonneg B0 KB), fun x y ax xy yb => (even x y ax xy yb).wider ?_, fun x ax xb => ?_⟩
  · exact le_of_eq_add (c := (B + (k * k + 1) * B) * ((y - x) * (y - x))) (by constructive_ring)
      (mul_nonneg (add_nonneg B0 KB) (mul_self_nonneg _))
  · have b := near x ax xb
    have kb := b.scaled k
    rw [show k * (0 : α) = 0 by constructive_ring] at kb
    exact ⟨b.wider (le_of_eq_add (c := M + (k * k + 1) * B) (by constructive_ring) (add_nonneg M0 KB)),
      kb.wider (le_of_eq_add (c := M + B) (by constructive_ring) (add_nonneg M0 B0))⟩

/-- **Run backwards, a curve with rate k has rate −k**: F(a + b − x), which goes from b back to a. -/
theorem _root_.RealityCheck.Area.EvenSlope.reversed_rate {F : α → α} {k a b M : α} (hab : a ≤ b) (M0 : 0 ≤ M)
    (even : EvenSlope F (fun x => k * F x) a b M) :
    ∃ M', 0 ≤ M' ∧ EvenSlope (fun x => F (a + b - x)) (fun x => -k * F (a + b - x)) a b M' := by
  obtain ⟨B, B0, _, near⟩ := tame_of_rate hab M0 even
  obtain ⟨W, eW⟩ : ∃ W, W = b - a := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [eW]; exact le_iff_sub_nonneg.mp hab
  have o := le_of_lt (zero_lt_one (α := α))
  obtain ⟨C, eC⟩ : ∃ C, C = (k * k + 1) * W := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [eC]; exact mul_nonneg (add_nonneg (mul_self_nonneg k) o) W0
  refine ⟨(C + 1) * M + k * k * B, add_nonneg (mul_nonneg (add_nonneg C0 o) M0) (mul_nonneg (mul_self_nonneg k) B0),
    fun x y ax xy yb => ?_⟩
  have h0 := le_iff_sub_nonneg.mp xy; have hx := le_iff_sub_nonneg.mp ax; have hy := le_iff_sub_nonneg.mp yb
  have low : a ≤ a + b - y := le_of_eq_add (c := b - y) (by constructive_ring) hy
  have mid : a + b - y ≤ a + b - x := le_of_eq_add (c := y - x) (by constructive_ring) h0
  have top : a + b - x ≤ b := le_of_eq_add (c := x - a) (by constructive_ring) hx
  -- the step seen the right way round
  have e : Within (F (a + b - x)) (F (a + b - y) + (a + b - x - (a + b - y)) * (k * F (a + b - y)))
      (M * ((a + b - x - (a + b - y)) * (a + b - x - (a + b - y)))) := even (a + b - y) (a + b - x) low mid top
  rw [show a + b - x - (a + b - y) = y - x by constructive_ring] at e
  have small := within_zero_iff.mp (near (a + b - y) low (le_trans mid top)).1
  -- k times the step is between −C and C
  have step : Within (y - x) 0 W := within_zero_iff.mpr
    ⟨by rw [eW]; exact le_of_eq_add (c := (b - y) + (x - a)) (by constructive_ring) (add_nonneg hy hx),
      le_of_eq_add (c := y - x + W) (by constructive_ring) (add_nonneg h0 W0)⟩
  have turn := step.scaled k
  rw [show k * (0 : α) = 0 by constructive_ring, ← eC] at turn
  have turn := within_zero_iff.mp turn
  have t := e.times (m := k * (y - x) - 1) (P := C + 1)
    (le_of_eq_add (c := (C - k * (y - x)) + (1 + 1)) (by constructive_ring)
      (add_nonneg (le_iff_sub_nonneg.mp turn.1) (add_nonneg o o)))
    (le_of_eq_add (c := k * (y - x) - -C) (by constructive_ring) (le_iff_sub_nonneg.mp turn.2))
  show Within (F (a + b - y)) (F (a + b - x) + (y - x) * (-k * F (a + b - x))) _
  generalize F (a + b - y) = v at *; generalize F (a + b - x) = u at *
  obtain ⟨g1, g2⟩ := t.gaps
  have kk := mul_nonneg (mul_self_nonneg (y - x)) (mul_self_nonneg k)
  have p1 := mul_nonneg kk (le_iff_sub_nonneg.mp small.1)
  have p2 := mul_nonneg kk (le_iff_sub_nonneg.mp small.2)
  constructor
  · exact le_of_eq_add (by constructive_ring) (add_nonneg g1 p1)
  · exact le_of_eq_add (by constructive_ring) (add_nonneg g2 p2)

/-- **Two curves with the same rate keep their ratio**, whatever the sign of the rate: S(b)·T(a) = S(a)·T(b). The picture: run S forwards
and T backwards at once. What one gains the other loses, so the product S(x)·T(a + b − x) is level, and its two ends are the two sides.
On numbers with a whole number above each. -/
theorem ratio_of_same_rate (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {S T : α → α} {k a b M M' : α} (hab : a ≤ b) (hM : 0 ≤ M)
    (hM' : 0 ≤ M') (hS : EvenSlope S (fun x => k * S x) a b M) (hT : EvenSlope T (fun x => k * T x) a b M') :
    S b * T a = S a * T b := by
  obtain ⟨N, N0, back⟩ := hT.reversed_rate hab hM'
  obtain ⟨P, P0, flat, _⟩ := (tame_of_rate hab hM hS).mul hab (tame_of_rate hab N0 back)
  have none : (fun x => k * S x * T (a + b - x) + S x * (-k * T (a + b - x))) = fun _ => (0 : α) := funext fun x => by
    show k * S x * T (a + b - x) + S x * (-k * T (a + b - x)) = 0; constructive_ring
  have ends : S b * T (a + b - b) = S a * T (a + b - a) :=
    level_of_no_slope above (F := fun x => S x * T (a + b - x)) hab P0 (by rw [← none]; exact flat)
  rw [show a + b - b = a by constructive_ring, show a + b - a = b by constructive_ring] at ends
  exact ends

end RealityCheck.TameCurve
