import RealityCheck.WaveRules
import RealityCheck.BumpWave

/-!
# A wave as narrow as you like, without choice

For any spread you name there is a smooth wave of size 1 whose squared spread in place is below it, as soon as the values the wave can take hold
one whose size is above 0: a plain amplitude, a spin (`narrow`). The picture: take the bump wave and press it together (`SmoothWave.squeezed`), then make it higher until its
size is 1 again. Pressed by m, its squared spread in place is w²/11 with w = 1/m.

So the uncertainty bound is a trade, not two fixed spreads: by `squeezed_areas` the pressed wave's squared spread in momentum grows as m².

And a short stretch means a small spread for every wave, not only this one: if nothing of it is farther than r from p, its squared spread about p
is at most r² times its size (`short_spread`). About its own average the spread is smaller still (`own_average_least`).

A wave of amplitudes times one fixed value (`along`) is a smooth wave of such values (`SmoothWave.along`), with its areas times the value's
size (`along_areas`).

Known mathematics and physics. The rules hold on any numbers a theory can bring; `narrow` is on the constructive reals, where the height takes a
square root. Core Lean only, no choice.
-/

namespace RealityCheck.NarrowWave

open Lean.Grind Constructive ConstructiveOrderedField Slope Area WaveUncertainty BumpWave

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

/-! ## A wave of amplitudes along one value -/

theorem amplitude_rules : (amplitude (α := α)).VectorRules where
  add_comm s t := by show s + t = t + s; constructive_ring
  add_assoc s t u := by show s + t + u = s + (t + u); constructive_ring
  smul_add a s t := by show a * (s + t) = a * s + a * t; constructive_ring
  add_smul a b s := by show (a + b) * s = a * s + b * s; constructive_ring
  smul_smul a b s := by show a * (b * s) = a * b * s; constructive_ring

theorem size_amplitude (z : Cx α) : ((amplitude (α := α)).inner z z).re = Cx.normSq z := by
  show z.re * z.re - -z.im * z.im = z.re * z.re + z.im * z.im
  constructive_ring

variable {V : Type} (K : InnerProduct α V)

/-- The wave with amplitude g(x) times one fixed value s at every place: a spin that is the same everywhere, say. -/
def along (g : α → Cx α) (s : V) (x : α) : V := K.smul (g x) s

/-- Its size is the amplitude's times the value's. -/
theorem size_along (g : α → Cx α) (s : V) (x : α) :
    (K.inner (along K g s x) (along K g s x)).re = (K.inner s s).re * ((amplitude (α := α)).inner (g x) (g x)).re := by
  rw [size_amplitude, show along K g s x = K.smul (g x) s from rfl, size_smul]; constructive_ring

/-- **A smooth wave of amplitudes times one value is a smooth wave.** -/
theorem _root_.RealityCheck.WaveUncertainty.SmoothWave.along (rules : K.VectorRules) {g g' : α → Cx α} (wave : SmoothWave amplitude g g')
    (s : V) : SmoothWave K (NarrowWave.along K g s) (NarrowWave.along K g' s) := by
  have n0 := K.inner_nonneg s
  have up : ∀ {a b : α}, a ≤ b → (K.inner s s).re * a ≤ (K.inner s s).re * b := fun {a b} h =>
    le_of_eq_add (c := (K.inner s s).re * (b - a)) (by constructive_ring) (mul_nonneg n0 (le_iff_sub_nonneg.mp h))
  refine ⟨fun L L0 => ?_, fun L L0 => ?_, fun ε hε => ?_⟩
  · obtain ⟨M, M0, even⟩ := wave.even L L0
    refine ⟨(K.inner s s).re * M, mul_nonneg n0 M0, fun x y lx xy yl => ?_⟩
    obtain ⟨e, step, small⟩ := even x y lx xy yl
    have step : g y = g x + Cx.ofScalar (y - x) * g' x + e := step
    refine ⟨K.smul e s, ?_, ?_⟩
    · show K.smul (g y) s = K.add (K.add (K.smul (g x) s) (K.smul (Cx.ofScalar (y - x)) (K.smul (g' x) s))) (K.smul e s)
      rw [step, rules.add_smul, rules.add_smul, rules.smul_smul]
    · rw [size_smul, ← size_amplitude, show ((amplitude (α := α)).inner e e).re * (K.inner s s).re
        = (K.inner s s).re * ((amplitude (α := α)).inner e e).re by constructive_ring]
      exact le_trans (up small) (le_of_eq (by constructive_ring))
  · obtain ⟨B, b⟩ := wave.bounded L L0
    refine ⟨(K.inner s s).re * B, fun x lo hi => ?_⟩
    rw [size_along, size_along]; exact ⟨up (b x lo hi).1, up (b x lo hi).2⟩
  · obtain ⟨η, hη, fits⟩ := exists_share hε n0
    obtain ⟨L₀, L0, k⟩ := wave.fades η hη
    refine ⟨L₀, L0, fun L hL => ?_⟩
    have move : ∀ n z : α, L * (n * z) = n * (L * z) := fun n z => by constructive_ring
    rw [size_along, size_along, move, move]
    exact ⟨le_trans (up (k L hL).1) fits, le_trans (up (k L hL).2) fits⟩

/-- **Its areas are the amplitude's times the value's size**: size, squared spread in place and squared spread in momentum alike. -/
theorem along_areas {g g' : α → Cx α} {p q N U W : α}
    (size : LineArea (fun x => ((amplitude (α := α)).inner (g x) (g x)).re) N)
    (inPlace : LineArea (fun x => (amplitude.inner (offPlace amplitude p g x) (offPlace amplitude p g x)).re) U)
    (inMomentum : LineArea (fun x => (amplitude.inner (offMomentum amplitude q g g' x) (offMomentum amplitude q g g' x)).re) W) (s : V) :
    LineArea (fun x => (K.inner (along K g s x) (along K g s x)).re) ((K.inner s s).re * N) ∧
    LineArea (fun x => (K.inner (offPlace K p (along K g s) x) (offPlace K p (along K g s) x)).re) ((K.inner s s).re * U) ∧
    LineArea (fun x => (K.inner (offMomentum K q (along K g s) (along K g' s) x) (offMomentum K q (along K g s) (along K g' s) x)).re)
      ((K.inner s s).re * W) := by
  refine ⟨(size.scaled _).congr fun x => (size_along K g s x).symm, (inPlace.scaled _).congr fun x => ?_,
    (inMomentum.scaled _).congr fun x => ?_⟩
  · show (K.inner s s).re * (amplitude.inner (offPlace amplitude p g x) (offPlace amplitude p g x)).re = _
    rw [size_offPlace, size_offPlace, size_along]; constructive_ring
  · show (K.inner s s).re * (amplitude.inner (offMomentum amplitude q g g' x) (offMomentum amplitude q g g' x)).re = _
    rw [size_offMomentum, size_offMomentum, size_along, size_along]
    have i := K.self_im s
    have cross : (K.inner (along K g' s x) (along K g s x)).im = (K.inner s s).re * ((amplitude (α := α)).inner (g' x) (g x)).im := by
      show (K.inner (K.smul (g' x) s) (K.smul (g x) s)).im = (K.inner s s).re * (Cx.conj (g' x) * g x).im
      rw [K.inner_smul, K.smul_inner]
      generalize K.inner s s = z at *; generalize g' x = a; generalize g x = b
      show b.re * (a.re * z.im + -a.im * z.re) + b.im * (a.re * z.re - -a.im * z.im) = z.re * (a.re * b.im + -a.im * b.re)
      rw [i]; constructive_ring
    rw [cross]; constructive_ring

/-! ## A short stretch, a small spread -/

/-- **A wave with nothing farther than r from p has a squared spread about p of at most r² times its size.** -/
theorem short_spread (above : ∀ c : α, ∃ n : Nat, c ≤ (n : α)) {f : α → V} {p r N U : α} (r0 : 0 ≤ r)
    (out : ∀ x, r < x - p ∨ x - p < -r → (K.inner (f x) (f x)).re = 0) (size : LineArea (fun x => (K.inner (f x) (f x)).re) N)
    (inPlace : LineArea (fun x => (K.inner (offPlace K p f x) (offPlace K p f x)).re) U) : U ≤ r * r * N := by
  refine inPlace.le above (size.scaled (r * r)) fun x => ?_
  show (K.inner (offPlace K p f x) (offPlace K p f x)).re ≤ r * r * (K.inner (f x) (f x)).re
  rw [size_offPlace]
  have s0 := K.inner_nonneg (f x)
  refine le_iff_not_lt.mpr fun k => ?_
  -- were it larger the place would be out of reach, and there the wave is 0
  have gone : ¬(r < x - p ∨ x - p < -r) := fun far => by
    rw [out x far, show r * r * 0 = (x - p) * (x - p) * 0 by constructive_ring] at k
    exact ConstructiveOrderedField.lt_irrefl _ k
  have near : (x - p) * (x - p) ≤ r * r :=
    mul_self_le_of_within (le_iff_not_lt.mpr fun g => gone (.inl g)) (le_iff_not_lt.mpr fun g => gone (.inr g))
  refine le_iff_not_lt.mp ?_ k
  exact le_of_eq_add (c := (r * r - (x - p) * (x - p)) * (K.inner (f x) (f x)).re) (by constructive_ring)
    (mul_nonneg (le_iff_sub_nonneg.mp near) s0)

/-- **The average place is the centre of the least spread.** For a wave of size 1 with average place M, the squared spread about M is there, and it is
no more than the one about any other centre c. -/
theorem own_average_least (above : ∀ c : α, ∃ n : Nat, c ≤ (n : α)) {f : α → V} {M c U : α}
    (size : LineArea (fun x => (K.inner (f x) (f x)).re) 1)
    (mean : LineArea (fun x => (K.inner (K.smul (Cx.ofScalar x) (f x)) (f x)).re) M)
    (inPlace : LineArea (fun x => (K.inner (offPlace K c f x) (offPlace K c f x)).re) U) :
    ∃ W, LineArea (fun x => (K.inner (offPlace K M f x) (offPlace K M f x)).re) W ∧ W ≤ U := by
  -- (x − M)² is (x − c)² + 2(c − M)·x + M² − c²
  have k := (inPlace.add (mean.scaled (2 * (c - M)))).add (size.scaled (M * M - c * c))
  refine ⟨_, k.congr fun x => ?_, ?_⟩
  · show (K.inner (offPlace K c f x) (offPlace K c f x)).re + 2 * (c - M) * (K.inner (K.smul (Cx.ofScalar x) (f x)) (f x)).re
      + (M * M - c * c) * (K.inner (f x) (f x)).re = (K.inner (offPlace K M f x) (offPlace K M f x)).re
    rw [size_offPlace, size_offPlace, K.smul_inner]
    generalize K.inner (f x) (f x) = z
    show (x - c) * (x - c) * z.re + 2 * (c - M) * (x * z.re - -(0 : α) * z.im) + (M * M - c * c) * z.re = (x - M) * (x - M) * z.re
    constructive_ring
  · exact le_of_eq_add (c := (c - M) * (c - M)) (by constructive_ring) (mul_self_nonneg _)

/-! ## As narrow as you like -/

section Narrow
open ConstructiveReal
local notation "R" => ConstructiveReal

/-- The bump wave's average place is 0: x times its size is the slope of a curve that is 0 at both ends. -/
theorem wave_average : LineArea (fun x => x * (amplitude.inner (wave x) (wave x)).re) 0 := by
  have t := tame_power aboveZero_part 3
  have k := ((t.whole_area (A₀ := 0) (A₁ := 0)
    (fun x hx => by
      have z := (bump_far aboveZero_part hx).1
      constructor
      · show bump aboveZero x ^ (4 + 1) = 0
        rw [z, Semiring.pow_succ]; constructive_ring
      · show -(2 * (((3 : Nat) : R) + 2)) * (x * bump aboveZero x ^ (3 + 1)) = 0
        rw [z, Semiring.pow_succ]; constructive_ring)
    (fun x hx => by
      have z := bump_before aboveZero_part hx
      constructor
      · show bump aboveZero x ^ (4 + 1) = 0
        rw [z, Semiring.pow_succ]; constructive_ring
      · show -(2 * (((3 : Nat) : R) + 2)) * (x * bump aboveZero x ^ (3 + 1)) = 0
        rw [z, Semiring.pow_succ]; constructive_ring)).1).scaled (-ofFraction (1 / 10))
  rw [show -ofFraction (1 / 10) * ((0 : R) - 0) = 0 by constructive_ring] at k
  refine k.congr fun x => ?_
  have tenth : ofFraction (1 / 10) * (2 * (((3 : Nat) : R) + 2)) = 1 :=
    congrArg ofFraction (show (1 / 10 : Fraction) * (2 * (((3 : Nat) : Fraction) + 2)) = 1 by decide +kernel)
  show -ofFraction (1 / 10) * (-(2 * (((3 : Nat) : R) + 2)) * (x * bump aboveZero x ^ (3 + 1)))
    = x * (amplitude.inner (Cx.ofScalar (bump aboveZero x * bump aboveZero x)) (Cx.ofScalar (bump aboveZero x * bump aboveZero x))).re
  rw [size_plain]
  calc -ofFraction (1 / 10) * (-(2 * (((3 : Nat) : R) + 2)) * (x * bump aboveZero x ^ (3 + 1)))
      = ofFraction (1 / 10) * (2 * (((3 : Nat) : R) + 2)) * (x * bump aboveZero x ^ (3 + 1)) := by constructive_ring
    _ = x * (bump aboveZero x * bump aboveZero x * (bump aboveZero x * bump aboveZero x)) := by
      rw [tenth, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero]; constructive_ring

/-- **A wave of size 1 as narrow as you like.** In plain words: name any margin above 0; there is a smooth wave that dies away, of size 1 and
average place 0, whose squared spread about that average is below the margin. All it takes is one value s whose size is above 0, a spin for
instance. -/
theorem narrow {V : Type} (K : InnerProduct R V) (rules : K.VectorRules) {s : V} (some_size : 0 < (K.inner s s).re) {ε : R} (hε : 0 < ε) :
    ∃ f f' : R → V, SmoothWave K f f' ∧ LineArea (fun x => (K.inner (f x) (f x)).re) 1 ∧ LineArea (fun x => x * (K.inner (f x) (f x)).re) 0 ∧
      ∃ U, LineArea (fun x => (K.inner (offPlace K 0 f x) (offPlace K 0 f x)).re) U ∧ U < ε := by
  -- a value of size 1 along s
  obtain ⟨s, unit⟩ : ∃ s : V, (K.inner s s).re = 1 := by
    have r0 := le_of_lt (recip_pos _ some_size)
    refine ⟨K.smul (Cx.ofScalar (root 1 (recip _ some_size))) s, ?_⟩
    rw [size_scaled, root_mul_self r0]
    have k := mul_recip _ some_size
    rwa [show (K.inner s s).re * recip _ some_size = recip _ some_size * (K.inner s s).re by constructive_ring] at k
  obtain ⟨w, hw, w1, wε⟩ := exists_below_both zero_lt_one hε
  obtain ⟨m, hm, e⟩ : ∃ m, 0 < m ∧ m * w = 1 := ⟨recip _ hw, recip_pos _ hw, by
    have k := mul_recip _ hw
    rwa [show w * recip w hw = recip w hw * w by constructive_ring] at k⟩
  -- the height that brings the size back to 1
  have h0 : (0 : R) ≤ m * ofFraction (315 / 256) := mul_nonneg (le_of_lt hm) (of_fractions (p := 0) (by decide +kernel))
  have height := root_mul_self h0
  generalize root 1 (m * ofFraction (315 / 256)) = c at height
  obtain ⟨n, u, _⟩ := squeezed_areas amplitude wave_areas.1 wave_areas.2.1 wave_areas.2.2 hm hw e c
  rw [show w * (0 : R) = 0 by constructive_ring] at u
  have places : ∀ {A : R}, LineArea (fun x => (amplitude.inner (offPlace amplitude 0 (squeeze amplitude c m wave) x)
      (offPlace amplitude 0 (squeeze amplitude c m wave) x)).re) A →
      LineArea (fun x => (K.inner (offPlace K 0 (along K (squeeze amplitude c m wave) s) x)
        (offPlace K 0 (along K (squeeze amplitude c m wave) s) x)).re) A := fun {A} h => by
    have k := (h.scaled (K.inner s s).re).congr
      (g := fun x => (K.inner (offPlace K 0 (along K (squeeze amplitude c m wave) s) x)
        (offPlace K 0 (along K (squeeze amplitude c m wave) s) x)).re)
      fun x => by
        show (K.inner s s).re * (amplitude.inner (offPlace amplitude 0 (squeeze amplitude c m wave) x)
          (offPlace amplitude 0 (squeeze amplitude c m wave) x)).re = _
        rw [size_offPlace, size_offPlace, size_along]; constructive_ring
    rw [unit, show 1 * A = A by constructive_ring] at k
    exact k
  refine ⟨along K (squeeze amplitude c m wave) s, along K (squeeze amplitude (c * m) m waveSlope) s,
    (wave_smooth.squeezed amplitude_rules hm c).along K rules s, ?_, ?_, _, places u, ?_⟩
  · have one : (K.inner s s).re * (c * c * (w * ofFraction (256 / 315))) = 1 := by
      have turn : ofFraction (315 / 256) * ofFraction (256 / 315) = 1 :=
        congrArg ofFraction (show (315 / 256 : Fraction) * (256 / 315) = 1 by decide +kernel)
      rw [unit, height]
      calc 1 * (m * ofFraction (315 / 256) * (w * ofFraction (256 / 315)))
          = m * w * (ofFraction (315 / 256) * ofFraction (256 / 315)) := by constructive_ring
        _ = 1 := by rw [e, turn]; constructive_ring
    have k : LineArea (fun x => (K.inner (along K (squeeze amplitude c m wave) s x) (along K (squeeze amplitude c m wave) s x)).re)
        ((K.inner s s).re * (c * c * (w * ofFraction (256 / 315)))) := (n.scaled _).congr fun x => (size_along K _ s x).symm
    rwa [one] at k
  · have k := (wave_average.squeezed hm hw e).scaled ((K.inner s s).re * (c * c) * w)
    rw [show (K.inner s s).re * (c * c) * w * (w * (0 : R)) = 0 by constructive_ring] at k
    refine k.congr fun x => ?_
    show (K.inner s s).re * (c * c) * w * (m * x * (amplitude.inner (wave (m * x)) (wave (m * x))).re) = _
    rw [size_along, size_squeezed]
    calc (K.inner s s).re * (c * c) * w * (m * x * (amplitude.inner (wave (m * x)) (wave (m * x))).re)
        = m * w * (x * ((K.inner s s).re * (c * c * (amplitude.inner (wave (m * x)) (wave (m * x))).re))) := by constructive_ring
      _ = _ := by rw [e]; constructive_ring
  · have share : ofFraction (315 / 256) * ofFraction (256 / 3465) = ofFraction (1 / 11) :=
      congrArg ofFraction (show (315 / 256 : Fraction) * (256 / 3465) = 1 / 11 by decide +kernel)
    have small : (0 : R) ≤ 1 - ofFraction (1 / 11) := le_iff_sub_nonneg.mp (of_fractions (q := 1) (by decide +kernel))
    have short : c * c * (w * w * (w * ofFraction (256 / 3465))) = w * w * ofFraction (1 / 11) := by
      rw [height, ← share]
      calc m * ofFraction (315 / 256) * (w * w * (w * ofFraction (256 / 3465)))
          = m * w * (w * w * (ofFraction (315 / 256) * ofFraction (256 / 3465))) := by constructive_ring
        _ = w * w * (ofFraction (315 / 256) * ofFraction (256 / 3465)) := by rw [e]; constructive_ring
    rw [short]
    have w0 := le_of_lt hw
    exact lt_of_le_of_lt (le_of_eq_add (c := w * (1 - w) + w * w * (1 - ofFraction (1 / 11))) (by constructive_ring)
      (add_nonneg (mul_nonneg w0 (le_iff_sub_nonneg.mp (le_of_lt w1))) (mul_nonneg (mul_nonneg w0 w0) small))) wε

end Narrow

end RealityCheck.NarrowWave
