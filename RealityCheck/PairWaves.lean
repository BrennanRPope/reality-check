import RealityCheck.SpinWaves
import RealityCheck.PlaneArea

/-!
# Pairs of waves with spin, and swapping them

Two particles with spin have four amplitudes at each pair of places, for up-up, up-down, down-up and down-down (`SpinPair`). Two waves side by side
make a pair wave (`both`); swapping the particles trades the two middle amplitudes, and the two places with them (`swapped`).

**No average of the total spin tells the two orders apart.** The total spin along a direction n, added up over all pairs of places (`Average`), is the same after the
swap, for every pair wave, side by side or tied together (`average_swapped`). The picture: at each pair of places the two readings are traded, and
over the whole square of places the trade only reads rows as columns (`Area.PlaneArea.swap`).

For two waves side by side the average is worked out from the two waves: each one's spin times the other's size (`average_both`). Two waves that
are both up average 2N² along the up-down axis, N their size (`average_both_up`), and two tied to be opposite average 0 along every direction
(`average_tied`), so the average is not the same for every pair.

The direction's three numbers are handed over as they are; nothing here asks for its length to be 1. Known physics (two particles of spin one half).
Core Lean only, no choice.
-/

namespace RealityCheck.PairWaves

open Lean.Grind Constructive ConstructiveOrderedField Slope Area WaveUncertainty SpinWaves

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

/-- **Two spins together**: an amplitude for each pair of up and down, the first particle's first. -/
structure SpinPair (α : Type) where
  uu : Cx α
  ud : Cx α
  du : Cx α
  dd : Cx α

/-- Two spins side by side. -/
def both (s t : Spin α) : SpinPair α := ⟨s.up * t.up, s.up * t.down, s.down * t.up, s.down * t.down⟩

/-- The two particles traded. -/
def swapped (t : SpinPair α) : SpinPair α := ⟨t.uu, t.du, t.ud, t.dd⟩

/-- **Swapping two spins side by side puts them the other way round.** -/
theorem swapped_both (s t : Spin α) : swapped (both s t) = both t s := by
  show (⟨s.up * t.up, s.down * t.up, s.up * t.down, s.down * t.down⟩ : SpinPair α)
    = ⟨t.up * s.up, t.up * s.down, t.down * s.up, t.down * s.down⟩
  rw [show s.up * t.up = t.up * s.up by constructive_ring, show s.down * t.up = t.up * s.down by constructive_ring,
    show s.up * t.down = t.down * s.up by constructive_ring, show s.down * t.down = t.down * s.down by constructive_ring]

/-! ## Spin along a direction -/

/-- A direction, by its three numbers. -/
structure Along (α : Type) where
  x : α
  y : α
  z : α

/-- x − i·y and x + i·y, the two amplitudes that trade up and down. -/
def Along.lower (n : Along α) : Cx α := ⟨n.x, -n.y⟩
def Along.raise (n : Along α) : Cx α := ⟨n.x, n.y⟩

/-- **Spin along n**, in units of half a turn: up and down read by z, and traded by x ∓ i·y. Familiar name: σ·n, Pauli's matrices. -/
def spinOf (n : Along α) (s : Spin α) : Spin α :=
  ⟨Cx.ofScalar n.z * s.up + n.lower * s.down, n.raise * s.up - Cx.ofScalar n.z * s.down⟩

/-- How much spin along n a spin shows: ⟨s | σ·n s⟩. -/
def reading (n : Along α) (s : Spin α) : α := (spin.inner s (spinOf n s)).re

/-- Two pairs' overlap. -/
def overlap (s t : SpinPair α) : Cx α :=
  Cx.conj s.uu * t.uu + Cx.conj s.ud * t.ud + Cx.conj s.du * t.du + Cx.conj s.dd * t.dd

/-- Spin along n of the first particle, and of the second. -/
def onFirst (n : Along α) (t : SpinPair α) : SpinPair α :=
  ⟨Cx.ofScalar n.z * t.uu + n.lower * t.du, Cx.ofScalar n.z * t.ud + n.lower * t.dd,
    n.raise * t.uu - Cx.ofScalar n.z * t.du, n.raise * t.ud - Cx.ofScalar n.z * t.dd⟩
def onSecond (n : Along α) (t : SpinPair α) : SpinPair α := swapped (onFirst n (swapped t))

/-- **The total spin along n** a pair shows: the first particle's and the second's. -/
def total (n : Along α) (t : SpinPair α) : α := (overlap t (onFirst n t)).re + (overlap t (onSecond n t)).re

theorem overlap_swapped (s t : SpinPair α) : overlap (swapped s) (swapped t) = overlap s t := by
  show Cx.conj s.uu * t.uu + Cx.conj s.du * t.du + Cx.conj s.ud * t.ud + Cx.conj s.dd * t.dd
    = Cx.conj s.uu * t.uu + Cx.conj s.ud * t.ud + Cx.conj s.du * t.du + Cx.conj s.dd * t.dd
  constructive_ring

/-- The total is the same whichever particle is called the first. -/
theorem total_swapped (n : Along α) (t : SpinPair α) : total n (swapped t) = total n t := by
  have first : overlap (swapped t) (onFirst n (swapped t)) = overlap t (onSecond n t) :=
    overlap_swapped t (onSecond n t)
  have second : overlap (swapped t) (onSecond n (swapped t)) = overlap t (onFirst n t) := overlap_swapped t (onFirst n t)
  unfold total
  rw [first, second]; constructive_ring

/-- For two spins side by side, the first one's reading comes times the size of the second. -/
theorem overlap_first (n : Along α) (s t : Spin α) :
    (overlap (both s t) (onFirst n (both s t))).re = reading n s * (spin.inner t t).re := by
  have e : overlap (both s t) (onFirst n (both s t)) = spin.inner s (spinOf n s) * spin.inner t t := by
    show Cx.conj (s.up * t.up) * (Cx.ofScalar n.z * (s.up * t.up) + n.lower * (s.down * t.up))
        + Cx.conj (s.up * t.down) * (Cx.ofScalar n.z * (s.up * t.down) + n.lower * (s.down * t.down))
        + Cx.conj (s.down * t.up) * (n.raise * (s.up * t.up) - Cx.ofScalar n.z * (s.down * t.up))
        + Cx.conj (s.down * t.down) * (n.raise * (s.up * t.down) - Cx.ofScalar n.z * (s.down * t.down))
      = (Cx.conj s.up * (Cx.ofScalar n.z * s.up + n.lower * s.down) + Cx.conj s.down * (n.raise * s.up - Cx.ofScalar n.z * s.down))
        * (Cx.conj t.up * t.up + Cx.conj t.down * t.down)
    rw [Cx.conj_mul, Cx.conj_mul, Cx.conj_mul, Cx.conj_mul]
    generalize Cx.ofScalar n.z = z; generalize n.lower = l; generalize n.raise = r
    generalize Cx.conj s.up = a; generalize Cx.conj s.down = b; generalize Cx.conj t.up = c; generalize Cx.conj t.down = d
    constructive_ring
  rw [e, Cx.mul_re, spin.self_im t]
  unfold reading
  constructive_ring

/-- **The total of two spins side by side**: each one's reading times the other's size. -/
theorem total_both (n : Along α) (s t : Spin α) :
    total n (both s t) = reading n s * (spin.inner t t).re + (spin.inner s s).re * reading n t := by
  have second : overlap (both s t) (onSecond n (both s t)) = overlap (both t s) (onFirst n (both t s)) := by
    rw [← overlap_swapped (both s t), swapped_both]
    show overlap (both t s) (onFirst n (swapped (both s t))) = _
    rw [swapped_both]
  unfold total
  rw [second, overlap_first, overlap_first]; constructive_ring

/-! ## Averages over all pairs of places -/

/-- **A is the average total spin along n** of the pair wave P, added up over all pairs of places. It isn't divided by
the pair's size, so it is the usual average for a pair of size 1. -/
def Average (n : Along α) (P : α → α → SpinPair α) (A : α) : Prop := PlaneArea (fun x y => total n (P x y)) A

/-- **Swapping the two particles changes no average of the total spin**, for any pair wave: traded at every pair of places, and the places traded too. -/
theorem average_swapped {n : Along α} {P : α → α → SpinPair α} {A : α} (h : Average n P A) : Average n (fun x y => swapped (P y x)) A :=
  (PlaneArea.swap h).congr fun x y => (total_swapped n (P y x)).symm

/-- So two waves side by side average the same in either order. -/
theorem average_order {n : Along α} {f g : α → Spin α} {A : α} (h : Average n (fun x y => both (f x) (g y)) A) :
    Average n (fun x y => both (g x) (f y)) A :=
  (average_swapped h).congr fun x y => congrArg (total n) (swapped_both (f y) (g x))

/-- **Two waves side by side**, worked out from the two: with readings S and T and sizes N and M, the average is S·M + N·T. -/
theorem average_both {n : Along α} {f g : α → Spin α} {S N T M : α} (hS : LineArea (fun x => reading n (f x)) S)
    (hN : LineArea (fun x => (spin.inner (f x) (f x)).re) N) (hT : LineArea (fun x => reading n (g x)) T)
    (hM : LineArea (fun x => (spin.inner (g x) (g x)).re) M) : Average n (fun x y => both (f x) (g y)) (S * M + N * T) :=
  ((hS.times hM).add (hN.times hT)).congr fun x y => (total_both n (f x) (g y)).symm

/-- The up-down axis. -/
def upright : Along α := ⟨0, 0, 1⟩

/-- **Both up**: a wave g of amplitudes, up at every place, next to itself averages 2N² along the up-down axis, N its size. -/
theorem average_both_up {g : α → Cx α} {N : α} (size : LineArea (fun x => Cx.normSq (g x)) N) :
    Average upright (fun x y => both ⟨g x, 0⟩ ⟨g y, 0⟩) (2 * (N * N)) := by
  have hN : LineArea (fun x => (spin.inner (⟨g x, 0⟩ : Spin α) ⟨g x, 0⟩).re) N := size.congr fun x => by
    show (g x).re * (g x).re + (g x).im * (g x).im = (g x).re * (g x).re - -(g x).im * (g x).im + ((0 : α) * 0 - -(0 : α) * 0)
    constructive_ring
  have hS : LineArea (fun x => reading upright (⟨g x, 0⟩ : Spin α)) N := hN.congr fun x => by
    refine congrArg Cx.re (show Cx.conj (g x) * g x + Cx.conj 0 * 0
      = Cx.conj (g x) * ((1 : Cx α) * g x + upright.lower * 0) + Cx.conj 0 * (upright.raise * g x - (1 : Cx α) * 0) from ?_)
    rw [show Cx.conj (0 : Cx α) = 0 from Cx.ext' rfl (show -(0 : α) = 0 by constructive_ring)]
    constructive_ring
  have k := average_both hS hN hS hN
  rwa [show N * N + N * N = 2 * (N * N) by constructive_ring] at k

/-- A height of 0 everywhere has area 0 over the plane. -/
theorem plane_nothing : PlaneArea (fun _ _ : α => (0 : α)) 0 := by
  have none : LineArea (fun _ : α => (0 : α)) 0 :=
    ⟨fun _ => 0, fun L _ => hasArea_nothing (-L) L, fun ε hε => ⟨0, le_refl 0, fun _ _ => Within.of_eq rfl (le_of_lt hε)⟩⟩
  have k := none.times none
  rw [show (0 : α) * 0 = 0 by constructive_ring] at k
  exact k.congr fun _ _ => by constructive_ring

/-- No pair at all averages 0. -/
theorem average_nothing (n : Along α) : Average n (fun _ _ => both ⟨0, 0⟩ ⟨0, 0⟩) 0 :=
  plane_nothing.congr fun _ _ => by
    have z : (spin.inner (⟨0, 0⟩ : Spin α) ⟨0, 0⟩).re = 0 := by
      show (0 : α) * 0 - -(0 : α) * 0 + ((0 : α) * 0 - -(0 : α) * 0) = 0
      constructive_ring
    rw [total_both, z]; constructive_ring

/-- **Two spins tied to be opposite show no total spin in any direction**: a up-down less a down-up. Familiar name: the singlet. -/
theorem total_tied (n : Along α) (a : Cx α) : total n ⟨0, a, -a, 0⟩ = 0 := by
  have none : Cx.conj (0 : Cx α) = 0 := Cx.ext' rfl (show -(0 : α) = 0 by constructive_ring)
  have back : Cx.conj (-a) = -Cx.conj a := rfl
  have first : overlap ⟨0, a, -a, 0⟩ (onFirst n ⟨0, a, -a, 0⟩) = 0 := by
    show Cx.conj 0 * (Cx.ofScalar n.z * 0 + n.lower * -a) + Cx.conj a * (Cx.ofScalar n.z * a + n.lower * 0)
      + Cx.conj (-a) * (n.raise * 0 - Cx.ofScalar n.z * -a) + Cx.conj 0 * (n.raise * a - Cx.ofScalar n.z * 0) = 0
    rw [none, back]
    generalize Cx.conj a = b; generalize Cx.ofScalar n.z = z; generalize n.lower = l; generalize n.raise = r
    constructive_ring
  have second : overlap ⟨0, a, -a, 0⟩ (onSecond n ⟨0, a, -a, 0⟩) = 0 := by
    show Cx.conj 0 * (Cx.ofScalar n.z * 0 + n.lower * a) + Cx.conj a * (n.raise * 0 - Cx.ofScalar n.z * a)
      + Cx.conj (-a) * (Cx.ofScalar n.z * -a + n.lower * 0) + Cx.conj 0 * (n.raise * -a - Cx.ofScalar n.z * 0) = 0
    rw [none, back]
    generalize Cx.conj a = b; generalize Cx.ofScalar n.z = z; generalize n.lower = l; generalize n.raise = r
    constructive_ring
  unfold total
  rw [first, second]
  show (0 : α) + 0 = 0
  constructive_ring

/-- So a tied pair averages 0 along every direction, wherever its two particles are. -/
theorem average_tied (n : Along α) (g : α → α → Cx α) : Average n (fun x y => ⟨0, g x y, -g x y, 0⟩) 0 :=
  plane_nothing.congr fun x y => (total_tied n (g x y)).symm

end RealityCheck.PairWaves
