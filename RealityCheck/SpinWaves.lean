import RealityCheck.WaveRules
import RealityCheck.QuarterTurn

/-!
# Waves with spin, and asking them

A wave with spin has two amplitudes at each place, one for up and one for down (`Spin`). Everything here but the spin itself is said for
waves with values of any kind, and the chances are areas (`Area.LineArea`) handed over with the wave.

**Asking.** To ask a wave f whether its value lies along e is to take the overlap ⟨e | f(x)⟩ at every place; the chance of a yes is the area under
its size (`Chance`, Born's rule). After a yes the wave is that overlap times e (`asked`). One step says the rest (`asked_next`): after a yes to
e, the chance of a yes to e′ is |⟨e′ | e⟩|² times as much, whatever the wave was. So

- asking e again gives a yes with the whole of what is left (`asked_again`, `asks_agree`, `exists_rescaled`),
- a question at right angles to e gets none (`asked_apart`), and one askew gets a part, so questions disturb each other.

**Three paths.** Chances add with one cross term for each pair of paths and none for all three (`three_paths`): what three paths give together is
worked out from what pairs and single paths give. The picture: a size is an overlap of the sum with itself, and that pairs the paths off two
at a time.

**Turning.** A turn of space by 2θ about the up-down axis turns up by −θ and down by θ (`turned`), so after one full turn, θ = two quarter turns,
every wave is −1 times itself (`full_turn`), and no overlap, so no chance, has changed (`turned_inner`). A step that mixes up and down by p and q
with p² + q² = 1 is undone exactly (`mixed_back`).

The uncertainty bound for these waves is `WaveUncertainty.wave_uncertainty`, and there are ones as narrow as you like (`NarrowWave.narrow`).

Known physics (Born; Pauli; Sorkin for the three paths). Core Lean only, no choice.
-/

namespace RealityCheck.SpinWaves

open Lean.Grind Constructive ConstructiveOrderedField Slope Area WaveUncertainty

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

/-! ## Asking a wave -/

section Asking
variable {V : Type} (K : InnerProduct α V)

/-- **The chance that f is found along e is p**: p is the area under |⟨e | f(x)⟩|². For a wave of size 1 and an e of size 1 it is Born's chance. -/
def Chance (e : V) (f : α → V) (p : α) : Prop := LineArea (fun x => Cx.normSq (K.inner e (f x))) p

/-- What a yes to e leaves: at each place, the overlap with e, along e. Familiar name: the projection postulate, before the wave is scaled back
to size 1. -/
def asked (e : V) (f : α → V) (x : α) : V := K.smul (K.inner e (f x)) e

variable {K} {e : V} {f : α → V} {p : α}

/-- **After a yes to e, a yes to e′ has |⟨e′ | e⟩|² times the chance**, whatever the wave was. -/
theorem asked_next (h : Chance K e f p) (e' : V) : Chance K e' (asked K e f) (Cx.normSq (K.inner e' e) * p) :=
  (h.scaled (Cx.normSq (K.inner e' e))).congr fun x => by
    show Cx.normSq (K.inner e' e) * Cx.normSq (K.inner e (f x)) = Cx.normSq (K.inner e' (K.smul (K.inner e (f x)) e))
    rw [K.inner_smul, Cx.normSq_mul]; constructive_ring

/-- Asked again, e is found with the whole of what the first yes left. -/
theorem asked_again (unit : K.inner e e = 1) (h : Chance K e f p) : Chance K e (asked K e f) p := by
  have k := asked_next h e
  rw [unit, Cx.normSq_one, show 1 * p = p by constructive_ring] at k
  exact k

/-- And a question at right angles to e gets no yes at all. -/
theorem asked_apart {e' : V} (apart : K.inner e' e = 0) (h : Chance K e f p) : Chance K e' (asked K e f) 0 := by
  have k := asked_next h e'
  rw [apart, Cx.normSq_zero, show 0 * p = 0 by constructive_ring] at k
  exact k

/-- What the yes left has size p. -/
theorem asked_size (unit : K.inner e e = 1) (h : Chance K e f p) :
    LineArea (fun x => (K.inner (asked K e f x) (asked K e f x)).re) p :=
  LineArea.congr h fun x => by
    show _ = (K.inner (K.smul (K.inner e (f x)) e) (K.smul (K.inner e (f x)) e)).re
    rw [size_smul, unit, Cx.one_re]; constructive_ring

/-- Scaling a wave by an amplitude a scales every chance by |a|², so a phase changes none. -/
theorem chance_scaled (h : Chance K e f p) (a : Cx α) : Chance K e (fun x => K.smul a (f x)) (Cx.normSq a * p) :=
  (h.scaled (Cx.normSq a)).congr fun x => by
    show Cx.normSq a * Cx.normSq (K.inner e (f x)) = Cx.normSq (K.inner e (K.smul a (f x)))
    rw [K.inner_smul, Cx.normSq_mul]

/-- **Scaled back to size 1, what a yes left answers the same question with certainty**: with c²·p = 1, the wave c times what was left has size 1,
and the chance that it is found along e is 1. -/
theorem asks_agree (unit : K.inner e e = 1) (h : Chance K e f p) {c : α} (hc : c * c * p = 1) :
    LineArea (fun x => (K.inner (K.smul (Cx.ofScalar c) (asked K e f x)) (K.smul (Cx.ofScalar c) (asked K e f x))).re) 1 ∧
      Chance K e (fun x => K.smul (Cx.ofScalar c) (asked K e f x)) 1 := by
  constructor
  · have k := ((asked_size unit h).scaled (c * c)).congr fun x => (size_scaled K c (asked K e f x)).symm
    rwa [hc] at k
  · have k := chance_scaled (asked_again unit h) (Cx.ofScalar c)
    rwa [Cx.normSq_ofScalar, hc] at k

/-- **And there is such a scale** on the constructive reals, after any yes whose chance is above 0: the root of 1/p. -/
theorem exists_rescaled {V : Type} {K : InnerProduct ConstructiveReal V} {e : V} {f : ConstructiveReal → V} {p : ConstructiveReal}
    (unit : K.inner e e = 1) (h : Chance K e f p) (hp : 0 < p) : ∃ c : ConstructiveReal, c * c * p = 1 ∧
      LineArea (fun x => (K.inner (K.smul (Cx.ofScalar c) (asked K e f x)) (K.smul (Cx.ofScalar c) (asked K e f x))).re) 1 ∧
      Chance K e (fun x => K.smul (Cx.ofScalar c) (asked K e f x)) 1 := by
  obtain ⟨c, hc⟩ : ∃ c : ConstructiveReal, c * c * p = 1 := ⟨ConstructiveReal.root 1 (recip p hp), by
    rw [ConstructiveReal.root_mul_self (le_of_lt (recip_pos _ hp)), show recip p hp * p = p * recip p hp by constructive_ring]
    exact mul_recip p hp⟩
  exact ⟨c, hc, asks_agree unit h hc⟩

/-- A wave of amplitudes g times one value s at every place is found along e with |⟨e | s⟩|² times the size of g: the spin alone decides. -/
theorem chance_along {g : α → Cx α} {N : α} (size : LineArea (fun x => Cx.normSq (g x)) N) (e s : V) :
    Chance K e (fun x => K.smul (g x) s) (Cx.normSq (K.inner e s) * N) :=
  (size.scaled (Cx.normSq (K.inner e s))).congr fun x => by
    show Cx.normSq (K.inner e s) * Cx.normSq (g x) = Cx.normSq (K.inner e (K.smul (g x) s))
    rw [K.inner_smul, Cx.normSq_mul]; constructive_ring

/-! ## Three paths -/

/-- **Three paths interfere only in pairs**: the chance for all three is the three pair chances together, less the three single ones. -/
theorem three_paths {f g h : α → V} {A B C AB AC BC : α} (a : Chance K e f A) (b : Chance K e g B) (c : Chance K e h C)
    (ab : Chance K e (fun x => K.add (f x) (g x)) AB) (ac : Chance K e (fun x => K.add (f x) (h x)) AC)
    (bc : Chance K e (fun x => K.add (g x) (h x)) BC) :
    Chance K e (fun x => K.add (K.add (f x) (g x)) (h x)) (AB + AC + BC + -1 * (A + B + C)) :=
  (((ab.add ac).add bc).add (((a.add b).add c).scaled (-1))).congr fun x => by
    show Cx.normSq (K.inner e (K.add (f x) (g x))) + Cx.normSq (K.inner e (K.add (f x) (h x))) + Cx.normSq (K.inner e (K.add (g x) (h x)))
      + -1 * (Cx.normSq (K.inner e (f x)) + Cx.normSq (K.inner e (g x)) + Cx.normSq (K.inner e (h x)))
      = Cx.normSq (K.inner e (K.add (K.add (f x) (g x)) (h x)))
    simp only [K.inner_add]
    generalize K.inner e (f x) = u; generalize K.inner e (g x) = v; generalize K.inner e (h x) = w
    show (u.re + v.re) * (u.re + v.re) + (u.im + v.im) * (u.im + v.im) + ((u.re + w.re) * (u.re + w.re) + (u.im + w.im) * (u.im + w.im))
      + ((v.re + w.re) * (v.re + w.re) + (v.im + w.im) * (v.im + w.im))
      + -1 * (u.re * u.re + u.im * u.im + (v.re * v.re + v.im * v.im) + (w.re * w.re + w.im * w.im))
      = (u.re + v.re + w.re) * (u.re + v.re + w.re) + (u.im + v.im + w.im) * (u.im + v.im + w.im)
    constructive_ring

/-- And so do sizes, with no question asked. -/
theorem three_sizes {f g h : α → V} {A B C AB AC BC : α} (a : LineArea (fun x => (K.inner (f x) (f x)).re) A)
    (b : LineArea (fun x => (K.inner (g x) (g x)).re) B) (c : LineArea (fun x => (K.inner (h x) (h x)).re) C)
    (ab : LineArea (fun x => (K.inner (K.add (f x) (g x)) (K.add (f x) (g x))).re) AB)
    (ac : LineArea (fun x => (K.inner (K.add (f x) (h x)) (K.add (f x) (h x))).re) AC)
    (bc : LineArea (fun x => (K.inner (K.add (g x) (h x)) (K.add (g x) (h x))).re) BC) :
    LineArea (fun x => (K.inner (K.add (K.add (f x) (g x)) (h x)) (K.add (K.add (f x) (g x)) (h x))).re)
      (AB + AC + BC + -1 * (A + B + C)) :=
  (((ab.add ac).add bc).add (((a.add b).add c).scaled (-1))).congr fun x => by
    show (K.inner (K.add (f x) (g x)) (K.add (f x) (g x))).re + (K.inner (K.add (f x) (h x)) (K.add (f x) (h x))).re
      + (K.inner (K.add (g x) (h x)) (K.add (g x) (h x))).re
      + -1 * ((K.inner (f x) (f x)).re + (K.inner (g x) (g x)).re + (K.inner (h x) (h x)).re) = _
    rw [size_add K (K.add (f x) (g x)) (h x), K.add_inner (f x) (g x) (h x), size_add, size_add, size_add]
    show _ = _ + 2 * ((K.inner (f x) (h x)).re + (K.inner (g x) (h x)).re)
    constructive_ring

end Asking

/-! ## Spin -/

/-- **A spin**: an amplitude for up and one for down. -/
structure Spin (α : Type) where
  up : Cx α
  down : Cx α

theorem Spin.ext' {s t : Spin α} (h : s.up = t.up) (k : s.down = t.down) : s = t := by
  cases s; cases t; cases h; cases k; rfl

/-- Spins add and scale amplitude by amplitude, and overlap by s̄·t for up and for down together. -/
def spin : InnerProduct α (Spin α) where
  add s t := ⟨s.up + t.up, s.down + t.down⟩
  smul a s := ⟨a * s.up, a * s.down⟩
  inner s t := Cx.conj s.up * t.up + Cx.conj s.down * t.down
  inner_add s t u := by
    show Cx.conj s.up * (t.up + u.up) + Cx.conj s.down * (t.down + u.down)
      = Cx.conj s.up * t.up + Cx.conj s.down * t.down + (Cx.conj s.up * u.up + Cx.conj s.down * u.down)
    constructive_ring
  inner_smul s a t := by
    show Cx.conj s.up * (a * t.up) + Cx.conj s.down * (a * t.down) = a * (Cx.conj s.up * t.up + Cx.conj s.down * t.down)
    constructive_ring
  inner_conj s t := by
    show Cx.conj t.up * s.up + Cx.conj t.down * s.down = Cx.conj (Cx.conj s.up * t.up + Cx.conj s.down * t.down)
    rw [Cx.conj_add, Cx.conj_mul, Cx.conj_mul, InnerProduct.conj_conj, InnerProduct.conj_conj]; constructive_ring
  inner_nonneg s := by
    refine le_of_eq_add (c := Cx.normSq s.up + Cx.normSq s.down) ?_ (add_nonneg (Cx.normSq_nonneg _) (Cx.normSq_nonneg _))
    show s.up.re * s.up.re - -s.up.im * s.up.im + (s.down.re * s.down.re - -s.down.im * s.down.im)
      = 0 + (s.up.re * s.up.re + s.up.im * s.up.im + (s.down.re * s.down.re + s.down.im * s.down.im))
    constructive_ring

theorem spin_rules : (spin (α := α)).VectorRules where
  add_comm s t := Spin.ext' (show s.up + t.up = t.up + s.up by constructive_ring) (show s.down + t.down = t.down + s.down by constructive_ring)
  add_assoc s t u := Spin.ext' (show s.up + t.up + u.up = s.up + (t.up + u.up) by constructive_ring)
    (show s.down + t.down + u.down = s.down + (t.down + u.down) by constructive_ring)
  smul_add a s t := Spin.ext' (show a * (s.up + t.up) = a * s.up + a * t.up by constructive_ring)
    (show a * (s.down + t.down) = a * s.down + a * t.down by constructive_ring)
  add_smul a b s := Spin.ext' (show (a + b) * s.up = a * s.up + b * s.up by constructive_ring)
    (show (a + b) * s.down = a * s.down + b * s.down by constructive_ring)
  smul_smul a b s := Spin.ext' (show a * (b * s.up) = a * b * s.up by constructive_ring)
    (show a * (b * s.down) = a * b * s.down by constructive_ring)

/-- Turn up by the amplitude u and down by d. -/
def phased (u d : Cx α) (s : Spin α) : Spin α := ⟨u * s.up, d * s.down⟩

/-- When both are phases (size 1), no overlap changes, so no size and no chance does. -/
theorem phased_inner {u d : Cx α} (hu : Cx.normSq u = 1) (hd : Cx.normSq d = 1) (s t : Spin α) :
    spin.inner (phased u d s) (phased u d t) = spin.inner s t := by
  have e : ∀ z : Cx α, Cx.normSq z = 1 → z * Cx.conj z = 1 := fun z h => by
    have k : z * Cx.conj z = Cx.ofScalar 1 := by rw [Cx.mul_conj, h]
    exact k
  show Cx.conj (u * s.up) * (u * t.up) + Cx.conj (d * s.down) * (d * t.down) = Cx.conj s.up * t.up + Cx.conj s.down * t.down
  rw [Cx.conj_mul, Cx.conj_mul]
  calc Cx.conj u * Cx.conj s.up * (u * t.up) + Cx.conj d * Cx.conj s.down * (d * t.down)
      = u * Cx.conj u * (Cx.conj s.up * t.up) + d * Cx.conj d * (Cx.conj s.down * t.down) := by constructive_ring
    _ = Cx.conj s.up * t.up + Cx.conj s.down * t.down := by rw [e u hu, e d hd]; constructive_ring

/-- A step that mixes up and down by p and q. -/
def mixed (p q : α) (s : Spin α) : Spin α :=
  ⟨Cx.ofScalar p * s.up + Cx.ofScalar q * s.down, Cx.ofScalar p * s.down - Cx.ofScalar q * s.up⟩

/-- **The step is undone exactly** by mixing back with −q, when p² + q² = 1. The picture: a turn by one angle, and back by the same. -/
theorem mixed_back {p q : α} (one : p * p + q * q = 1) (s : Spin α) : mixed p (-q) (mixed p q s) = s := by
  have e : Cx.ofScalar p * Cx.ofScalar p + Cx.ofScalar q * Cx.ofScalar q = Cx.ofScalar (1 : α) := by
    rw [← Cx.ofScalar_mul, ← Cx.ofScalar_mul, ← Cx.ofScalar_add, one]
  have e : Cx.ofScalar p * Cx.ofScalar p + Cx.ofScalar q * Cx.ofScalar q = (1 : Cx α) := e
  unfold mixed
  rw [Cx.ofScalar_neg]
  generalize Cx.ofScalar p = a at *; generalize Cx.ofScalar q = b at *
  refine Spin.ext' ?_ ?_
  · show a * (a * s.up + b * s.down) + -b * (a * s.down - b * s.up) = s.up
    calc a * (a * s.up + b * s.down) + -b * (a * s.down - b * s.up) = (a * a + b * b) * s.up := by constructive_ring
      _ = s.up := by rw [e]; constructive_ring
  · show a * (a * s.down - b * s.up) - -b * (a * s.up + b * s.down) = s.down
    calc a * (a * s.down - b * s.up) - -b * (a * s.up + b * s.down) = (a * a + b * b) * s.down := by constructive_ring
      _ = s.down := by rw [e]; constructive_ring

/-! ## A full turn -/

section Turns
open ConstructiveReal QuarterTurn
local notation "R" => ConstructiveReal

/-- **Space turned by 2θ about the up-down axis**: up turns by −θ and down by θ. -/
def turned (θ : R) : Spin R → Spin R := phased (turn (-θ)) (turn θ)

/-- No turn changes an overlap, a size or a chance. -/
theorem turned_inner (θ : R) (s t : Spin R) : spin.inner (turned θ s) (turned θ t) = spin.inner s t :=
  phased_inner (normSq_turn _) (normSq_turn _) s t

/-- **A full turn multiplies every spin by −1**, so every wave with spin. A full turn of space is four quarter turns, and each half of the spin goes
half as far: two quarter turns, one way and the other, and both end at −1. -/
theorem full_turn (s : Spin R) : turned (quarterTurn + quarterTurn) s = spin.smul (-1) s := by
  unfold turned
  rw [← conj_turn, turn_half, show Cx.conj (-1 : Cx R) = -1 from
    Cx.ext' rfl (show - -(0 : R) = -0 by constructive_ring)]
  rfl

/-- So two full turns bring every spin back. -/
theorem two_full_turns (s : Spin R) : turned (quarterTurn + quarterTurn) (turned (quarterTurn + quarterTurn) s) = s := by
  rw [full_turn, full_turn]
  exact Spin.ext' (show -1 * (-1 * s.up) = s.up by constructive_ring) (show -1 * (-1 * s.down) = s.down by constructive_ring)

end Turns

end RealityCheck.SpinWaves
