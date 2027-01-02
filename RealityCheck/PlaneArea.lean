import RealityCheck.Area

/-!
# Areas over the plane, for two places at once

A pair of particles has two places, so its averages are added up over a square of places instead of a stretch. Cut each side into n steps of
width h and add up h·h times the height at each corner (`squares`); the area is what those sums settle on (`HasPlaneArea`), and over the
whole plane what the squares from −L to L settle on (`PlaneArea`). It is the line's area said once more (`Area.Settles`, `Area.Grown`).

- **Which place comes first doesn't matter** (`PlaneArea.swap`): the sums for F(x, y) and for F(y, x) are the same sums, added up by rows or by
  columns. No rule about the order of two areas is needed.
- **The area of a product is the product of the areas** (`LineArea.times`): a row of sums times a row of sums.
- One number only, and areas add and scale (`PlaneArea.unique`, `.add`, `.scaled`).

Known mathematics (the Riemann integral over the plane; the product case of Fubini's theorem). On any numbers a theory can bring; that there is one
number only asks for a whole number above each. Core Lean only, no choice.
-/

namespace RealityCheck.Area

open Lean.Grind Constructive ConstructiveOrderedField Exchange Slope

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

/-! ## Products of near numbers -/

/-- A margin no larger than 1, c of which still fit in ε. -/
theorem exists_small_share {ε c : α} (hε : 0 < ε) (hc : 0 ≤ c) : ∃ η, 0 < η ∧ η ≤ 1 ∧ c * η ≤ ε := by
  obtain ⟨κ, hκ, fits⟩ := exists_share hε hc
  obtain ⟨η, hη, ηκ, η1⟩ := exists_below_both hκ zero_lt_one
  refine ⟨η, hη, le_of_lt η1, le_trans (le_of_eq_add (c := c * (κ - η)) (by constructive_ring) ?_) fits⟩
  exact mul_nonneg hc (le_iff_sub_nonneg.mp (le_of_lt ηκ))

/-- Numbers near A and near B multiply to a number near A·B. -/
theorem Within.mul {x y A B η : α} (h : Within x A η) (k : Within y B η) (small : η ≤ 1) :
    Within (x * y) (A * B) ((A * A + 1 + 1 + (B * B + 1)) * η) := by
  obtain ⟨a, b⟩ := h.gaps
  obtain ⟨up, down⟩ := size_below A
  have up := le_iff_sub_nonneg.mp up; have down := le_iff_sub_nonneg.mp down; have small := le_iff_sub_nonneg.mp small
  have first := k.times (m := x) (P := A * A + 1 + 1)
    (le_of_eq_add (c := (A + η - x) + (A * A + 1 - A) + (1 - η)) (by constructive_ring) (add_nonneg (add_nonneg a up) small))
    (le_of_eq_add (c := (x + η - A) + (A - -(A * A + 1)) + (1 - η)) (by constructive_ring) (add_nonneg (add_nonneg b down) small))
  have second := h.scaled B
  rw [show B * x = x * B by constructive_ring, show B * A = A * B by constructive_ring] at second
  exact (first.trans second).wider (le_of_eq (by constructive_ring))

/-- What two kinds of step sums settle on multiplies with them. -/
theorem Settles.mul {S T : Nat → α → α} {l A B : α} (hS : Settles S l A) (hT : Settles T l B) :
    Settles (fun n h => S n h * T n h) l (A * B) := by
  intro ε hε
  have o := le_of_lt (zero_lt_one (α := α))
  obtain ⟨η, hη, small, fits⟩ := exists_small_share hε
    (add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg A) o) o) (add_nonneg (mul_self_nonneg B) o))
  obtain ⟨δ, hδ, k⟩ := hS.both hT hη
  refine ⟨δ, hδ, fun n h h0 hh fill => ?_⟩
  obtain ⟨a, b⟩ := k n h h0 hh fill
  exact (a.mul b small).wider fits

theorem Grown.mul {on on' both : α → α → Prop} (times : ∀ {L A B}, on L A → on' L B → both L (A * B)) {A B : α} (h : Grown on A)
    (h' : Grown on' B) : Grown both (A * B) := by
  obtain ⟨W, area, near⟩ := h; obtain ⟨W', area', near'⟩ := h'
  refine ⟨fun L => W L * W' L, fun L L0 => times (area L L0) (area' L L0), fun ε hε => ?_⟩
  have o := le_of_lt (zero_lt_one (α := α))
  obtain ⟨η, hη, small, fits⟩ := exists_small_share hε
    (add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg A) o) o) (add_nonneg (mul_self_nonneg B) o))
  obtain ⟨p, p0, hp⟩ := near η hη
  obtain ⟨q, q0, hq⟩ := near' η hη
  obtain ⟨L₀, L0, pL, qL⟩ := exists_past_both p0 q0
  exact ⟨L₀, L0, fun L hL => ((hp L (le_trans pL hL)).mul (hq L (le_trans qL hL)) small).wider fits⟩

/-! ## The area over a square, and over the plane -/

/-- **The step sum over a square**: n by n boxes with sides h from the corner (a, a) on, each as high as F at its first corner. -/
def squares (F : α → α → α) (a h : α) (n : Nat) : α := h * (h * sumTo n fun i => sumTo n fun j => F (stop a h i) (stop a h j))

/-- **A is the area under F over the square from a to b both ways**, with both sides cut into the same number of steps. Familiar name: the double
Riemann integral, which asks for more: that any two fine enough cuts, not alike too, come as near. -/
def HasPlaneArea (F : α → α → α) (a b A : α) : Prop := Settles (fun n h => squares F a h n) (b - a) A

/-- **A is the area under F over the whole plane**, as the squares from −L to L grow. -/
def PlaneArea (F : α → α → α) (A : α) : Prop := Grown (fun L A => HasPlaneArea F (-L) L A) A

theorem PlaneArea.congr {F G : α → α → α} {A : α} (h : PlaneArea F A) (e : ∀ x y, F x y = G x y) : PlaneArea G A := by
  rw [← show F = G from funext fun x => funext fun y => e x y]; exact h

/-- One number only, on numbers with a whole number above each. -/
theorem PlaneArea.unique (above : ∀ c : α, ∃ N : Nat, c ≤ (N : α)) {F : α → α → α} {A A' : α} (h : PlaneArea F A) (h' : PlaneArea F A') :
    A = A' :=
  Grown.unique (on := fun L A => HasPlaneArea F (-L) L A) (fun L0 p q => Settles.unique above (le_iff_sub_nonneg.mp (stretch L0)) p q) h h'

theorem PlaneArea.add {F G : α → α → α} {A B : α} (h : PlaneArea F A) (k : PlaneArea G B) :
    PlaneArea (fun x y => F x y + G x y) (A + B) := by
  refine Grown.add (both := fun L A => HasPlaneArea (fun x y => F x y + G x y) (-L) L A) (fun {L _ _} p q => ?_) h k
  refine (Settles.add p q).congr fun n w => ?_
  show w * (w * sumTo n fun i => sumTo n fun j => F (stop (-L) w i) (stop (-L) w j))
      + w * (w * sumTo n fun i => sumTo n fun j => G (stop (-L) w i) (stop (-L) w j))
    = w * (w * sumTo n fun i => sumTo n fun j => F (stop (-L) w i) (stop (-L) w j) + G (stop (-L) w i) (stop (-L) w j))
  simp only [sumTo_add]; constructive_ring

theorem PlaneArea.scaled {F : α → α → α} {A : α} (h : PlaneArea F A) (m : α) : PlaneArea (fun x y => m * F x y) (m * A) := by
  refine Grown.scaled (on' := fun L A => HasPlaneArea (fun x y => m * F x y) (-L) L A) m (fun {L _} p => ?_) h
  refine (Settles.scaled p m).congr fun n w => ?_
  show m * (w * (w * sumTo n fun i => sumTo n fun j => F (stop (-L) w i) (stop (-L) w j)))
    = w * (w * sumTo n fun i => sumTo n fun j => m * F (stop (-L) w i) (stop (-L) w j))
  simp only [sumTo_scale]; constructive_ring

/-- **Which place comes first doesn't matter**: F(y, x) has the area of F(x, y). Each square of boxes is added up by columns instead of rows. -/
theorem PlaneArea.swap {F : α → α → α} {A : α} (h : PlaneArea F A) : PlaneArea (fun x y => F y x) A := by
  obtain ⟨W, area, near⟩ := h
  refine ⟨W, fun L L0 => ?_, near⟩
  refine Settles.congr (area L L0) fun n w => ?_
  show w * (w * sumTo n fun i => sumTo n fun j => F (stop (-L) w i) (stop (-L) w j))
    = w * (w * sumTo n fun i => sumTo n fun j => F (stop (-L) w j) (stop (-L) w i))
  rw [sumTo_swap (fun i j => F (stop (-L) w i) (stop (-L) w j)) n]

/-- **The area of a product is the product of the areas**: f(x)·g(y) over the plane has the area of f times the area of g. -/
theorem LineArea.times {f g : α → α} {A B : α} (hf : LineArea f A) (hg : LineArea g B) : PlaneArea (fun x y => f x * g y) (A * B) := by
  refine Grown.mul (both := fun L A => HasPlaneArea (fun x y => f x * g y) (-L) L A) (fun {L _ _} p q => ?_) hf hg
  refine (Settles.mul p q).congr fun n w => ?_
  show w * sumTo n (fun k => f (stop (-L) w k)) * (w * sumTo n (fun k => g (stop (-L) w k)))
    = w * (w * sumTo n fun i => sumTo n fun j => f (stop (-L) w i) * g (stop (-L) w j))
  rw [show (fun i => sumTo n fun j => f (stop (-L) w i) * g (stop (-L) w j))
    = fun i => sumTo n (fun k => g (stop (-L) w k)) * f (stop (-L) w i) from funext fun i => by rw [sumTo_scale]; constructive_ring, sumTo_scale]
  constructive_ring

end RealityCheck.Area
