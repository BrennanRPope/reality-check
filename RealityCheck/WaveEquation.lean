import RealityCheck.Slope

/-!
# A plane wave moves at the speed in its equation

The wave equation says that a disturbance bends in time c² times as much as it bends along z: u_tt = c²·u_zz, where "how
much it bends" is the slope of its slope. Take a shape F and let it slide along z without changing, u(t, z) = F(t − n·z),
where n is one over its speed v (the time it takes to pass a unit of length). The picture: watched in one place, the shape
goes by and bends by F″; walked along at one moment, it is the same shape read along a line of slope −n, so it bends by
n²·F″ (`HasSlope.along_line`, twice). So the equation holds exactly when 1 = c²·n², that is v² = c²
(`plane_solves_iff`).

In general relativity the linearized vacuum equations in the Lorenz gauge put every part of the metric's small ripple under
this equation (Einstein 1916, 1918; Misner, Thorne and Wheeler, ch. 35). That is taken as given, not proved here. Known
mathematics; it hands over no model and meets no target. Core Lean only, no choice.
-/

namespace RealityCheck.WaveEquation

open Lean.Grind Constructive ConstructiveOrderedField Slope

variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]

/-- u bends by s at x: s is the slope there of u's slope. Familiar name: the second derivative of u at x is s. -/
def Bends (u : α → α) (x s : α) : Prop := ∃ u' : α → α, (∀ y, HasSlope u y (u' y)) ∧ HasSlope u' x s

/-- A curve bends by only one amount at a point. -/
theorem Bends.unique {u : α → α} {x s s' : α} (h : Bends u x s) (h' : Bends u x s') : s = s' := by
  obtain ⟨d, hd, k⟩ := h
  obtain ⟨d', hd', k'⟩ := h'
  have e : d = d' := funext fun y => (hd y).unique (hd' y)
  subst e
  exact k.unique k'

/-- Along a straight line of slope m, a curve bends by m² times as much. -/
theorem Bends.along_line {u : α → α} {m b r s : α} (h : Bends u (m * r + b) s) :
    Bends (fun y => u (m * y + b)) r (s * (m * m)) := by
  obtain ⟨d, hd, k⟩ := h
  refine ⟨fun y => d (m * y + b) * m, fun y => (hd _).along_line, ?_⟩
  have k := (k.along_line (b := b)).scaled m
  rwa [show s * m * m = s * (m * m) by constructive_ring] at k

/-- u solves the wave equation with speed c at time t and place z: it bends in time c² times as much as along z. -/
def SolvesAt (c : α) (u : α → α → α) (t z : α) : Prop :=
  ∃ a b, Bends (fun t => u t z) t a ∧ Bends (fun z => u t z) z b ∧ a = c * c * b

/-- The plane wave of shape F that takes n to pass a unit of length (its speed is 1/n). -/
def plane (F : α → α) (n t z : α) : α := F (t - n * z)

/-- Watched in one place, a plane wave bends as its shape does. -/
theorem bends_in_time {F : α → α} {n t z s : α} (h : Bends F (t - n * z) s) : Bends (fun t => plane F n t z) t s := by
  have k := Bends.along_line (u := F) (m := 1) (b := -(n * z)) (r := t) (s := s)
    (by rwa [show 1 * t + -(n * z) = t - n * z by constructive_ring])
  rwa [show (fun y => F (1 * y + -(n * z))) = fun t => plane F n t z from
      funext fun y => congrArg F (by constructive_ring),
    show s * (1 * 1) = s by constructive_ring] at k

/-- Walked along at one moment, it bends n² times as much. -/
theorem bends_along {F : α → α} {n t z s : α} (h : Bends F (t - n * z) s) :
    Bends (fun z => plane F n t z) z (s * (n * n)) := by
  have k := Bends.along_line (u := F) (m := -n) (b := t) (r := z) (s := s)
    (by rwa [show -n * z + t = t - n * z by constructive_ring])
  rwa [show (fun y => F (-n * y + t)) = fun z => plane F n t z from
      funext fun y => congrArg F (by constructive_ring),
    show s * (-n * -n) = s * (n * n) by constructive_ring] at k

/-- A number apart from zero can be cancelled. -/
theorem eq_zero_of_mul {a b : α} (ha : Apart a 0) (h : a * b = 0) : b = 0 := by
  obtain ⟨t, e⟩ : ∃ t, a * t = 1 := by
    rcases ha with ha | ha
    · have hp := lt_iff_sub_pos.mp ha
      refine ⟨-recip _ hp, ?_⟩
      have := mul_recip _ hp
      calc a * -recip (0 - a) hp = (0 - a) * recip (0 - a) hp := by constructive_ring
        _ = 1 := this
    · exact ⟨recip _ ha, mul_recip _ ha⟩
  calc b = a * t * b := by rw [e]; constructive_ring
    _ = a * b * t := by constructive_ring
    _ = 0 := by rw [h]; constructive_ring

/-- **A plane wave solves the equation exactly when it moves at the equation's speed.** For any shape F that bends by F″
everywhere, and really does bend somewhere, the wave F(t − z/v) (n is one over v) solves the wave equation with speed c at
every time and place exactly when v² = c². -/
theorem plane_solves_iff {F F'' : α → α} (hF : ∀ x, Bends F x (F'' x)) (bends : ∃ x, Apart (F'' x) 0) {c v n : α}
    (hn : v * n = 1) : (∀ t z, SolvesAt c (plane F n) t z) ↔ v * v = c * c := by
  constructor
  · intro solves
    obtain ⟨x, hx⟩ := bends
    obtain ⟨a, b, ha, hb, e⟩ := solves x 0
    have h : Bends F (x - n * 0) (F'' x) := by
      rw [show x - n * 0 = x by constructive_ring]; exact hF x
    have ea := ha.unique (bends_in_time h)
    have eb := hb.unique (bends_along h)
    have flat : F'' x * (1 - c * c * (n * n)) = 0 := by
      calc F'' x * (1 - c * c * (n * n)) = F'' x - c * c * (F'' x * (n * n)) := by constructive_ring
        _ = a - c * c * b := by rw [ea, eb]
        _ = c * c * b - c * c * b := by rw [← e]
        _ = 0 := by constructive_ring
    have one := eq_zero_of_mul hx flat
    calc v * v = v * v * (1 - c * c * (n * n)) + c * c * (v * n * (v * n)) := by constructive_ring
      _ = c * c := by rw [one, hn]; constructive_ring
  · intro speed t z
    refine ⟨_, _, bends_in_time (hF _), bends_along (hF _), ?_⟩
    calc F'' (t - n * z) = F'' (t - n * z) * (v * n * (v * n)) := by rw [hn]; constructive_ring
      _ = v * v * (F'' (t - n * z) * (n * n)) := by constructive_ring
      _ = c * c * (F'' (t - n * z) * (n * n)) := by rw [speed]

/-- There are such shapes: the parabola x² bends by 2 everywhere. -/
theorem bends_square (x : α) : Bends (fun y : α => y * y) x 2 :=
  ⟨fun y => 2 * y, fun y => hasSlope_square y, hasSlope_line 2 x⟩

end RealityCheck.WaveEquation
