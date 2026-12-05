import RealityCheck.Basic

/-!
# A shared kit: special relativity on a line, in rationals

Velocities are named by their Doppler factor D ≥ 0 (Bondi's k-calculus, 1964): D = 1 is rest, D = 0 is light
going one way, and two velocities compose by multiplying their factors. Speed is |D² − 1|/(D² + 1) and a moving
clock runs at 2D/(D² + 1), so every quantity stays rational. Displacements are written in light-cone coordinates
(u, w) = (t + x, t − x); a boost by D sends them to (D·u, w/D), keeps the interval −u·w, and an influence is a
displacement inside or on the forward light cone (u ≥ 0 and w ≥ 0).

`kin` is that model as a Reality Check kinematics kit, with c = 1 (`consts`), and `l1`, `l2`, `l4`, `l5` prove
targets L1, L2, L4 and L5 for it. A history here is a forward displacement along which something can travel, so L2
says only that boosts keep the light cone: a theory with richer histories has to prove L2 for those. On one line
there are no spatial rotations, so L3 (four dimensions) and L6 (Thomas's rotation) can't be met here.

Known mathematics (Einstein 1905; Minkowski 1908; Bondi 1964). Citing the kit doesn't meet a target for another
theory: a theory meets one only by handing over its own pieces and proving the goal for them. A theory whose pieces
are these (special relativity, say) can use the kit's model and proofs directly; a theory that builds the same
pieces its own way can copy the proofs.
-/

namespace RealityCheck.Lorentz


/-- Size of a number. -/
def mag (x : Rat) : Rat := if x < 0 then -x else x

/-- A velocity named by its Doppler factor D ≥ 0 (Bondi's k): its lift is D², and its speed, in units of light, is
|D² − 1|/(D² + 1). -/
def speed (D : Rat) : Rat := mag ((D * D - 1) / (D * D + 1))

/-- The moving clock's rate against a resting one: 2D/(D² + 1), 1/γ. -/
def rate (D : Rat) : Rat := 2 * D / (D * D + 1)

theorem sq_nn (r : Rat) : 0 ≤ r * r := by
  rcases (@Rat.le_total 0 r) with h | h
  · exact Rat.mul_nonneg h h
  · have h1 : 0 ≤ -r := by grind
    have := Rat.mul_nonneg h1 h1
    grind

theorem den_pos (D : Rat) : 0 < D * D + 1 := by have := sq_nn D; grind

theorem mag_sq (x : Rat) : mag x * mag x = x * x := by unfold mag; split <;> grind

theorem speed_eq (D : Rat) : speed D = mag ((D * D - 1) / (D * D + 1)) := by
  rfl

theorem cancel (x y d : Rat) (hd : d ≠ 0) (h : x * d = y * d) : x = y := by
  have h2 : (x - y) * d = 0 := by grind
  cases Rat.mul_eq_zero.mp h2 with
  | inl a => grind
  | inr a => exact absurd a hd

/-- The speed squared, times (D² + 1)², is (D² − 1)². -/
theorem speed_sq (D : Rat) :
    speed D * speed D * ((D * D + 1) * (D * D + 1)) = (D * D - 1) * (D * D - 1) := by
  rw [speed_eq, mag_sq]
  have := den_pos D
  have hm : (D * D - 1) / (D * D + 1) * (D * D + 1) = D * D - 1 := Rat.div_mul_cancel (by grind)
  generalize (D * D - 1) / (D * D + 1) = q at hm ⊢
  calc q * q * ((D * D + 1) * (D * D + 1)) = (q * (D * D + 1)) * (q * (D * D + 1)) := by grind
    _ = (D * D - 1) * (D * D - 1) := by rw [hm]

theorem lt_one_iff (n p q : Rat) (hp : 0 < p) (h : q * p = n) : q < 1 ↔ n < p := by
  constructor
  · intro hq; have := Rat.mul_lt_mul_of_pos_right hq hp; grind
  · intro hn
    by_cases hq1 : q = 1
    · subst hq1; grind
    · rcases (@Rat.le_total q 1) with h1 | h1
      · grind
      · have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp); grind

theorem neg_one_lt_iff (n p q : Rat) (hp : 0 < p) (h : q * p = n) : -1 < q ↔ -p < n := by
  have := lt_one_iff (-n) p (-q) hp (by grind)
  constructor
  · intro hq; have := this.mp (by grind); grind
  · intro hn; have := this.mpr (by grind); grind

theorem frac_mul (D : Rat) : (D * D - 1) / (D * D + 1) * (D * D + 1) = D * D - 1 := by
  have := den_pos D
  exact Rat.div_mul_cancel (by grind)

theorem sq_pos_iff (D : Rat) (h : 0 ≤ D) : 0 < D * D ↔ 0 < D := by
  constructor
  · intro h2
    rcases (@Rat.le_total D 0) with h3 | h3
    · have : D = 0 := by grind
      subst this; grind
    · rcases (@Rat.le_total D 0) with h4 | h4
      · have : D = 0 := by grind
        subst this; grind
      · have : D ≠ 0 := by intro e; subst e; grind
        grind
  · intro h2; exact Rat.mul_pos h2 h2

/-- Below light exactly on the wall's near side. -/
theorem below_iff (D : Rat) (h : 0 ≤ D) : speed D < 1 ↔ 0 < D := by
  have hp := den_pos D
  have hm := frac_mul D
  have a := lt_one_iff _ _ _ hp hm
  have b := neg_one_lt_iff _ _ _ hp hm
  have c := sq_pos_iff D h
  rw [speed_eq]; unfold mag
  split
  · constructor
    · intro e; have := b.mp (by grind); exact c.mp (by grind)
    · intro e; have := b.mpr (by have := c.mpr e; grind); grind
  · constructor
    · intro e; have := a.mp e; exact c.mp (by grind)
    · intro e; exact a.mpr (by grind)

/-- Light speed exactly at the wall D = 0. -/
theorem light_iff_wall (D : Rat) (h : 0 ≤ D) : speed D = 1 ↔ D = 0 := by
  have hp := den_pos D
  have hm := frac_mul D
  have bl := below_iff D h
  constructor
  · intro e
    rcases (@Rat.le_total D 0) with h1 | h1
    · grind
    · rcases (@Rat.le_total 0 D) with h2 | h2
      · by_cases hz : D = 0
        · exact hz
        · have : 0 < D := by grind
          have := bl.mpr this; grind
      · grind
  · intro e; subst e
    rw [speed_eq]; unfold mag
    have : ((0:Rat) * 0 - 1) / (0 * 0 + 1) = -1 := by
      have := frac_mul 0; grind
    rw [this]; grind

/-- A moving clock below light runs at a positive rate. -/
theorem rate_pos (D : Rat) (h : 0 < D) : 0 < rate D := by
  unfold rate
  have hp := den_pos D
  have hm : 2 * D / (D * D + 1) * (D * D + 1) = 2 * D := Rat.div_mul_cancel (by grind)
  rcases (@Rat.le_total (2 * D / (D * D + 1)) 0) with h1 | h1
  · have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp); grind
  · rcases (@Rat.le_total (2 * D / (D * D + 1)) 0) with h2 | h2
    · have : 2 * D / (D * D + 1) = 0 := by grind
      rw [this] at hm; grind
    · by_cases hz : 2 * D / (D * D + 1) = 0
      · rw [hz] at hm; grind
      · grind

/-- The rate is slowed by γ: rate² = 1 − speed². -/
theorem rate_sq (D : Rat) : rate D * rate D = 1 - speed D * speed D := by
  have hp := den_pos D
  have hne : (D * D + 1) * (D * D + 1) ≠ 0 := by have := Rat.mul_pos hp hp; grind
  apply cancel _ _ _ hne
  have hs := speed_sq D
  have hr : rate D * (D * D + 1) = 2 * D := by unfold rate; exact Rat.div_mul_cancel (by grind)
  grind


theorem mag_nn (x : Rat) : 0 ≤ mag x := by unfold mag; split <;> grind

/-- Every speed off rest is positive: D² ≠ 1 gives speed D > 0. -/
theorem speed_pos (D : Rat) (h : D * D ≠ 1) : 0 < speed D := by
  have hs := speed_sq D
  have hn : 0 ≤ speed D := by unfold speed; exact mag_nn _
  cases Classical.em (speed D = 0) with
  | inl h0 =>
    rw [h0] at hs
    have : (D * D - 1) * (D * D - 1) = 0 := by grind
    cases Rat.mul_eq_zero.mp this with
    | inl a => exact absurd (by grind) h
    | inr a => exact absurd (by grind) h
  | inr h0 => grind


/-! ## The model -/

/-- A velocity, named by its Doppler factor D ≥ 0. -/
structure Vel where
  D : Rat
  nonneg : 0 ≤ D

/-- A displacement in light-cone coordinates: u = t + x, w = t − x. -/
structure Disp where
  u : Rat
  w : Rat

/-- Boost a displacement by a velocity's Doppler factor: (u, w) ↦ (D·u, w/D). -/
def boostD (v : Vel) (d : Disp) : Disp := ⟨v.D * d.u, d.w / v.D⟩

/-- Inside or on the forward light cone. -/
def forward (d : Disp) : Prop := 0 ≤ d.u ∧ 0 ≤ d.w

def smulD (r : Rat) (d : Disp) : Disp := ⟨r * d.u, r * d.w⟩
def timeOf (d : Disp) : Rat := (d.u + d.w) / 2
def distOf (d : Disp) : Rat := mag (d.u - d.w) / 2
def intervalOf (d : Disp) : Rat := -(d.u * d.w)

def consts : Constants ratScalars := { c := 1, hbar := 1, kB := 1 }

def kin : Kinematics ratScalars where
  Vel := Vel
  add u v := ⟨u.D * v.D, Rat.mul_nonneg u.nonneg v.nonneg⟩
  speed v := speed v.D
  clockRate v := rate v.D
  Disp := Disp
  dadd a b := ⟨a.u + b.u, a.w + b.w⟩
  smul := smulD
  time := timeOf
  dist := distOf
  interval := intervalOf
  influences := forward
  boost := boostD
  History := Disp
  allowed := forward
  boostHistory := boostD

def model : Model := { consts := some consts, kin := some kin }

/-- A boost keeps the interval. -/
theorem boost_keeps_interval (v : Vel) (h : 0 < v.D) (d : Disp) :
    kin.interval (boostD v d) = kin.interval d := by
  show intervalOf (boostD v d) = intervalOf d
  unfold intervalOf boostD; simp only
  have : d.w / v.D * v.D = d.w := Rat.div_mul_cancel (by grind)
  grind

theorem div_nonneg' (a b : Rat) (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hm : a / b * b = a := Rat.div_mul_cancel (by grind)
  rcases (@Rat.le_total 0 (a / b)) with h | h
  · exact h
  · by_cases ha0 : a = 0
    · subst ha0; grind
    · have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
      have : a ≤ 0 := by grind
      exact absurd (by grind : a = 0) ha0

/-- L1: light has one speed, slower speeds exist, and composing keeps light at light and slow below it. -/
theorem l1 : Statement .L1 model := by
  show Goals.L1 consts kin
  refine ⟨show (0:Rat) < 1 by grind, ⟨⟨0, by grind⟩, ?_⟩, ⟨⟨2, by grind⟩, ?_⟩, ?_, ?_⟩
  · exact (light_iff_wall 0 (by grind)).mpr rfl
  · exact ⟨speed_pos 2 (by grind), (below_iff 2 (by grind)).mpr (by grind)⟩
  · intro u v _ hv
    have hv0 : v.D = 0 := (light_iff_wall v.D v.nonneg).mp hv
    show speed (u.D * v.D) = 1
    rw [hv0, Rat.mul_zero]
    exact (light_iff_wall 0 (by grind)).mpr rfl
  · intro u v hu hv
    have hu0 := (below_iff u.D u.nonneg).mp hu
    have hv0 := (below_iff v.D v.nonneg).mp hv
    exact (below_iff (u.D * v.D) (Rat.mul_nonneg u.nonneg v.nonneg)).mpr (Rat.mul_pos hu0 hv0)

/-- L2: a boost below light keeps the forward light cone, and a boost by D = 2 moves (1, 1) to (2, 1/2). -/
theorem l2 : Statement .L2 model := by
  show Goals.L2 consts kin
  refine ⟨?_, ⟨⟨2, by grind⟩, ⟨1, 1⟩, ?_, ?_, ?_⟩⟩
  · intro v h hv hh
    have hD := (below_iff v.D v.nonneg).mp hv
    exact ⟨Rat.mul_nonneg v.nonneg hh.1, div_nonneg' _ _ hh.2 hD⟩
  · exact (below_iff 2 (by grind)).mpr (by grind)
  · exact ⟨by grind, by grind⟩
  · intro e
    have := congrArg Disp.u e
    simp [kin, boostD] at this

/-- L4: every influence goes forward in time and no farther than light goes, and (1, 1), one tick at rest, is one. -/
theorem l4 : Statement .L4 model := by
  show Goals.L4 consts kin
  refine ⟨?_, ⟨⟨1, 1⟩, ⟨by grind, by grind⟩, ?_⟩⟩
  · intro d hd
    have h1 := hd.1; have h2 := hd.2
    show 0 ≤ timeOf d ∧ distOf d ≤ 1 * timeOf d
    unfold timeOf distOf
    have e1 : (d.u + d.w) / 2 * 2 = d.u + d.w := Rat.div_mul_cancel (by grind)
    have e2 : mag (d.u - d.w) / 2 * 2 = mag (d.u - d.w) := Rat.div_mul_cancel (by grind)
    have hm : mag (d.u - d.w) ≤ d.u + d.w := by unfold mag; split <;> grind
    constructor <;> grind
  · show (0:Rat) < timeOf ⟨1, 1⟩
    unfold timeOf; simp only
    have : ((1:Rat) + 1) / 2 * 2 = 1 + 1 := Rat.div_mul_cancel (by grind)
    grind

/-- L5: a clock moving below light ticks at a positive rate r with r²c² = c² − v². -/
theorem l5 : Statement .L5 model := by
  show Goals.L5 consts kin
  intro v hv
  have hv0 := (below_iff v.D v.nonneg).mp hv
  refine ⟨rate_pos v.D hv0, ?_⟩
  show rate v.D * rate v.D * (1 * 1) = 1 * 1 - speed v.D * speed v.D
  rw [rate_sq]; grind

end RealityCheck.Lorentz
