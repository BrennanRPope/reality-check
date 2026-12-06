import RealityCheck.Basic
import RealityCheck.Lorentz
import RealityCheck.FourMomentum
import RealityCheck.Light

/-!
# Special relativity with Maxwell's electromagnetism (1905): a first-pass answer sheet

Einstein's special relativity with Maxwell's electromagnetism. Sources: Einstein, "Zur Elektrodynamik bewegter
Körper" (1905); Bailey et al. (1977); Jackson, Classical Electrodynamics (3rd ed., 1998).

A first pass, written Dec 3, 2026, to show how far a past theory got under the same rule as any other
Corrections welcome.
Only a target proved in Lean counts as met. On a line, with velocities named by their Doppler factor, the pieces
below meet L1, L2, L4 and L5 (Dec 5, 2026), using the shared kit RealityCheck.Lorentz's algebra. On Dec 6, 2026
they also meet L7 (a body at rest giving off light, with the kit RealityCheck.FourMomentum), F1 (Maxwell's forces
and light's speed from his equations, with the kit RealityCheck.Light), T4, and C1 to C3 (a free body crossing
from one half of space to the other, a thin model: nothing interacts). C4 stays "in the literature, not yet in
Lean", which doesn't count. Speeds and distances are handed over squared. On one line a history is a forward displacement, so L2 says only that boosts keep
the light cone, and L4 and L5 hold for these pieces almost by how they are defined; rotations are absent, so L3
can't be met here.

Domains: spacetime and motion, and light and electromagnetism. The 1905 paper claims how moving frames
relate and how Maxwell's light fits them; it has no gravity and no quanta.
-/

namespace Theories

open RealityCheck

/-! ## Special relativity's own pieces, on a line

Velocities named by their Doppler factor and displacements in light-cone coordinates, with the shared kit
RealityCheck.Lorentz's algebra. These are the theory's starting points (Einstein's two postulates on a line), handed
over here, not in the kit, so citing the kit gives no theory a score. -/

namespace SR

open RealityCheck.Lorentz


/-- A velocity, named by its Doppler factor D ≥ 0. -/
structure Vel where
  D : Rat
  nonneg : 0 ≤ D

def consts : Constants ratScalars := { c := 1, hbar := 1, kB := 1, year := 1 }

/-- Displacements are the kit's light-cone pairs (u, w) = (t + x, t − x); a boost by D sends them to (D·u, w/D).
Speeds and distances are handed over squared, as the kit asks; a history is one displacement. -/
def kin : Kinematics ratScalars where
  Vel := Vel
  add u v := ⟨u.D * v.D, Rat.mul_nonneg u.nonneg v.nonneg⟩
  speedSq v := speed v.D * speed v.D
  clockRate v := rate v.D
  Disp := LC
  dadd := LC.add
  smul := LC.smul
  time := LC.time
  distSq d := LC.dist d * LC.dist d
  interval := LC.interval
  influences := LC.forward
  boost v := LC.boost v.D
  History := LC
  steps h := [h]
  allowed := LC.forward
  boostHistory v := LC.boost v.D

/-! ### More of the theory's pieces (Dec 6, 2026)

**A body at rest giving off light (L7).** A body of mass M at rest gives off two equal flashes back to back, of
total energy E < M. Energy and momentum are conserved, so what is left has the body's energy and momentum less the
light's (the kit RealityCheck.FourMomentum): it stays at rest, and its mass is M − E. That is Einstein's 1905
argument; with c = 1 the mass lost times c² is the energy given off, exactly.

**A free body crossing from one half of space to the other (C1 to C3, T4).** A body of mass m moving along x with
Doppler factor D, a distance y off the axis. It carries energy m(D + 1/D)/2 (γmc²), momentum m(D − 1/D)/2 (γmv)
and angular momentum r × p about the origin, and moves at (D² − 1)/(D² + 1) of light's speed. The two parts of the
system are the two halves of space, x < 0 and x ≥ 0: as the body crosses, energy, momentum and angular momentum
pass from one half to the other, and the totals stay. No interaction is modelled.

**Maxwell's forces and light (F1).** Gaussian units with the unit of time chosen so that c = 1: the electric force
constant ke = 1 and the magnetic one km = 1/c² = 1 (kit RealityCheck.Light). Light waves are the plane waves that
solve the source-free Faraday and Ampère–Maxwell equations; that their speed squared times km is ke is proved from
the two equations, not put in. -/

/-- A process: a body of mass M at rest gives off flashes of total energy E, with 0 < E < M. -/
structure Emit where
  M : Rat
  E : Rat
  pos : 0 < E
  below : E < M

/-- The energy carried off by the two flashes. -/
def energyOut (p : Emit) : Rat :=
  FourMomentum.energy (FourMomentum.flashRight (p.E / 2)) + FourMomentum.energy (FourMomentum.flashLeft (p.E / 2))

/-- The energy of what is left, which is at rest (`FourMomentum.emit_rest`), so this is its mass. -/
def massAfter (p : Emit) : Rat := FourMomentum.energy (FourMomentum.emit p.M p.E)

def emission : Emission ratScalars where
  Process := Emit
  massBefore p := p.M
  energyOut := energyOut
  massAfter := massAfter

/-- A free body: where it is (x along the line, y off it), its Doppler factor and its mass. -/
structure Body where
  x : Rat
  y : Rat
  D : Rat
  m : Rat
  D_pos : 0 < D
  m_pos : 0 < m

/-- Its energy and momentum along x. -/
def Body.E (b : Body) : Rat := FourMomentum.energy (FourMomentum.body b.m b.D)
def Body.p (b : Body) : Rat := FourMomentum.momentum (FourMomentum.body b.m b.D)

/-- Free motion: x grows at the velocity (D² − 1)/(D² + 1). -/
def Body.evolve (t : Rat) (b : Body) : Body := ⟨b.x + vel b.D * t, b.y, b.D, b.m, b.D_pos, b.m_pos⟩

/-- What the body carries, counted in the half of space it is in: part 0 is x < 0, part 1 is x ≥ 0. -/
def inPart (i : Fin 2) (b : Body) (a : Rat) : Rat := if (i = 0) = (b.x < 0) then a else 0

def conserved : Conserved ratScalars where
  Sys := Body
  evolve := Body.evolve
  energyOf i b := inPart i b b.E
  momentumOf i b j := inPart i b (if j = 0 then b.p else 0)
  -- r × p with r = (x, y, 0) and p = (p, 0, 0): only the z part, −y·p, is not zero.
  angMomOf i b j := inPart i b (if j = 2 then -(b.y * b.p) else 0)

/-- The evolution step for T4: one unit of time of the same free motion. -/
def thermo : Thermo ratScalars where
  Micro := Body
  step := Body.evolve 1
  micros := []
  cell := fun _ => 0
  startCell := 0
  eraseHeat := fun _ => (0 : Rat)

/-- Light waves: Maxwell's plane waves with ke = km = 1. -/
abbrev LightWave := Light.PlaneWave 1 1

/-- Only the electromagnetic pieces of the particle kit are filled: the forces and light. The theory has no
quanta, so everything else is empty or false. -/
def quanta : Quanta ratScalars where
  Amp := Rat
  real := fun x => x
  normSq := fun x => x * x
  i := 0
  State := Unit
  szero := ()
  sadd := fun _ _ => ()
  ssmul := fun _ _ => ()
  inner := fun _ _ => 0
  Obs := Empty
  Outcome := Empty
  prob := fun o => nomatch o
  after := fun o => nomatch o
  spreadX := fun _ => (0 : Rat)
  spreadP := fun _ => (0 : Rat)
  fullTurn := fun s => s
  Pair := Unit
  pzero := ()
  both := fun _ _ => ()
  swap := fun p => p
  PairObs := Empty
  expect := fun o => nomatch o
  Kind := Unit
  kindOf := fun _ => ()
  restMass := fun _ => (0 : Rat)
  mass := fun _ => (0 : Rat)
  charge := fun _ => (0 : Rat)
  baryon := fun _ => 0
  spin2 := fun _ => 0
  anti := fun k => k
  photon := ()
  free := fun _ => False
  composite := fun _ => False
  colourless := fun _ => False
  quark := fun _ => False
  carrier := fun _ => False
  decays := fun _ => []
  survival := fun _ _ => (0 : Rat)
  becomes := fun _ _ => False
  coulomb := Light.coulomb 1
  ampere := Light.ampere 1
  Wave := LightWave
  waveSpeed := fun w => w.s
  weakL := fun _ => (0 : Rat)
  weakR := fun _ => (0 : Rat)
  weakStrength := (0 : Rat)
  strongCoupling := fun _ => (0 : Rat)
  yukawa := fun _ => (0 : Rat)
  hydrogenLevel := fun _ => (0 : Rat)
  boundEnergy := fun _ => False
  SetA := Empty
  SetB := Empty
  joint := fun a => nomatch a

def model : Model :=
  { consts := some consts, kin := some kin, emission := some emission, conserved := some conserved,
    thermo := some thermo, quanta := some quanta }

/-! Squares and speeds: a speed is not negative, so comparing squares is comparing speeds. -/

theorem speed_nn (D : Rat) : 0 ≤ speed D := mag_nn _

theorem sq_lt_sq' {a b : Rat} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have : 0 < (b - a) * (b + a) := Rat.mul_pos (by grind) (by grind)
  grind

theorem sq_lt_one {s : Rat} (h0 : 0 ≤ s) : s * s < 1 * 1 ↔ s < 1 := by
  constructor
  · intro h
    have : s < 1 ∨ s = 1 ∨ 1 < s := by grind
    rcases this with h1 | h1 | h1
    · exact h1
    · rw [h1] at h; grind
    · have := sq_lt_sq' (show (0:Rat) ≤ 1 by grind) h1; grind
  · intro h; exact sq_lt_sq' h0 h

theorem sq_eq_one {s : Rat} (h0 : 0 ≤ s) : s * s = 1 * 1 ↔ s = 1 := by
  constructor
  · intro h
    have : s < 1 ∨ s = 1 ∨ 1 < s := by grind
    rcases this with h1 | h1 | h1
    · have := sq_lt_sq' h0 h1; grind
    · exact h1
    · have := sq_lt_sq' (show (0:Rat) ≤ 1 by grind) h1; grind
  · intro h; rw [h]

theorem below {v : Vel} (h : kin.speedSq v < consts.c * consts.c) : 0 < v.D :=
  (below_iff v.D v.nonneg).mp ((sq_lt_one (speed_nn v.D)).mp h)

theorem below_of {D : Rat} (h0 : 0 ≤ D) (h : 0 < D) : speed D * speed D < 1 * 1 :=
  (sq_lt_one (speed_nn D)).mpr ((below_iff D h0).mpr h)

/-- A boost keeps the interval. -/
theorem boost_keeps_interval (v : Vel) (h : 0 < v.D) (d : LC) :
    kin.interval (kin.boost v d) = kin.interval d :=
  LC.boost_interval v.D (by grind) d

/-- L1: light has one speed, slower speeds exist, composing keeps light at light and slow below it, and two
boosts by D = 2 compose to D = 4, faster than either (3/5 and 3/5 make 15/17). -/
theorem l1 : Statement .L1 model := by
  show Goals.L1 consts kin
  refine ⟨show (0:Rat) < 1 by grind, ⟨⟨0, by grind⟩, ?_⟩, ⟨⟨2, by grind⟩, ?_⟩, ?_, ?_,
    ⟨⟨2, by grind⟩, ⟨2, by grind⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact (sq_eq_one (speed_nn 0)).mpr ((light_iff_zero 0 (by grind)).mpr rfl)
  · exact ⟨Rat.mul_pos (speed_pos 2 (by grind)) (speed_pos 2 (by grind)), below_of (by grind) (by grind)⟩
  · intro u v _ hv
    have hv0 : v.D = 0 := (light_iff_zero v.D v.nonneg).mp ((sq_eq_one (speed_nn v.D)).mp hv)
    show speed (u.D * v.D) * speed (u.D * v.D) = 1 * 1
    rw [hv0, Rat.mul_zero]
    exact (sq_eq_one (speed_nn 0)).mpr ((light_iff_zero 0 (by grind)).mpr rfl)
  · intro u v hu hv
    exact below_of (Rat.mul_nonneg u.nonneg v.nonneg) (Rat.mul_pos (below hu) (below hv))
  · exact below_of (by grind) (by grind)
  · exact below_of (by grind) (by grind)
  · exact sq_lt_sq' (speed_nn 2) (speed_lt_speed 2 (2 * 2) (by grind) (by grind))
  · exact sq_lt_sq' (speed_nn 2) (speed_lt_speed 2 (2 * 2) (by grind) (by grind))

/-- L2: the interval is distance² − c²·time² and a boost below light keeps it; the boost by D = 2 changes the
time of (1, 0); the boost by 1/D undoes the boost by D; a boost keeps the forward light cone; (−1, −1), one tick
backward, is not allowed; and a boost by D = 2 moves (1, 1) to (2, 1/2). -/
theorem l2 : Statement .L2 model := by
  show Goals.L2 consts kin
  refine ⟨show (0:Rat) < 1 by grind, fun d => LC.interval_eq d, ?_, ⟨⟨2, by grind⟩, ⟨1, 0⟩, ?_, ?_⟩, ?_, ?_,
    fun _ _ _ => rfl, ⟨⟨-1, -1⟩, ?_⟩, ⟨⟨2, by grind⟩, ⟨1, 1⟩, ?_, ?_, ?_⟩⟩
  · intro v d hv
    exact boost_keeps_interval v (below hv) d
  · exact below_of (by grind) (by grind)
  · show ¬ (LC.time (LC.boost 2 ⟨1, 0⟩) = LC.time ⟨1, 0⟩)
    decide +kernel
  · intro v hv
    have hD := below hv
    have hi := inv_pos' v.D hD
    exact ⟨⟨1 / v.D, Rat.le_of_lt hi⟩, below_of (Rat.le_of_lt hi) hi,
      fun d => LC.boost_inv v.D (by grind) d, fun h => LC.boost_inv v.D (by grind) h⟩
  · intro v h hv hh
    exact LC.boost_forward v.D (below hv) h hh
  · intro hf
    have : (0:Rat) ≤ -1 := hf.1
    grind
  · exact below_of (by grind) (by grind)
  · exact ⟨by grind, by grind⟩
  · intro e
    have := congrArg LC.u e
    simp [kin, LC.boost] at this

theorem big8 : ratOfInt (10^8) = 100000000 := by decide +kernel

theorem sq_le_sq' {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have : 0 ≤ (b - a) * (b + a) := Rat.mul_nonneg (by grind) (by grind)
  grind

/-- L4: every influence goes forward in time and no farther than light goes; (1, 0), a flash of light, is an
influence that takes time 1/2 and covers distance 1/2; and a boost below light keeps the forward cone. -/
theorem l4 : Statement .L4 model := by
  show Goals.L4 consts kin
  refine ⟨show (0:Rat) < 1 by grind, fun d hd => ?_, ⟨⟨1, 0⟩, ⟨by grind, by grind⟩, ?_, ?_⟩, ?_⟩
  · have hc := LC.forward_causal d hd
    refine ⟨hc.1, ?_⟩
    have h1 : LC.dist d * LC.dist d ≤ LC.time d * LC.time d :=
      sq_le_sq' (show (0:Rat) ≤ LC.dist d by have := LC.two_dist d; have := mag_nn (d.u - d.w); grind)
        (by have := hc.2; grind)
    have h2 := sq_nn (LC.time d)
    show LC.dist d * LC.dist d * ratOfInt (10^8) ≤ (ratOfInt (10^8) + 1) * (1 * 1) * (LC.time d * LC.time d)
    rw [big8]
    grind
  · show (0:Rat) < LC.time ⟨1, 0⟩
    have := LC.two_time ⟨1, 0⟩; simp only at this; grind
  · show LC.dist ⟨1, 0⟩ * LC.dist ⟨1, 0⟩ = 1 * 1 * (LC.time ⟨1, 0⟩ * LC.time ⟨1, 0⟩)
    decide +kernel
  · intro v d hv hd
    exact LC.boost_forward v.D (below hv) d hd

theorem tol_nn : (0:Rat) ≤ 5 * (1 * 1) / ratOfInt (10^9) := ratLe _ _ (by decide +kernel)

theorem near_of_eq {x y tol : Rat} (e : x = y) (h : 0 ≤ tol) : @Near ratScalars x y tol := by
  subst e
  exact ⟨show x - x ≤ tol by grind, show x - x ≤ tol by grind⟩

/-- On a line, a displacement with no space part has u = w. -/
theorem no_dist {d : LC} (h : LC.dist d * LC.dist d = 0) : d.u = d.w := by
  have h0 : LC.dist d = 0 := by
    rcases Rat.mul_eq_zero.mp h with h | h <;> exact h
  have h2 := LC.two_dist d
  rw [h0] at h2
  have hm : mag (d.u - d.w) = 0 := by grind
  unfold mag at hm
  split at hm <;> grind

/-- L5: D = 7/5 is a clock at 0.324c; a clock moving below light ticks at a positive rate r with r²c² = c² − v²
exactly (so inside the measured window); and r is what boosts give: a tick of a resting clock, boosted, lasts
1/r times as long. -/
theorem l5 : Statement .L5 model := by
  show Goals.L5 consts kin
  refine ⟨show (0:Rat) < 1 by grind, ⟨⟨7 / 5, ratLe _ _ (by decide +kernel)⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ratLe _ _ (by decide +kernel)
  · exact ratLe _ _ (by decide +kernel)
  · intro v hv
    exact rate_pos v.D (below hv)
  · intro v _ _
    have e : rate v.D * rate v.D * (1 * 1) = 1 * 1 - speed v.D * speed v.D := by rw [rate_sq]; grind
    exact near_of_eq e tol_nn
  · intro v d hv hd
    have hD := below hv
    have huw := no_dist hd
    show LC.time (LC.boost v.D d) * rate v.D = LC.time d
    have h1 : LC.time (LC.boost v.D d) * 2 = v.D * d.u + d.w / v.D := LC.two_time (LC.boost v.D d)
    have h2 := LC.two_time d
    have hden := den_pos v.D
    have hr : rate v.D * (v.D * v.D + 1) = 2 * v.D := Rat.div_mul_cancel (by grind)
    have ha : d.w / v.D * v.D = d.w := Rat.div_mul_cancel (by grind)
    generalize LC.time (LC.boost v.D d) = T' at *
    generalize LC.time d = T at *
    generalize rate v.D = r at *
    generalize d.w / v.D = a at *
    apply cancel _ _ (2 * (v.D * v.D + 1)) (by grind)
    grind

/-! ### L7, F1, C1 to C3, T4 -/

/-- L7: a body at rest that gives off light of energy E > 0 stays at rest and loses mass E (with c = 1): the mass
lost times c² is the energy, exactly, so inside the measured window. -/
theorem l7 : Statement .L7 model := by
  show Goals.L7 consts emission
  have hout : ∀ p : Emit, energyOut p = p.E := fun p => (FourMomentum.emit_light p.E).1
  have hafter : ∀ p : Emit, massAfter p = p.M - p.E := fun p => (FourMomentum.emit_rest p.M p.E).2
  refine ⟨show (0:Rat) < 1 by grind, ⟨(⟨2, 1, by decide, by decide⟩ : Emit), ?_⟩, fun (p : Emit) _ => ?_⟩
  · show (0:Rat) < energyOut ⟨2, 1, by decide, by decide⟩
    rw [hout]; decide +kernel
  · have e : (energyOut p - (p.M - massAfter p) * (1 * 1)) = (0:Rat) := by
      rw [hout, hafter]; grind
    have hE : (0:Rat) < energyOut p := by rw [hout]; exact p.pos
    show -(102 * energyOut p) ≤ (energyOut p - (p.M - massAfter p) * (1 * 1)) * ratOfInt (10^8) ∧
      (energyOut p - (p.M - massAfter p) * (1 * 1)) * ratOfInt (10^8) ≤ 74 * energyOut p
    rw [e]
    constructor <;> grind

/-- A light wave moves at exactly 1, the speed c. -/
theorem wave_speed (w : LightWave) : w.s = 1 := by
  have h := w.speed_sq
  have hs := w.forward
  have h2 : (w.s - 1) * (w.s + 1) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h2 with h3 | h3 <;> grind

theorem near_self (x tol : Rat) (h : 0 ≤ tol) : @Near ratScalars x x tol :=
  ⟨show x - x ≤ tol by grind, show x - x ≤ tol by grind⟩

/-- F1: Coulomb's force times r² is ke·q₁q₂ and Ampère's force per length times r is 2·km·i₁i₂ at every distance;
light waves exist; and every one moves at a speed whose square times km is ke (from Faraday's and the
Ampère–Maxwell equations), which is c. -/
theorem f1 : Statement .F1 model := by
  show Goals.F1 consts quanta
  refine ⟨show (0:Rat) < 1 by grind, 1, 1, 1, 1, 10, by grind, by grind, by grind, by grind, by grind,
    fun (q₁ q₂ r : Rat) _ _ hr _ => ?_, fun (i₁ i₂ r : Rat) hr _ => ?_,
    ⟨Light.PlaneWave.ofSpeed 1 1 1 (by decide +kernel) (by decide +kernel), trivial⟩, fun (w : LightWave) => ?_⟩
  · have hr' : (1:Rat) ≤ r := hr
    have hr0 : r ≠ 0 := fun e => absurd (e ▸ hr') (by decide)
    show Near (sc := ratScalars) (Light.coulomb 1 q₁ q₂ r * (r * r) : Rat) (1 * q₁ * q₂ : Rat)
      (3 * 1 * (q₁ * q₁ + q₂ * q₂) / ratOfInt (10^15) : Rat)
    rw [Light.coulomb_mul _ _ _ _ hr0]
    refine near_self _ _ ?_
    have := Light.sq_nn q₁; have := Light.sq_nn q₂
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (by decide +kernel)
  · have hr' : (1:Rat) ≤ r := hr
    have hr0 : r ≠ 0 := fun e => absurd (e ▸ hr') (by decide)
    exact Light.ampere_mul 1 i₁ i₂ r hr0
  · have hs := wave_speed w
    show Near (sc := ratScalars) (w.s * w.s * 1 : Rat) (1 : Rat) (1 / ratOfInt (10^4) : Rat) ∧
      Near (sc := ratScalars) (w.s : Rat) (1 : Rat) (1 / ratOfInt (10^8) : Rat)
    rw [hs]
    rw [show (1 : Rat) * 1 * 1 = 1 by grind]
    exact ⟨near_self 1 (1 / ratOfInt (10^4)) (by decide +kernel), near_self 1 (1 / ratOfInt (10^8)) (by decide +kernel)⟩

theorem body_flow0 (b : Body) : Body.evolve 0 b = b := by
  cases b; simp only [Body.evolve, Body.mk.injEq]; grind

theorem body_flow (a c : Rat) (b : Body) : Body.evolve (a + c) b = Body.evolve a (Body.evolve c b) := by
  cases b; simp only [Body.evolve, Body.mk.injEq]; grind

theorem flow : conserved.flow := ⟨body_flow0, fun a c b _ _ => body_flow a c b⟩

/-- Whatever the body carries, the two halves together hold all of it. -/
theorem inPart_total (b : Body) (a : Rat) : inPart 0 b a + inPart 1 b a = a := by
  unfold inPart
  by_cases h : b.x < 0
  · simp [h]; grind
  · simp [h]; grind

/-- A body two units left of the origin, a unit off the axis, moving right with D = 2 (3/5 of light's speed), and
one at rest. -/
def mover : Body := ⟨-1, 1, 2, 1, by decide, by decide⟩
def still : Body := ⟨-1, 1, 1, 1, by decide, by decide⟩

theorem mover_E : mover.E = 5 / 4 := by decide +kernel
theorem mover_p : mover.p = 3 / 4 := by decide +kernel
theorem still_E : still.E = 1 := by decide +kernel
theorem still_p : still.p = 0 := by decide +kernel
theorem mover_crosses : ¬ ((Body.evolve 2 mover).x < 0) := by decide +kernel
theorem mover_left : mover.x < 0 := by decide +kernel

theorem c1 : Statement .C1 model := by
  show Goals.C1 conserved
  refine ⟨flow, fun (t : Rat) (b : Body) => ?_, ⟨mover, still, ?_⟩, ⟨2, mover, ?_⟩⟩
  · show inPart 0 (Body.evolve t b) (Body.evolve t b).E + inPart 1 (Body.evolve t b) (Body.evolve t b).E
      = inPart 0 b b.E + inPart 1 b b.E
    rw [inPart_total, inPart_total]; rfl
  · show inPart 0 mover mover.E + inPart 1 mover mover.E ≠ inPart 0 still still.E + inPart 1 still still.E
    rw [inPart_total, inPart_total, mover_E, still_E]; decide +kernel
  · show inPart 0 (Body.evolve 2 mover) (Body.evolve 2 mover).E ≠ inPart 0 mover mover.E
    have : (Body.evolve 2 mover).E = mover.E := rfl
    simp only [inPart, mover_crosses, mover_left, this, mover_E]; decide +kernel

theorem c2 : Statement .C2 model := by
  show Goals.C2 conserved
  refine ⟨flow, fun (t : Rat) (b : Body) (j : Fin 3) => ?_, ⟨mover, still, 0, ?_⟩, ⟨2, mover, 0, ?_⟩⟩
  · show inPart 0 (Body.evolve t b) (if j = 0 then (Body.evolve t b).p else 0) +
      inPart 1 (Body.evolve t b) (if j = 0 then (Body.evolve t b).p else 0)
      = inPart 0 b (if j = 0 then b.p else 0) + inPart 1 b (if j = 0 then b.p else 0)
    rw [inPart_total, inPart_total]; rfl
  · show inPart 0 mover (if (0 : Fin 3) = 0 then mover.p else 0) + inPart 1 mover (if (0 : Fin 3) = 0 then mover.p else 0)
      ≠ inPart 0 still (if (0 : Fin 3) = 0 then still.p else 0) + inPart 1 still (if (0 : Fin 3) = 0 then still.p else 0)
    rw [inPart_total, inPart_total]; simp only [ite_true, mover_p, still_p]; decide +kernel
  · show inPart 0 (Body.evolve 2 mover) (if (0 : Fin 3) = 0 then (Body.evolve 2 mover).p else 0)
      ≠ inPart 0 mover (if (0 : Fin 3) = 0 then mover.p else 0)
    have : (Body.evolve 2 mover).p = mover.p := rfl
    simp only [inPart, mover_crosses, mover_left, this, mover_p, ite_true]; decide +kernel

theorem c3 : Statement .C3 model := by
  show Goals.C3 conserved
  refine ⟨flow, fun (t : Rat) (b : Body) (j : Fin 3) => ?_, ⟨mover, still, 2, ?_⟩, ⟨2, mover, 2, ?_⟩⟩
  · show inPart 0 (Body.evolve t b) (if j = 2 then -((Body.evolve t b).y * (Body.evolve t b).p) else 0) +
      inPart 1 (Body.evolve t b) (if j = 2 then -((Body.evolve t b).y * (Body.evolve t b).p) else 0)
      = inPart 0 b (if j = 2 then -(b.y * b.p) else 0) + inPart 1 b (if j = 2 then -(b.y * b.p) else 0)
    rw [inPart_total, inPart_total]; rfl
  · show inPart 0 mover (if (2 : Fin 3) = 2 then -(mover.y * mover.p) else 0) +
      inPart 1 mover (if (2 : Fin 3) = 2 then -(mover.y * mover.p) else 0)
      ≠ inPart 0 still (if (2 : Fin 3) = 2 then -(still.y * still.p) else 0) +
      inPart 1 still (if (2 : Fin 3) = 2 then -(still.y * still.p) else 0)
    rw [inPart_total, inPart_total]; simp only [ite_true, mover_p, still_p]; decide +kernel
  · show inPart 0 (Body.evolve 2 mover) (if (2 : Fin 3) = 2 then -((Body.evolve 2 mover).y * (Body.evolve 2 mover).p) else 0)
      ≠ inPart 0 mover (if (2 : Fin 3) = 2 then -(mover.y * mover.p) else 0)
    have : (Body.evolve 2 mover).p = mover.p := rfl
    have hy : (Body.evolve 2 mover).y = mover.y := rfl
    simp only [inPart, mover_crosses, mover_left, this, hy, mover_p, ite_true]; decide +kernel

/-- T4: a unit of free motion is undone by running it for −1, and it moves a body that is not at rest. -/
theorem t4 : Statement .T4 model := by
  show Goals.T4 thermo
  refine ⟨⟨mover, ?_⟩, Body.evolve (-1), fun (b : Body) => ⟨?_, ?_⟩⟩
  · intro e
    have := congrArg Body.x e
    revert this; decide +kernel
  · show Body.evolve (-1) (Body.evolve 1 b) = b
    rw [← body_flow, show (-1 : Rat) + 1 = 0 by grind, body_flow0]
  · show Body.evolve 1 (Body.evolve (-1) b) = b
    rw [← body_flow, show (1 : Rat) + -1 = 0 by grind, body_flow0]

end SR

def specialRelativity : Theory := {
  name := "Special relativity with Maxwell's electromagnetism (1905)",
  domains := [.motion, .light],
  about := "Einstein's special relativity with Maxwell's electromagnetism, as in On the Electrodynamics of Moving Bodies (1905): one top speed, no preferred frame, slowed clocks and shortened rulers. It has no gravity and no quanta. Sources: Einstein (1905); Bailey et al. (1977) on muon time dilation; Jackson, Classical Electrodynamics.",
  model := SR.model,
  met := [⟨.L1, SR.l1⟩, ⟨.L2, SR.l2⟩, ⟨.L4, SR.l4⟩, ⟨.L5, SR.l5⟩, ⟨.L7, SR.l7⟩, ⟨.F1, SR.f1⟩, ⟨.T4, SR.t4⟩,
    ⟨.C1, SR.c1⟩, ⟨.C2, SR.c2⟩, ⟨.C3, SR.c3⟩],
  answers := [
  { id := "M1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M7", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M9", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M10", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M12", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M14", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F1", evidence := .proved, proofs := [``SR.f1, ``Light.PlaneWave.speed_sq],
    note := "Maxwell's electromagnetism, which the 1905 theory keeps. In Gaussian units with c = 1 (ke = 1, km = 1/c² = 1): Coulomb's force times r² is ke·q₁q₂ and Ampère's force per length times r is 2·km·i₁i₂, exactly; light waves are the plane waves that solve Faraday's and the Ampère–Maxwell equations, and Lean derives from those two equations that their speed squared times km is ke, so they move at c. The force laws are written in as Maxwell's formulas (deriving Coulomb's law from Gauss's law needs integrals over a sphere); the wave's speed is derived, on straight profiles moving along one line.",
    origin := "Maxwell, A Dynamical Theory of the Electromagnetic Field (1865); Einstein (1905); Jackson, Classical Electrodynamics (1998), appendix on units" },
  { id := "F2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G2", evidence := .notYet,
    note := "No gravity." },
  { id := "G3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G7", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G9", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G10", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G13", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G14", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "L1", evidence := .proved, proofs := [``SR.l1],
    note := "A starting postulate; on a line it follows in Lean from composing Doppler factors (Bondi's k-calculus)." },
  { id := "L2", evidence := .proved, proofs := [``SR.l2, ``SR.boost_keeps_interval],
    note := "A starting postulate. Proved on a line for histories that are forward displacements: a boost keeps the light cone and the interval. Fields and particles with richer histories would need their own proof." },
  { id := "L3", evidence := .forcedFit,
    note := "Three space directions and one time are assumed." },
  { id := "L4", evidence := .proved, proofs := [``SR.l4],
    note := "Nothing travels faster than light, so causes come first in every frame; an influence is a displacement inside or on the forward light cone (proved on a line)." },
  { id := "L5", evidence := .proved, proofs := [``SR.l5],
    note := "Time dilation, proved on a line (rate 2D/(D² + 1)); matched by muon lifetimes (Bailey et al. 1977)." },
  { id := "L7", evidence := .proved, proofs := [``SR.l7, ``FourMomentum.emit_rest, ``FourMomentum.emit_massSq],
    note := "A body of mass M at rest gives off two equal flashes back to back, of total energy E. Energy and momentum are conserved, so what is left is the body's energy and momentum less the light's: it stays at rest, and its mass (its energy at rest, whose square is E² − p²) is M − E. With c = 1 the mass lost times c² is the energy given off, exactly, so inside the measured window. A body's energy at rest being its mass is the theory's own (E = mc² for a body at rest, from how energy and momentum change between frames); the kit carries it as the light-cone form of energy and momentum.",
    origin := "Einstein (1905), 'Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig?'" },
  { id := "Q1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q2", evidence := .partly,
    note := "Waves interfere, but a classical wave can't explain single detected particles." },
  { id := "Q3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q7", evidence := .ruledOut,
    note := "Classical fields still give infinite light from hot bodies." },
  { id := "Q8", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q9", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q10", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q12", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T4", evidence := .proved, proofs := [``SR.t4, ``SR.body_flow],
    note := "Proved for a free body: a unit of its motion at (D² − 1)/(D² + 1) of light's speed is undone exactly by running it for −1, and a moving body moves. The field equations run backwards too (d'Alembert's step in the kit RealityCheck.Light), but this sheet hands over the body.",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
  { id := "T5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "C1", evidence := .proved, proofs := [``SR.c1],
    note := "Energy, including rest energy E = mc², is conserved. Proved for a free body, with the two halves of space as the two parts: the body carries energy m(D + 1/D)/2 (γmc²) from one half into the other as it crosses, and the total stays. A thin model: no interaction is modelled, so energy moves only by being carried. A relativistic interaction needs fields, and a charged body in Maxwell's field needs functions the rationals lack.",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
  { id := "C2", evidence := .proved, proofs := [``SR.c2],
    note := "Relativistic momentum m(D − 1/D)/2 (γmv) is conserved. Proved for the same free body crossing from one half of space to the other; the same thinness as C1: nothing interacts.",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
  { id := "C3", evidence := .proved, proofs := [``SR.c3],
    note := "Angular momentum is conserved. Proved for the same free body a unit off the axis: its angular momentum r × p about the origin passes from one half of space to the other as it crosses, and the total stays. The same thinness as C1: nothing interacts.",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
  { id := "C4", evidence := .established,
    note := "From Maxwell's equations: the divergence of the Ampère–Maxwell equation, with Gauss's law, gives the continuity equation, so charge is neither made nor lost. Not in Lean: the goal is about particle kinds and their decays, with a charged kind that never decays (the electron); the 1905 theory has a charge density, no list of kinds, and the electron's stability is not one of its results. Proving the continuity equation itself needs derivatives of fields, which core Lean lacks.",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
  { id := "K1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K3", evidence := .ruledOut,
    note := "The afterglow itself is outside the theory, but the blackbody curve the target asks for is not: classical fields share heat equally among their modes, which gives the Rayleigh–Jeans curve and endless light at high frequency, not the measured curve." },
  { id := "K4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K7", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N1", evidence := .forcedFit,
    note := "The charge is a measured input." },
  { id := "N2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N6", evidence := .notYet,
    note := "Says nothing about this." }
] }

end Theories
