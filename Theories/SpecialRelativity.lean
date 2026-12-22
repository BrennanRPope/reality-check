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
and light's speed from his equations, with the kit RealityCheck.Light), T4, and C1 to C3 (two bodies colliding
head-on; until the targets were tightened later that day, a free body crossing from one half of space to the other). C4 stays "in the literature, not yet in
Lean", which doesn't count. Speeds and distances are handed over squared. On one line a history is a forward displacement, so L2 says only that boosts keep
the light cone, and L4 and L5 hold for these pieces almost by how they are defined; rotations are absent, so L3
can't be met here.

Domains: spacetime and motion, and light and electromagnetism. The 1905 paper claims how moving frames
relate and how Maxwell's light fits them; it has no gravity and no quanta.
-/

namespace Theories

open RealityCheck RealityCheck.Constructive

/-! ## Special relativity's own pieces, on a line

Velocities named by their Doppler factor and displacements in light-cone coordinates, with the shared kit
RealityCheck.Lorentz's algebra. These are the theory's starting points (Einstein's two postulates on a line), handed
over here, not in the kit, so citing the kit gives no theory a score. -/

namespace SR

open RealityCheck.Lorentz


/-- A velocity, named by its Doppler factor D ≥ 0. -/
structure Vel where
  D : Fraction
  nonneg : 0 ≤ D

def consts : Constants fractionScalars := { c := 1, hbar := 1, kB := 1, year := 1 }

/-- Displacements are the kit's light-cone pairs (u, w) = (t + x, t − x); a boost by D sends them to (D·u, w/D).
Speeds and distances are handed over squared, as the kit asks; a history is one displacement. -/
def kin : Kinematics fractionScalars where
  Vel := Vel
  add u v := ⟨u.D * v.D, OrderedFieldFacts.mul_nonneg u.nonneg v.nonneg⟩
  speedSq v := speed v.D * speed v.D
  clockRate v := rate v.D
  Disp := LC Fraction
  dadd := LC.add
  smul := LC.smul
  time := LC.time
  distSq d := LC.dist d * LC.dist d
  interval := LC.interval
  influences := LC.forward
  boost v := LC.boost v.D
  History := LC Fraction
  steps h := [h]
  allowed := LC.forward
  boostHistory v := LC.boost v.D

/-! ### More of the theory's pieces (Dec 6, 2026)

**A body at rest giving off light (L7).** A body of mass M at rest gives off two equal flashes back to back, of
total energy E < M. Energy and momentum are conserved, so what is left has the body's energy and momentum less the
light's (the kit RealityCheck.FourMomentum): it stays at rest, and its mass is M − E. That is Einstein's 1905
argument; with c = 1 the mass lost times c² is the energy given off, exactly.

**Two bodies that collide (C1 to C3, T4).** Two bodies of masses m₁, m₂ on a line a distance y off the axis, each
with energy m(D + 1/D)/2 (γmc²), momentum m(D − 1/D)/2 (γmv) and angular momentum r × p about the origin; the
first catches up with the second and they bounce. An elastic collision on a line is a reflection in the frame
where the pair is at rest, and that the totals stay through it is proved, not put in. Each body alone keeps what
it carries, and in the collision energy, momentum and angular momentum pass from one to the other. (Until Dec 6,
2026 these were met by one free body crossing from one half of space to the other; the targets were tightened.)

**Maxwell's forces and light (F1).** Gaussian units with the unit of time chosen so that c = 1: the electric force
constant ke = 1 and the magnetic one km = 1/c² = 1 (kit RealityCheck.Light). Light waves are the plane waves that
solve the source-free Faraday and Ampère–Maxwell equations; that their speed squared times km is ke is proved from
the two equations, not put in. -/

/-- A process: a body of mass M at rest gives off flashes of total energy E, with 0 < E < M. -/
structure Emit where
  M : Fraction
  E : Fraction
  pos : 0 < E
  below : E < M

/-- The energy carried off by the two flashes. -/
def energyOut (p : Emit) : Fraction :=
  FourMomentum.energy (FourMomentum.flashRight (p.E / 2)) + FourMomentum.energy (FourMomentum.flashLeft (p.E / 2))

/-- The energy of what is left, which is at rest (`FourMomentum.emit_rest`), so this is its mass. -/
def massAfter (p : Emit) : Fraction := FourMomentum.energy (FourMomentum.emit p.M p.E)

def emission : Emission fractionScalars where
  Process := Emit
  massBefore p := p.M
  energyOut := energyOut
  massAfter := massAfter

/-! ### A collision: two bodies meet head-on and bounce (C1 to C3, T4)

Two bodies of masses m₁, m₂ move along a line at height y, the first (on the left, Doppler factor D₁) catching up
with the second (D₂ < D₁); they meet at time T. Their energies and momenta are light-cone pairs (u, w) = (m·D, m/D)
(the kit RealityCheck.FourMomentum). An elastic collision on a line reverses each body's momentum in the frame
where the two together are at rest, and in light-cone pairs that is (u, w) ↦ (w·U/W, u·W/U), where (U, W) is the
pair's total (`out_is_reflection`). So the collision is the interaction; that the totals stay through it is proved
below, not put in. The state is the incoming motion and the time now, so evolving is moving the time on. -/

open RealityCheck.Lorentz

structure Sys where
  m1 : Fraction
  m2 : Fraction
  D1 : Fraction
  D2 : Fraction
  y : Fraction
  T : Fraction
  τ : Fraction
  m1_pos : 0 < m1
  m2_pos : 0 < m2
  D2_pos : 0 < D2
  approach : D2 < D1

def Sys.inMom (s : Sys) : Fin 2 → LC Fraction
  | 0 => FourMomentum.body s.m1 s.D1
  | 1 => FourMomentum.body s.m2 s.D2
def Sys.U (s : Sys) : Fraction := (s.inMom 0).u + (s.inMom 1).u
def Sys.W (s : Sys) : Fraction := (s.inMom 0).w + (s.inMom 1).w
/-- After the collision. -/
def Sys.outMom (s : Sys) (i : Fin 2) : LC Fraction := ⟨(s.inMom i).w * s.U / s.W, (s.inMom i).u * s.W / s.U⟩
/-- Each body's energy and momentum now: the incoming ones before the meeting, the outgoing ones after. -/
def Sys.mom (s : Sys) (i : Fin 2) : LC Fraction := if s.T ≤ s.τ then s.outMom i else s.inMom i

def Sys.evolve (t : Fraction) (s : Sys) : Sys := { s with τ := s.τ + t }

theorem Sys.D1_pos (s : Sys) : 0 < s.D1 := by have := s.D2_pos; have := s.approach; constructive_arith

theorem Sys.U_pos (s : Sys) : 0 < s.U := by
  show 0 < s.m1 * s.D1 + s.m2 * s.D2
  have := OrderedFieldFacts.mul_pos s.m1_pos s.D1_pos; have := OrderedFieldFacts.mul_pos s.m2_pos s.D2_pos; constructive_arith

theorem pos_div {a b : Fraction} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [OrderedFieldFacts.div_def]; exact OrderedFieldFacts.mul_pos ha (OrderedFieldFacts.inv_pos.mpr hb)

theorem Sys.W_pos (s : Sys) : 0 < s.W := by
  show 0 < s.m1 / s.D1 + s.m2 / s.D2
  have := pos_div s.m1_pos s.D1_pos; have := pos_div s.m2_pos s.D2_pos; constructive_arith

/-- The outgoing pairs add up to the incoming total (U, W). -/
theorem Sys.out_u (s : Sys) : (s.outMom 0).u + (s.outMom 1).u = s.U := by
  have hW := s.W_pos
  show (s.inMom 0).w * s.U / s.W + (s.inMom 1).w * s.U / s.W = s.U
  have hw : (s.inMom 0).w + (s.inMom 1).w = s.W := rfl
  have e : ((s.inMom 0).w * s.U / s.W + (s.inMom 1).w * s.U / s.W) * s.W = s.U * s.W := by
    rw [OrderedFieldFacts.add_mul, OrderedFieldFacts.div_mul_cancel (by constructive_arith), OrderedFieldFacts.div_mul_cancel (by constructive_arith)]; rw [← hw]; constructive_arith
  exact OrderedFieldFacts.mul_right_cancel_of_ne_zero (by constructive_arith) e

theorem Sys.out_w (s : Sys) : (s.outMom 0).w + (s.outMom 1).w = s.W := by
  have hU := s.U_pos
  show (s.inMom 0).u * s.W / s.U + (s.inMom 1).u * s.W / s.U = s.W
  have hu : (s.inMom 0).u + (s.inMom 1).u = s.U := rfl
  have e : ((s.inMom 0).u * s.W / s.U + (s.inMom 1).u * s.W / s.U) * s.U = s.W * s.U := by
    rw [OrderedFieldFacts.add_mul, OrderedFieldFacts.div_mul_cancel (by constructive_arith), OrderedFieldFacts.div_mul_cancel (by constructive_arith)]; rw [← hu]; constructive_arith
  exact OrderedFieldFacts.mul_right_cancel_of_ne_zero (by constructive_arith) e

/-- Each body keeps its mass through the collision: (u·W/U)·(w·U/W) = u·w. -/
theorem Sys.out_massSq (s : Sys) (i : Fin 2) : FourMomentum.massSq (s.outMom i) = FourMomentum.massSq (s.inMom i) := by
  have hU := s.U_pos; have hW := s.W_pos
  show (s.inMom i).w * s.U / s.W * ((s.inMom i).u * s.W / s.U) = (s.inMom i).u * (s.inMom i).w
  generalize (s.inMom i).u = a; generalize (s.inMom i).w = b
  rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]
  have h1 : s.U * s.U⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (by constructive_arith)
  have h2 : s.W * s.W⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (by constructive_arith)
  constructive_arith

/-- The collision is a reflection in the frame where the pair is at rest: boost by D (with D²·U = W, so that the
total has u = w and no momentum), swap u and w, boost back. -/
theorem out_is_reflection (s : Sys) (D : Fraction) (hD : 0 < D) (hcm : D * D * s.U = s.W) (i : Fin 2) :
    s.outMom i = LC.boost (1 / D) (let q := LC.boost D (s.inMom i); ⟨q.w, q.u⟩) := by
  have hU := s.U_pos
  show (⟨(s.inMom i).w * s.U / s.W, (s.inMom i).u * s.W / s.U⟩ : LC Fraction)
    = ⟨1 / D * ((s.inMom i).w / D), D * (s.inMom i).u / (1 / D)⟩
  generalize (s.inMom i).u = a; generalize (s.inMom i).w = b
  rw [← hcm]
  have hD0 : D ≠ 0 := by constructive_arith
  have hU0 : s.U ≠ 0 := by constructive_arith
  have h1 : D * D⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ hD0
  have h2 : s.U * s.U⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ hU0
  have h3 : (D * D * s.U)⁻¹ = s.U⁻¹ * (D⁻¹ * D⁻¹) := by rw [OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_mul_rev]
  have h4 : (1 / D)⁻¹ = D := by rw [OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul, OrderedFieldFacts.inv_inv]
  congr 1
  · rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, h3]; constructive_arith
  · rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, h4]; constructive_arith

/-- A body's velocity from its light-cone pair: momentum over energy. -/
def LCvel (p : LC Fraction) : Fraction := FourMomentum.momentum p / FourMomentum.energy p

/-- One body on its own: its light-cone pair, where it is along the line, and its height off the line. -/
structure Part where
  mom : LC Fraction
  x : Fraction
  y : Fraction

/-- Each body now: they meet at x = 0 at time T, so a body is at its velocity times (τ − T). -/
def Sys.part (i : Fin 2) (s : Sys) : Part := ⟨s.mom i, LCvel (s.mom i) * (s.τ - s.T), s.y⟩

/-- A body alone moves at its own velocity. -/
def Part.alone (t : Fraction) (p : Part) : Part := ⟨p.mom, p.x + LCvel p.mom * t, p.y⟩

/-- What each body carries: part 0 is the first body, part 1 the second. Nothing is held between them: the
collision is a contact at one instant. -/
def conserved : Conserved fractionScalars where
  Sys := Sys
  evolve := Sys.evolve
  Part := Part
  part := Sys.part
  alone := Part.alone
  energyOf p := FourMomentum.energy p.mom
  momentumOf p j := if j = 0 then FourMomentum.momentum p.mom else 0
  -- r × p with r = (x, y, 0) and p = (p, 0, 0): only the z part, −y·p, is not zero.
  angMomOf p j := if j = 2 then -(p.y * FourMomentum.momentum p.mom) else 0

/-- A light body (mass 1, D = 2: three fifths of light's speed) catching up with a heavy one at rest (mass 2); they
meet at time 1. And the same meeting at time 5. -/
def sampleSys : Sys := ⟨1, 2, 2, 1, 1, 1, 0, by decide, by decide, by decide, by decide⟩
def lateSys : Sys := ⟨1, 2, 2, 1, 1, 5, 0, by decide, by decide, by decide, by decide⟩

/-- Time and information (T4): one unit of time of the same motion, collision included. The coarse cell is
whether the bodies have met yet, and the start is two pairs that haven't: one meets within the step and one
doesn't, so they end in different cells; running back undoes the step, collision included. -/
def thermo : Thermo fractionScalars where
  Micro := Sys
  step := Sys.evolve 1
  micros := [sampleSys, lateSys]
  cell := fun s => if s.T ≤ s.τ then 1 else 0
  startCell := 0
  eraseHeat := fun _ => (0 : Fraction)

/-- Light waves: Maxwell's plane waves with ke = km = 1. -/
abbrev LightWave := Light.PlaneWave (1 : Fraction) 1

/-- Only the electromagnetic pieces of the particle kit are filled: the forces and light. The theory has no
quanta, so everything else is empty or false. -/
def quanta : Quanta fractionScalars where
  Amp := Fraction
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
  fullTurn := fun s => s
  Pair := Unit
  pzero := ()
  both := fun _ _ => ()
  swap := fun p => p
  PairObs := Empty
  expect := fun o => nomatch o
  Kind := Unit
  kindOf := fun _ => ()
  restMass := fun _ => (0 : Fraction)
  mass := fun _ => (0 : Fraction)
  charge := fun _ => (0 : Fraction)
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
  survival := fun _ _ => (0 : Fraction)
  becomes := fun _ _ => False
  coulomb := Light.coulomb 1
  ampere := Light.ampere 1
  Wave := LightWave
  waveSpeed := fun w => w.s
  weakL := fun _ => (0 : Fraction)
  weakR := fun _ => (0 : Fraction)
  weakStrength := (0 : Fraction)
  strongCoupling := fun _ => (0 : Fraction)
  yukawa := fun _ => (0 : Fraction)
  hydrogenLevel := fun _ => (0 : Fraction)
  boundEnergy := fun _ => False
  SetA := Empty
  SetB := Empty
  joint := fun a => nomatch a

def model : Model :=
  { consts := some consts, kin := some kin, emission := some emission, conserved := some conserved,
    thermo := some thermo, quanta := some quanta }

/-! Squares and speeds: a speed is not negative, so comparing squares is comparing speeds. -/

theorem speed_nn (D : Fraction) : 0 ≤ speed D := mag_nn _

theorem sq_lt_sq' {a b : Fraction} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have : 0 < (b - a) * (b + a) := OrderedFieldFacts.mul_pos (by constructive_arith) (by constructive_arith)
  constructive_arith

theorem sq_lt_one {s : Fraction} (h0 : 0 ≤ s) : s * s < 1 * 1 ↔ s < 1 := by
  constructor
  · intro h
    have : s < 1 ∨ s = 1 ∨ 1 < s := by constructive_arith
    rcases this with h1 | h1 | h1
    · exact h1
    · rw [h1] at h; constructive_arith
    · have := sq_lt_sq' (show (0:Fraction) ≤ 1 by constructive_arith) h1; constructive_arith
  · intro h; exact sq_lt_sq' h0 h

theorem sq_eq_one {s : Fraction} (h0 : 0 ≤ s) : s * s = 1 * 1 ↔ s = 1 := by
  constructor
  · intro h
    have : s < 1 ∨ s = 1 ∨ 1 < s := by constructive_arith
    rcases this with h1 | h1 | h1
    · have := sq_lt_sq' h0 h1; constructive_arith
    · exact h1
    · have := sq_lt_sq' (show (0:Fraction) ≤ 1 by constructive_arith) h1; constructive_arith
  · intro h; rw [h]

theorem below {v : Vel} (h : kin.speedSq v < consts.c * consts.c) : 0 < v.D :=
  (below_iff v.D v.nonneg).mp ((sq_lt_one (speed_nn v.D)).mp h)

theorem below_of {D : Fraction} (h0 : 0 ≤ D) (h : 0 < D) : speed D * speed D < 1 * 1 :=
  (sq_lt_one (speed_nn D)).mpr ((below_iff D h0).mpr h)

/-- A boost keeps the interval. -/
theorem boost_keeps_interval (v : Vel) (h : 0 < v.D) (d : LC Fraction) :
    kin.interval (kin.boost v d) = kin.interval d :=
  LC.boost_interval v.D (by constructive_arith) d

/-- L1: light has one speed, slower speeds exist, composing keeps light at light and slow below it, and two
boosts by D = 2 compose to D = 4, faster than either (3/5 and 3/5 make 15/17). -/
theorem l1 : Statement .L1 model := by
  show Goals.L1 consts kin
  refine ⟨show (0:Fraction) < 1 by constructive_arith, ⟨⟨0, by constructive_arith⟩, ?_⟩, ⟨⟨2, by constructive_arith⟩, ?_⟩, ?_, ?_,
    ⟨⟨2, by constructive_arith⟩, ⟨2, by constructive_arith⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact (sq_eq_one (speed_nn 0)).mpr ((light_iff_zero 0 (by constructive_arith)).mpr rfl)
  · exact ⟨OrderedFieldFacts.mul_pos (speed_pos (α := Fraction) 2 (by decide +kernel)) (speed_pos (α := Fraction) 2 (by decide +kernel)), below_of (by constructive_arith) (by constructive_arith)⟩
  · intro u v _ hv
    have hv0 : v.D = 0 := (light_iff_zero v.D v.nonneg).mp ((sq_eq_one (speed_nn v.D)).mp hv)
    show speed (u.D * v.D) * speed (u.D * v.D) = 1 * 1
    rw [hv0, OrderedFieldFacts.mul_zero]
    exact (sq_eq_one (speed_nn 0)).mpr ((light_iff_zero 0 (by constructive_arith)).mpr rfl)
  · intro u v hu hv
    exact below_of (OrderedFieldFacts.mul_nonneg u.nonneg v.nonneg) (OrderedFieldFacts.mul_pos (below hu) (below hv))
  · exact below_of (by constructive_arith) (by constructive_arith)
  · exact below_of (by constructive_arith) (by constructive_arith)
  · exact sq_lt_sq' (speed_nn 2) (speed_lt_speed 2 (2 * 2) (by constructive_arith) (by constructive_arith))
  · exact sq_lt_sq' (speed_nn 2) (speed_lt_speed 2 (2 * 2) (by constructive_arith) (by constructive_arith))

/-- L2: the interval is distance² − c²·time² and a boost below light keeps it, so light's path stays light's
path; the boost by 1/D undoes the boost by D; a boost keeps the forward light cone; (−1, −1), one tick
backward, is not allowed; and a boost by D = 2 moves (1, 1) to (2, 1/2). -/
theorem l2 : Statement .L2 model := by
  show Goals.L2 consts kin
  refine ⟨show (0:Fraction) < 1 by constructive_arith,
    Goals.L2_light_of_interval (fun d => LC.interval_eq d) (fun v d hv => boost_keeps_interval v (below hv) d),
    ?_, ?_, fun _ _ _ => rfl, ⟨⟨-1, -1⟩, ?_⟩, ⟨⟨2, by constructive_arith⟩, ⟨1, 1⟩, ?_, ?_, ?_⟩⟩
  · intro v hv
    have hD := below hv
    have hi := inv_pos' v.D hD
    exact ⟨⟨1 / v.D, OrderedFieldFacts.le_of_lt hi⟩, below_of (OrderedFieldFacts.le_of_lt hi) hi,
      fun d => LC.boost_inv v.D (by constructive_arith) d, fun h => LC.boost_inv v.D (by constructive_arith) h⟩
  · intro v h hv hh
    exact LC.boost_forward v.D (below hv) h hh
  · intro hf
    have : (0:Fraction) ≤ -1 := hf.1
    constructive_arith
  · exact below_of (by constructive_arith) (by constructive_arith)
  · exact ⟨by constructive_arith, by constructive_arith⟩
  · intro e
    have := congrArg LC.u e
    revert this; decide +kernel

theorem big8 : fracOfInt (10^8) = 100000000 := by decide +kernel

theorem sq_le_sq' {a b : Fraction} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have : 0 ≤ (b - a) * (b + a) := OrderedFieldFacts.mul_nonneg (by constructive_arith) (by constructive_arith)
  constructive_arith

/-- L4: every influence goes forward in time and no farther than light goes; (1, 0), a flash of light, is an
influence that takes time 1/2 and covers distance 1/2; and a boost below light keeps the forward cone. -/
theorem l4 : Statement .L4 model := by
  show Goals.L4 consts kin
  refine ⟨show (0:Fraction) < 1 by constructive_arith, fun d hd => ?_, ⟨⟨1, 0⟩, ⟨by constructive_arith, by constructive_arith⟩, ?_, ?_⟩, ?_⟩
  · have hc := LC.forward_causal d hd
    refine ⟨hc.1, ?_⟩
    have h1 : LC.dist d * LC.dist d ≤ LC.time d * LC.time d :=
      sq_le_sq' (show (0:Fraction) ≤ LC.dist d by have := LC.two_dist d; have := mag_nn (d.u - d.w); constructive_arith)
        (by have := hc.2; constructive_arith)
    have h2 := OrderedFieldFacts.mul_self_nonneg (LC.time d)
    show LC.dist d * LC.dist d * fracOfInt (10^8) ≤ (fracOfInt (10^8) + 1) * (1 * 1) * (LC.time d * LC.time d)
    rw [big8]
    constructive_arith
  · show (0:Fraction) < LC.time (⟨1, 0⟩ : LC Fraction)
    decide +kernel
  · show LC.dist (⟨1, 0⟩ : LC Fraction) * LC.dist ⟨1, 0⟩ = 1 * 1 * (LC.time ⟨1, 0⟩ * LC.time ⟨1, 0⟩)
    decide +kernel
  · intro v d hv hd
    exact LC.boost_forward v.D (below hv) d hd

theorem tol_nn : (0:Fraction) ≤ 5 * (1 * 1) / fracOfInt (10^9) := fracLe _ _ (by decide +kernel)

theorem near_of_eq {x y tol : Fraction} (e : x = y) (h : 0 ≤ tol) : @Near fractionScalars x y tol := by
  subst e
  exact ⟨show x - x ≤ tol by constructive_arith, show x - x ≤ tol by constructive_arith⟩

/-- On a line, a displacement with no space part has u = w. -/
theorem no_dist {d : LC Fraction} (h : LC.dist d * LC.dist d = 0) : d.u = d.w := by
  have h0 : LC.dist d = 0 := by
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h with h | h <;> exact h
  have h2 := LC.two_dist d
  rw [h0] at h2
  have hm : mag (d.u - d.w) = 0 := by constructive_arith
  unfold mag at hm
  split at hm <;> constructive_arith

/-- L5: D = 7/5 is a clock at 0.324c; a clock moving below light ticks at a positive rate r with r²c² = c² − v²
exactly (so inside the measured window); and r is what boosts give: a tick of a resting clock, boosted, lasts
1/r times as long. -/
theorem l5 : Statement .L5 model := by
  show Goals.L5 consts kin
  refine ⟨show (0:Fraction) < 1 by constructive_arith, ⟨⟨7 / 5, fracLe _ _ (by decide +kernel)⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fracLe _ _ (by decide +kernel)
  · exact fracLe _ _ (by decide +kernel)
  · intro v hv
    exact rate_pos v.D (below hv)
  · intro v _ _
    have e : rate v.D * rate v.D * (1 * 1) = 1 * 1 - speed v.D * speed v.D := by rw [rate_sq]; constructive_arith
    exact near_of_eq e tol_nn
  · intro v d hv hd
    have hD := below hv
    have huw := no_dist hd
    show LC.time (LC.boost v.D d) * rate v.D = LC.time d
    have h1 : LC.time (LC.boost v.D d) * 2 = v.D * d.u + d.w / v.D := LC.two_time (LC.boost v.D d)
    have h2 := LC.two_time d
    have hden := den_pos v.D
    have hr : rate v.D * (v.D * v.D + 1) = 2 * v.D := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
    have ha : d.w / v.D * v.D = d.w := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
    generalize LC.time (LC.boost v.D d) = T' at *
    generalize LC.time d = T at *
    generalize rate v.D = r at *
    generalize d.w / v.D = a at *
    apply OrderedFieldFacts.mul_right_cancel_of_ne_zero (a := 2 * (v.D * v.D + 1)) (by constructive_arith)
    constructive_arith

/-! ### L7, F1, C1 to C3, T4 -/

/-- L7: a body at rest that gives off light of energy E > 0 stays at rest and loses mass E (with c = 1): the mass
lost times c² is the energy, exactly, so inside the measured window. -/
theorem l7 : Statement .L7 model := by
  show Goals.L7 consts emission
  have hout : ∀ p : Emit, energyOut p = p.E := fun p => (FourMomentum.emit_light p.E).1
  have hafter : ∀ p : Emit, massAfter p = p.M - p.E := fun p => (FourMomentum.emit_rest p.M p.E).2
  refine ⟨show (0:Fraction) < 1 by constructive_arith, ⟨(⟨2, 1, by decide, by decide⟩ : Emit), ?_⟩, fun (p : Emit) _ => ?_⟩
  · show (0:Fraction) < energyOut ⟨2, 1, by decide, by decide⟩
    rw [hout]; decide +kernel
  · have e : (energyOut p - (p.M - massAfter p) * (1 * 1)) = (0:Fraction) := by
      rw [hout, hafter]; constructive_arith
    have hE : (0:Fraction) < energyOut p := by rw [hout]; exact p.pos
    show -(102 * energyOut p) ≤ (energyOut p - (p.M - massAfter p) * (1 * 1)) * fracOfInt (10^8) ∧
      (energyOut p - (p.M - massAfter p) * (1 * 1)) * fracOfInt (10^8) ≤ 74 * energyOut p
    rw [e]
    constructor <;> constructive_arith

/-- A light wave moves at exactly 1, the speed c. -/
theorem wave_speed (w : LightWave) : w.s = 1 := by
  have h := w.speed_sq
  have hs := w.forward
  have h2 : (w.s - 1) * (w.s + 1) = 0 := by constructive_arith
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h2 with h3 | h3 <;> constructive_arith

theorem near_self (x tol : Fraction) (h : 0 ≤ tol) : @Near fractionScalars x x tol :=
  ⟨show x - x ≤ tol by constructive_arith, show x - x ≤ tol by constructive_arith⟩

/-- F1: Coulomb's force times r² is ke·q₁q₂ and Ampère's force per length times r is 2·km·i₁i₂ at every distance;
light waves exist; and every one moves at a speed whose square times km is ke (from Faraday's and the
Ampère–Maxwell equations), which is c. -/
theorem f1 : Statement .F1 model := by
  show Goals.F1 consts quanta
  refine ⟨show (0:Fraction) < 1 by constructive_arith, 1, 1, 1, 1, 10, by constructive_arith, by constructive_arith, by constructive_arith, by constructive_arith, by constructive_arith,
    fun (q₁ q₂ r : Fraction) _ _ hr _ => ?_, fun (i₁ i₂ r : Fraction) hr _ => ?_,
    ⟨Light.PlaneWave.ofSpeed 1 1 1 (by decide +kernel) (by decide +kernel), trivial⟩, fun (w : LightWave) => ?_⟩
  · have hr' : (1:Fraction) ≤ r := hr
    have hr0 : r ≠ 0 := fun e => absurd (e ▸ hr') (by decide)
    show Near (sc := fractionScalars) (Light.coulomb 1 q₁ q₂ r * (r * r) : Fraction) (1 * q₁ * q₂ : Fraction)
      (3 * 1 * (q₁ * q₁ + q₂ * q₂) / fracOfInt (10^15) : Fraction)
    rw [Light.coulomb_mul _ _ _ _ hr0]
    refine near_self _ _ ?_
    have := OrderedFieldFacts.mul_self_nonneg q₁; have := OrderedFieldFacts.mul_self_nonneg q₂
    rw [OrderedFieldFacts.div_def]
    exact OrderedFieldFacts.mul_nonneg (by constructive_arith) (by decide +kernel)
  · have hr' : (1:Fraction) ≤ r := hr
    have hr0 : r ≠ 0 := fun e => absurd (e ▸ hr') (by decide)
    exact Light.ampere_mul 1 i₁ i₂ r hr0
  · have hs := wave_speed w
    show Near (sc := fractionScalars) (w.s * w.s * 1 : Fraction) (1 : Fraction) (1 / fracOfInt (10^4) : Fraction) ∧
      Near (sc := fractionScalars) (w.s : Fraction) (1 : Fraction) (1 / fracOfInt (10^8) : Fraction)
    rw [hs]
    rw [show (1 : Fraction) * 1 * 1 = 1 by constructive_arith]
    exact ⟨near_self 1 (1 / fracOfInt (10^4)) (by decide +kernel), near_self 1 (1 / fracOfInt (10^8)) (by decide +kernel)⟩

theorem evolve_zero (s : Sys) : Sys.evolve 0 s = s := by
  cases s; simp only [Sys.evolve, Sys.mk.injEq]; constructive_arith

theorem evolve_add (a b : Fraction) (s : Sys) : Sys.evolve (a + b) s = Sys.evolve a (Sys.evolve b s) := by
  cases s; simp only [Sys.evolve, Sys.mk.injEq]; constructive_arith


/-- The two bodies' light-cone pairs add up to (U, W) before and after the meeting. -/
theorem mom_u (s : Sys) : (s.mom 0).u + (s.mom 1).u = s.U := by
  unfold Sys.mom; split
  · exact s.out_u
  · rfl

theorem mom_w (s : Sys) : (s.mom 0).w + (s.mom 1).w = s.W := by
  unfold Sys.mom; split
  · exact s.out_w
  · rfl

theorem evolve_U (t : Fraction) (s : Sys) : (Sys.evolve t s).U = s.U := rfl
theorem evolve_W (t : Fraction) (s : Sys) : (Sys.evolve t s).W = s.W := rfl

theorem total_energy (s : Sys) : FourMomentum.energy (s.mom 0) + FourMomentum.energy (s.mom 1) = (s.U + s.W) / 2 := by
  unfold FourMomentum.energy
  rw [← mom_u, ← mom_w]
  rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_arith

theorem total_momentum (s : Sys) :
    FourMomentum.momentum (s.mom 0) + FourMomentum.momentum (s.mom 1) = (s.U - s.W) / 2 := by
  unfold FourMomentum.momentum
  rw [← mom_u, ← mom_w]
  rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_arith

/-- A light body (mass 1, D = 2: three fifths of light's speed) catching up with a heavy one at rest (mass 2); they
meet at time 1. And the same with the light one at rest too far behind to matter, for a different total. -/
def sample : Sys := ⟨1, 2, 2, 1, 1, 1, 0, by decide, by decide, by decide, by decide⟩
def sample' : Sys := ⟨1, 2, 3, 1, 1, 1, 0, by decide, by decide, by decide, by decide⟩

theorem sample_energy_before : FourMomentum.energy (sample.mom 0) = 5 / 4 := by decide +kernel
theorem sample_energy_after : FourMomentum.energy ((Sys.evolve 2 sample).mom 0) = 41 / 40 := by decide +kernel
theorem sample_momentum_before : FourMomentum.momentum (sample.mom 0) = 3 / 4 := by decide +kernel
theorem sample_momentum_after : FourMomentum.momentum ((Sys.evolve 2 sample).mom 0) = -9 / 40 := by decide +kernel

/-- Run the collision backward: the outgoing pairs, reflected again in the rest frame of the pair, give back the
incoming ones, so nothing about the past is lost in the collision. -/
theorem collision_undone (s : Sys) (i : Fin 2) :
    (⟨(s.outMom i).w * s.U / s.W, (s.outMom i).u * s.W / s.U⟩ : LC Fraction) = s.inMom i := by
  have hU := s.U_pos; have hW := s.W_pos
  show (⟨(s.inMom i).u * s.W / s.U * s.U / s.W, (s.inMom i).w * s.U / s.W * s.W / s.U⟩ : LC Fraction) = s.inMom i
  have hU0 : s.U ≠ 0 := by constructive_arith
  have hW0 : s.W ≠ 0 := by constructive_arith
  rw [OrderedFieldFacts.div_mul_cancel hU0, OrderedFieldFacts.div_mul_cancel hW0, OrderedFieldFacts.mul_div_cancel hW0, OrderedFieldFacts.mul_div_cancel hU0]

theorem flow : conserved.flow := ⟨evolve_zero, fun a b s _ _ => evolve_add a b s⟩

theorem alone_zero (p : Part) : Part.alone 0 p = p := by
  cases p; simp only [Part.alone, Part.mk.injEq]; constructive_arith

theorem alone_add (a b : Fraction) (p : Part) : Part.alone (a + b) p = Part.alone a (Part.alone b p) := by
  cases p; simp only [Part.alone, Part.mk.injEq]; constructive_arith

/-- Before they meet, each body moves as if alone, and the first one moves. -/
theorem apart (i : Fin 2) : Sys.part i (Sys.evolve (1 / 2) sampleSys) = Part.alone (1 / 2) (Sys.part i sampleSys) := by
  have hb : ¬ (sampleSys.T ≤ sampleSys.τ + 1 / 2) := by decide +kernel
  have ha : ¬ (sampleSys.T ≤ sampleSys.τ) := by decide +kernel
  show (⟨(Sys.evolve (1 / 2) sampleSys).mom i, LCvel ((Sys.evolve (1 / 2) sampleSys).mom i) * (sampleSys.τ + 1 / 2 - sampleSys.T), sampleSys.y⟩ : Part)
    = ⟨sampleSys.mom i, LCvel (sampleSys.mom i) * (sampleSys.τ - sampleSys.T) + LCvel (sampleSys.mom i) * (1 / 2), sampleSys.y⟩
  have hm : (Sys.evolve (1 / 2) sampleSys).mom i = sampleSys.mom i := by
    show (if sampleSys.T ≤ sampleSys.τ + 1 / 2 then _ else _) = (if sampleSys.T ≤ sampleSys.τ then _ else _)
    rw [if_neg hb, if_neg ha]; rfl
  rw [hm]; simp only [Part.mk.injEq, and_true, true_and]; constructive_arith

theorem first_moves : Part.alone (1 / 2) (Sys.part 0 sampleSys) ≠ Sys.part 0 sampleSys := by
  intro e
  have := congrArg Part.x e
  revert this; decide +kernel

theorem parts : conserved.parts :=
  ⟨⟨alone_zero, fun a b p _ _ => alone_add a b p⟩, 1 / 2, sampleSys, show (0 : Fraction) ≤ 1 / 2 by decide +kernel, apart, first_moves⟩

theorem c1 : Statement .C1 model := by
  left
  show Goals.C1 conserved
  refine ⟨flow, parts, fun _ _ => rfl, fun (t : Fraction) (s : Sys) => ?_, ⟨sampleSys, sample', ?_⟩, ⟨2, sampleSys, rfl, rfl, ?_⟩⟩
  · show FourMomentum.energy ((Sys.evolve t s).mom 0) + FourMomentum.energy ((Sys.evolve t s).mom 1) + 0
      = FourMomentum.energy (s.mom 0) + FourMomentum.energy (s.mom 1) + 0
    rw [total_energy, total_energy]; rfl
  · show FourMomentum.energy (sampleSys.mom 0) + FourMomentum.energy (sampleSys.mom 1) + 0
      ≠ FourMomentum.energy (sample'.mom 0) + FourMomentum.energy (sample'.mom 1) + 0
    rw [total_energy, total_energy]; decide +kernel
  · show FourMomentum.energy ((Sys.evolve 2 sampleSys).mom 0) ≠ FourMomentum.energy (sampleSys.mom 0)
    decide +kernel

theorem c2 : Statement .C2 model := by
  left
  show Goals.C2 conserved
  refine ⟨flow, parts, fun _ _ _ => rfl, fun (t : Fraction) (s : Sys) (j : Fin 3) => ?_, ⟨sampleSys, sample', 0, ?_⟩,
    ⟨2, sampleSys, 0, ?_⟩⟩
  · show (if j = 0 then FourMomentum.momentum ((Sys.evolve t s).mom 0) else 0)
        + (if j = 0 then FourMomentum.momentum ((Sys.evolve t s).mom 1) else 0)
      = (if j = 0 then FourMomentum.momentum (s.mom 0) else 0) + (if j = 0 then FourMomentum.momentum (s.mom 1) else 0)
    by_cases hj : j = 0
    · simp only [hj, ite_true]; rw [total_momentum (Sys.evolve t s), total_momentum s]; rfl
    · simp only [hj, ite_false]
  · show FourMomentum.momentum (sampleSys.mom 0) + FourMomentum.momentum (sampleSys.mom 1)
      ≠ FourMomentum.momentum (sample'.mom 0) + FourMomentum.momentum (sample'.mom 1)
    rw [total_momentum, total_momentum]; decide +kernel
  · show (if (0 : Fin 3) = 0 then FourMomentum.momentum ((Sys.evolve 2 sampleSys).mom 0) else 0)
      ≠ (if (0 : Fin 3) = 0 then FourMomentum.momentum (sampleSys.mom 0) else 0)
    decide +kernel

theorem c3 : Statement .C3 model := by
  left
  show Goals.C3 conserved
  refine ⟨flow, parts, fun _ _ _ => rfl, fun (t : Fraction) (s : Sys) (j : Fin 3) => ?_, ⟨sampleSys, sample', 2, ?_⟩,
    ⟨2, sampleSys, 2, ?_⟩⟩
  · show (if j = 2 then -((Sys.evolve t s).y * FourMomentum.momentum ((Sys.evolve t s).mom 0)) else 0)
        + (if j = 2 then -((Sys.evolve t s).y * FourMomentum.momentum ((Sys.evolve t s).mom 1)) else 0)
      = (if j = 2 then -(s.y * FourMomentum.momentum (s.mom 0)) else 0)
        + (if j = 2 then -(s.y * FourMomentum.momentum (s.mom 1)) else 0)
    by_cases hj : j = 2
    · simp only [hj, ite_true]
      have h1 := total_momentum (Sys.evolve t s)
      have h2 := total_momentum s
      have hy : (Sys.evolve t s).y = s.y := rfl
      rw [hy]
      rw [evolve_U, evolve_W] at h1
      constructive_arith
    · simp only [hj, ite_false]
  · show -(sampleSys.y * FourMomentum.momentum (sampleSys.mom 0)) + -(sampleSys.y * FourMomentum.momentum (sampleSys.mom 1))
      ≠ -(sample'.y * FourMomentum.momentum (sample'.mom 0)) + -(sample'.y * FourMomentum.momentum (sample'.mom 1))
    decide +kernel
  · show (if (2 : Fin 3) = 2 then -((Sys.evolve 2 sampleSys).y * FourMomentum.momentum ((Sys.evolve 2 sampleSys).mom 0)) else 0)
      ≠ (if (2 : Fin 3) = 2 then -(sampleSys.y * FourMomentum.momentum (sampleSys.mom 0)) else 0)
    decide +kernel

/-- T4: two pairs that haven't met are sent by one step to different cells (one has bounced, one hasn't), and
running the motion for −1 undoes a unit of it, collision included. -/
theorem t4 : Statement .T4 model := by
  show Goals.T4 thermo
  refine ⟨by decide +kernel, ⟨1, by decide +kernel⟩, Sys.evolve (-1), fun (s : Sys) => ⟨?_, ?_⟩⟩
  · show Sys.evolve (-1) (Sys.evolve 1 s) = s
    rw [← evolve_add, show (-1 : Fraction) + 1 = 0 by constructive_arith, evolve_zero]
  · show Sys.evolve 1 (Sys.evolve (-1) s) = s
    rw [← evolve_add, show (1 : Fraction) + -1 = 0 by constructive_arith, evolve_zero]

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
    built := "the masses and the energy given off are read off four-momenta that are conserved, from how energy and momentum change between frames, the theory's own starting point (FourMomentum.emit_rest)",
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
  { id := "T4", evidence := .proved, proofs := [``SR.t4, ``SR.evolve_add, ``SR.collision_undone],
    note := "Proved for two bodies that collide elastically, head-on: two pairs that haven't met yet end a unit of time later in different cells (one pair has bounced, one hasn't), and running the motion for −1 undoes a unit of it, collision included (reflecting the outgoing pair again in its rest frame gives back the incoming one). The field equations run backwards too (d'Alembert's step in the kit RealityCheck.Light).",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
  { id := "T5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "C1", evidence := .proved, proofs := [``SR.c1, ``SR.total_energy, ``SR.Sys.out_massSq, ``SR.out_is_reflection],
    note := "Energy, including rest energy E = mc², is conserved. Proved for two bodies that collide elastically, head-on (the collision is a reflection in the frame where the pair is at rest): each body alone keeps its energy m(D + 1/D)/2 (γmc²), the total stays through the collision, and the light body hands energy to the heavy one. Each keeps its mass. Until Dec 6, 2026 this was met by one free body crossing from one half of space to the other; the target was tightened so the parts must be things.",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
  { id := "C2", evidence := .proved, proofs := [``SR.c2, ``SR.total_momentum],
    note := "Relativistic momentum m(D − 1/D)/2 (γmv) is conserved. Proved for the same collision: momentum passes from the light body to the heavy one and the total stays.",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
  { id := "C3", evidence := .proved, proofs := [``SR.c3, ``SR.total_momentum],
    note := "Angular momentum is conserved. Proved for the same collision on a line a unit off the axis: each body's angular momentum r × p about the origin is −y·p, it passes from one body to the other in the collision, and the total stays.",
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
