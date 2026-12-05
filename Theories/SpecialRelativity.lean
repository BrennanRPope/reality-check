import RealityCheck.Basic
import RealityCheck.Lorentz

/-!
# Special relativity with Maxwell's electromagnetism (1905): a first-pass answer sheet

Einstein's special relativity with Maxwell's electromagnetism. Sources: Einstein, "Zur Elektrodynamik bewegter
Körper" (1905); Thomas (1926); Bailey et al. (1977); Jackson, Classical Electrodynamics (3rd ed., 1998).

A first pass, written Dec 3, 2026, to show how far a past theory got under the same rule as any other
Corrections welcome.
Only a target proved in Lean counts as met. On a line, with velocities named by their Doppler factor, the pieces
below meet L1, L2, L4 and L5 (Dec 5, 2026), using the shared kit RealityCheck.Lorentz's algebra; the rest stay
checked, which doesn't count. On one line a history is a forward displacement, so L2 says only that boosts keep
the light cone, and L4 and L5 hold for these pieces almost by how they are defined; rotations are absent, so L3 and L6
can't be met here.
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

/-- L1: light has one speed, slower speeds exist, and composing keeps light at light and slow below it. -/
theorem l1 : Statement .L1 model := by
  show Goals.L1 consts kin
  refine ⟨show (0:Rat) < 1 by grind, ⟨⟨0, by grind⟩, ?_⟩, ⟨⟨2, by grind⟩, ?_⟩, ?_, ?_⟩
  · exact (light_iff_zero 0 (by grind)).mpr rfl
  · exact ⟨speed_pos 2 (by grind), (below_iff 2 (by grind)).mpr (by grind)⟩
  · intro u v _ hv
    have hv0 : v.D = 0 := (light_iff_zero v.D v.nonneg).mp hv
    show speed (u.D * v.D) = 1
    rw [hv0, Rat.mul_zero]
    exact (light_iff_zero 0 (by grind)).mpr rfl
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

end SR

def specialRelativity : Theory := {
  name := "Special relativity with Maxwell's electromagnetism (1905)",
  about := "Einstein's special relativity with Maxwell's electromagnetism, as in On the Electrodynamics of Moving Bodies (1905): one top speed, no preferred frame, slowed clocks and shortened rulers. It has no gravity and no quanta. Sources: Einstein (1905); Thomas (1926); Bailey et al. (1977) on muon time dilation; Jackson, Classical Electrodynamics.",
  model := SR.model,
  met := [⟨.L1, SR.l1⟩, ⟨.L2, SR.l2⟩, ⟨.L4, SR.l4⟩, ⟨.L5, SR.l5⟩],
  answers := [
  { id := "M1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M3", evidence := .notYet,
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
  { id := "F1", evidence := .checked,
    note := "From Maxwell's equations, now consistent with relativity." },
  { id := "F2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "F5", evidence := .notYet,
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
  { id := "L6", evidence := .checked,
    note := "Thomas precession (1926) follows from composing boosts." },
  { id := "Q1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q2", evidence := .partly,
    note := "Waves interfere, but a classical wave can't explain single detected particles." },
  { id := "Q3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "Q4", evidence := .notYet,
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
  { id := "T1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T4", evidence := .checked,
    note := "The equations run the same backwards." },
  { id := "C1", evidence := .checked,
    note := "Energy, including rest energy E = mc², is conserved." },
  { id := "C2", evidence := .checked,
    note := "Relativistic momentum is conserved." },
  { id := "C3", evidence := .checked,
    note := "Angular momentum is conserved." },
  { id := "C4", evidence := .checked,
    note := "From Maxwell's equations." },
  { id := "K1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K2", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "K6", evidence := .notYet,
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
    note := "Says nothing about this." }
] }

end Theories
