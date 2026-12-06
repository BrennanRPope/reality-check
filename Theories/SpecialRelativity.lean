import RealityCheck.Basic
import RealityCheck.Lorentz

/-!
# Special relativity with Maxwell's electromagnetism (1905): a first-pass answer sheet

Einstein's special relativity with Maxwell's electromagnetism. Sources: Einstein, "Zur Elektrodynamik bewegter
Körper" (1905); Bailey et al. (1977); Jackson, Classical Electrodynamics (3rd ed., 1998).

A first pass, written Dec 3, 2026, to show how far a past theory got under the same rule as any other
Corrections welcome.
Only a target proved in Lean counts as met. On a line, with velocities named by their Doppler factor, the pieces
below meet L1, L2, L4 and L5 (Dec 5, 2026), using the shared kit RealityCheck.Lorentz's algebra; the rest are
marked "in the literature, not yet in Lean", which doesn't count. Speeds and distances are handed over squared. On one line a history is a forward displacement, so L2 says only that boosts keep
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

def model : Model := { consts := some consts, kin := some kin }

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

end SR

def specialRelativity : Theory := {
  name := "Special relativity with Maxwell's electromagnetism (1905)",
  domains := [.motion, .light],
  about := "Einstein's special relativity with Maxwell's electromagnetism, as in On the Electrodynamics of Moving Bodies (1905): one top speed, no preferred frame, slowed clocks and shortened rulers. It has no gravity and no quanta. Sources: Einstein (1905); Bailey et al. (1977) on muon time dilation; Jackson, Classical Electrodynamics.",
  model := SR.model,
  met := [⟨.L1, SR.l1⟩, ⟨.L2, SR.l2⟩, ⟨.L4, SR.l4⟩, ⟨.L5, SR.l5⟩],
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
  { id := "F1", evidence := .established,
    note := "From Maxwell's equations, now consistent with relativity.",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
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
  { id := "L7", evidence := .established,
    note := "A body at rest that gives off energy E loses mass E/c²: Einstein's 1905 result, from energy and momentum being conserved in every frame. Not proved on this sheet, whose model hands over no process that gives off energy.",
    origin := "Einstein (1905), 'Does the inertia of a body depend upon its energy content?'" },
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
  { id := "T4", evidence := .established,
    note := "The equations run the same backwards.",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
  { id := "T5", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "C1", evidence := .established,
    note := "Energy, including rest energy E = mc², is conserved.",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
  { id := "C2", evidence := .established,
    note := "Relativistic momentum is conserved.",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
  { id := "C3", evidence := .established,
    note := "Angular momentum is conserved.",
    origin := "Einstein, Annalen der Physik 17 (1905); Rindler, Relativity: Special, General and Cosmological (2006)" },
  { id := "C4", evidence := .established,
    note := "From Maxwell's equations.",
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
