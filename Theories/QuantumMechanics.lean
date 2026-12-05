import RealityCheck.Basic
import RealityCheck.Complex
import RealityCheck.Bell
import RealityCheck.Undo

/-!
# Quantum mechanics (1925–1932): a first-pass answer sheet

Non-relativistic quantum mechanics as Heisenberg, Schrödinger, Dirac and von Neumann left it: states are vectors of
complex amplitudes, odds are squared sizes (Born), evolution is unitary, and a measurement leaves the state its
result belongs to. No relativity, no fields, no gravity. Sources: Dirac, The Principles of Quantum Mechanics
(1930); von Neumann, Mathematische Grundlagen der Quantenmechanik (1932); Sakurai, Modern Quantum Mechanics;
Bell (1964); Clauser, Horne, Shimony and Holt (1969); Tsirelson (1980).

A first pass, written Dec 5, 2026. Corrections welcome.
Only a target proved in Lean counts as met. The pieces below are the smallest quantum system, one spin ½ (two
complex amplitudes with rational parts, from the shared kit RealityCheck.Complex) and a pair of them, and they meet
M5, Q2, Q3, Q5, Q6 and T4. Each proof rests on one of the theory's own starting rules (superposition, the Born
rule, the projection postulate, unitary evolution, the half-angle rule for spin ½), and the answer's note says
which; none of those rules is derived from anything deeper here. Q1 and Q9 need infinite-dimensional states and Q7
needs differential equations, which core Lean without Mathlib doesn't supply, so they stay partly derived.
The fields the two-level model doesn't use (kinds' masses, charges, decays, forces) are left empty or zero.
-/

namespace Theories

open RealityCheck

namespace QM

open RealityCheck.Cx

/-- A spin-½ state: two complex amplitudes, for spin up and spin down along z. -/
structure Spinor where
  up : Cx
  down : Cx

theorem Spinor.ext' {s t : Spinor} (h1 : s.up = t.up) (h2 : s.down = t.down) : s = t := by
  cases s; cases t; simp only at h1 h2; subst h1; subst h2; rfl

def szero : Spinor := ⟨0, 0⟩
def sadd (s t : Spinor) : Spinor := ⟨s.up + t.up, s.down + t.down⟩
def ssmul (a : Cx) (s : Spinor) : Spinor := ⟨a * s.up, a * s.down⟩
/-- The inner product ⟨s|t⟩ = s̄₁t₁ + s̄₂t₂. -/
def inner (s t : Spinor) : Cx := conj s.up * t.up + conj s.down * t.down

/-- The two results of measuring spin along z, and the states they leave. -/
def eigen (r : Bool) : Spinor := if r then ⟨1, 0⟩ else ⟨0, 1⟩

/-- The Born rule: the chance of a result is the squared size of its amplitude. -/
def prob (r : Bool) (s : Spinor) : Rat := normSq (inner (eigen r) s)

/-- Half a turn about z: exp(−iπσ_z/2) = diag(−i, i). A full turn is two of them. -/
def halfTurn (s : Spinor) : Spinor := ⟨-I * s.up, I * s.down⟩
def fullTurn (s : Spinor) : Spinor := halfTurn (halfTurn s)

theorem inner_up (s : Spinor) : inner (eigen true) s = s.up := by
  show conj 1 * s.up + conj 0 * s.down = s.up
  apply Cx.ext' <;> simp [one_re, one_im, zero_re, zero_im] <;> grind

theorem inner_down (s : Spinor) : inner (eigen false) s = s.down := by
  show conj 0 * s.up + conj 1 * s.down = s.down
  apply Cx.ext' <;> simp [one_re, one_im, zero_re, zero_im] <;> grind

theorem inner_add (d s t : Spinor) : inner d (sadd s t) = inner d s + inner d t := by
  unfold inner sadd; grind

theorem fullTurn_eq (s : Spinor) : fullTurn s = ssmul (-1) s := by
  have h := I_mul_I
  unfold fullTurn halfTurn ssmul
  apply Spinor.ext' <;> simp only <;> grind

/-- Three fifths and four fifths: a rational point on the unit circle. -/
def p : Rat := 3 / 5
def q : Rat := 4 / 5
theorem hp : 5 * p = 3 := by have : (3:Rat) / 5 * 5 = 3 := Rat.div_mul_cancel (by grind); unfold p; grind
theorem hq : 5 * q = 4 := by have : (4:Rat) / 5 * 5 = 4 := Rat.div_mul_cancel (by grind); unfold q; grind
theorem pq : p * p + q * q = 1 := by have := hp; have := hq; grind

/-- The state (3/5)·up + (4/5)·down. -/
def tilted : Spinor := ⟨ofRat p, ofRat q⟩

theorem tilted_unit : inner tilted tilted = 1 := by
  have := pq
  unfold inner tilted
  apply Cx.ext' <;> simp [one_re, one_im] <;> grind

theorem prob_tilted : prob true tilted = p * p := by
  unfold prob; rw [inner_up]; exact normSq_ofRat p

theorem pp_between : 0 < p * p ∧ p * p < 1 := by
  have := hp; have := pq
  have a : 0 < p := by grind
  have b : 0 < q := by have := hq; grind
  have := Rat.mul_pos a a; have := Rat.mul_pos b b
  constructor <;> grind

/-! ### Two spins: the singlet pair and its correlations -/

/-- A two-spin state: four amplitudes. -/
structure Pair where
  uu : Cx
  ud : Cx
  du : Cx
  dd : Cx

/-- A direction in space with rational parts: a unit vector. -/
structure Dir where
  x : Rat
  y : Rat
  z : Rat
  unit : Bell.dot x y z x y z = 1

/-- Spin along a direction, σ·n = [[z, x − iy], [x + iy, −z]], acting on one spin. -/
def spinAlong (n : Dir) (s : Spinor) : Spinor :=
  ⟨ofRat n.z * s.up + (ofRat n.x - I * ofRat n.y) * s.down, (ofRat n.x + I * ofRat n.y) * s.up - ofRat n.z * s.down⟩

/-- Alice's spin along a, on the first spin of a pair. -/
def onA (a : Dir) (t : Pair) : Pair :=
  ⟨(spinAlong a ⟨t.uu, t.du⟩).up, (spinAlong a ⟨t.ud, t.dd⟩).up, (spinAlong a ⟨t.uu, t.du⟩).down,
    (spinAlong a ⟨t.ud, t.dd⟩).down⟩

/-- Bob's spin along b, on the second spin. -/
def onB (b : Dir) (t : Pair) : Pair :=
  ⟨(spinAlong b ⟨t.uu, t.ud⟩).up, (spinAlong b ⟨t.uu, t.ud⟩).down, (spinAlong b ⟨t.du, t.dd⟩).up,
    (spinAlong b ⟨t.du, t.dd⟩).down⟩

/-- The singlet, up-down minus down-up, left unnormalized (its squared size is 2) so that no √2 is needed. -/
def singlet : Pair := ⟨0, 1, -1, 0⟩

def pinner (s t : Pair) : Cx := conj s.uu * t.uu + conj s.ud * t.ud + conj s.du * t.du + conj s.dd * t.dd

/-- The singlet's average of an observable X: ⟨ψ|X|ψ⟩/⟨ψ|ψ⟩, with ⟨ψ|ψ⟩ = 2. -/
def avg (X : Pair → Pair) : Rat := (pinner singlet (X singlet)).re / 2

theorem avg_mul (X : Pair → Pair) : avg X * 2 = (pinner singlet (X singlet)).re := Rat.div_mul_cancel (by grind)

theorem cancel2 (x y : Rat) (h : x * 2 = y * 2) : x = y := by grind

/-- The correlation of Alice's and Bob's results. -/
def corr (a b : Dir) : Rat := avg (fun t => onA a (onB b t))

/-- The singlet's correlation is minus the dot product of the two directions. -/
theorem corr_eq (a b : Dir) : corr a b = -Bell.dot a.x a.y a.z b.x b.y b.z := by
  apply cancel2
  unfold corr; rw [avg_mul]
  simp [pinner, singlet, onA, onB, spinAlong, Bell.dot, I, one_re, one_im, zero_re, zero_im]
  grind

theorem avg_one : avg (fun t => t) = 1 := by
  apply cancel2; rw [avg_mul]
  simp [pinner, singlet, one_re, one_im, zero_re, zero_im]; grind

theorem avg_A (a : Dir) : avg (onA a) = 0 := by
  apply cancel2; rw [avg_mul]
  simp [pinner, singlet, onA, spinAlong, I, one_re, one_im, zero_re, zero_im]; grind

theorem avg_B (b : Dir) : avg (onB b) = 0 := by
  apply cancel2; rw [avg_mul]
  simp [pinner, singlet, onB, spinAlong, I, one_re, one_im, zero_re, zero_im]; grind

/-! ### Alice's odds, summed over Bob's results -/

def sgn (b : Bool) : Rat := if b then 1 else -1

/-- The chance that Alice gets result α along a and Bob gets β along b: the singlet's average of the two
projectors (1 + α·σ_a)/2 and (1 + β·σ_b)/2, multiplied out. -/
def joint (a b : Dir) (α β : Bool) : Rat :=
  (avg (fun t => t) + sgn α * avg (onA a) + sgn β * avg (onB b) + sgn α * sgn β * corr a b) / 4

/-- Alice's chance of +1, whatever Bob gets. -/
def aliceProb (a b : Dir) : Rat := joint a b true true + joint a b true false

/-- It is one half, whatever Bob measures: no signal. -/
theorem aliceProb_half (a b : Dir) : aliceProb a b * 2 = 1 := by
  unfold aliceProb joint
  rw [avg_one, avg_A, avg_B]
  generalize corr a b = c
  have e1 : ∀ x : Rat, x / 4 * 4 = x := fun x => Rat.div_mul_cancel (by grind)
  have h1 := e1 (1 + sgn true * 0 + sgn true * 0 + sgn true * sgn true * c)
  have h2 := e1 (1 + sgn true * 0 + sgn false * 0 + sgn true * sgn false * c)
  generalize (1 + sgn true * 0 + sgn true * 0 + sgn true * sgn true * c) / 4 = u at *
  generalize (1 + sgn true * 0 + sgn false * 0 + sgn true * sgn false * c) / 4 = v at *
  have s1 : sgn true = 1 := rfl
  have s2 : sgn false = -1 := rfl
  rw [s1] at h1 h2; rw [s2] at h2
  grind

def xdir : Dir := ⟨1, 0, 0, by unfold Bell.dot; grind⟩
def ydir : Dir := ⟨0, 1, 0, by unfold Bell.dot; grind⟩
def bdir : Dir := ⟨-p, -q, 0, by have := pq; unfold Bell.dot; grind⟩
def ddir : Dir := ⟨-q, p, 0, by have := pq; unfold Bell.dot; grind⟩

/-! ### One step of evolution -/

/-- A step of evolution that keeps total probability: the rotation (x, y) ↦ (p·x + q·y, p·y − q·x) with
p² + q² = 1. -/
def step (s : Spinor) : Spinor := ⟨ofRat p * s.up + ofRat q * s.down, ofRat p * s.down - ofRat q * s.up⟩
def back (s : Spinor) : Spinor := ⟨ofRat p * s.up - ofRat q * s.down, ofRat q * s.up + ofRat p * s.down⟩

theorem back_step (s : Spinor) : back (step s) = s := by
  have := pq
  unfold back step
  apply Spinor.ext' <;> simp only <;> apply Cx.ext' <;> simp <;> grind

theorem step_back (s : Spinor) : step (back s) = s := by
  have := pq
  unfold back step
  apply Spinor.ext' <;> simp only <;> apply Cx.ext' <;> simp <;> grind

/-- The step keeps total probability (the kit's `mix_unitary` with real a and b). -/
theorem step_keeps (s : Spinor) : normSq (step s).up + normSq (step s).down = normSq s.up + normSq s.down := by
  have := pq
  unfold step normSq; simp; grind

/-! ### The pieces handed over -/

def consts : Constants ratScalars := { c := 1, hbar := 1, kB := 1 }

def quanta : Quanta ratScalars where
  Amp := Cx
  real := ofRat
  normSq := Cx.normSq
  i := I
  State := Spinor
  szero := szero
  sadd := sadd
  ssmul := ssmul
  inner := inner
  Obs := Unit
  Outcome := Bool
  prob := fun _ r s => prob r s
  after := fun _ r _ => eigen r
  eigen := fun _ r => eigen r
  Op := Unit
  omul := fun _ _ => ()
  osub := fun _ _ => ()
  ofAmp := fun _ => ()
  position := ()
  momentum := ()
  spreadX := fun _ => 0
  spreadP := fun _ => 0
  fullTurn := fullTurn
  Pair := Pair
  pzero := ⟨0, 0, 0, 0⟩
  both := fun s t => ⟨s.up * t.up, s.up * t.down, s.down * t.up, s.down * t.down⟩
  swap := fun t => ⟨t.uu, t.du, t.ud, t.dd⟩
  PairObs := Empty
  expect := fun o _ => nomatch o
  Kind := Unit
  kindOf := fun _ => ()
  restMass := fun _ => 0
  mass := fun _ => 0
  charge := fun _ => 0
  baryon := fun _ => 0
  spin2 := fun _ => 1
  anti := fun k => k
  photon := ()
  free := fun _ => False
  colourless := fun _ => False
  quark := fun _ => False
  carrier := fun _ => False
  leftHanded := fun _ => False
  rightHanded := fun _ => False
  decays := fun _ => []
  survival := fun _ _ => 0
  becomes := fun _ _ => False
  coulomb := fun _ _ _ => 0
  Wave := Empty
  waveSpeed := fun w => nomatch w
  weakCharge := fun _ => 0
  strongCoupling := fun _ => 0
  separationEnergy := fun _ => 0
  yukawa := fun _ => 0
  hydrogenLevel := fun _ => 0
  boundEnergy := fun _ => False
  SetA := Dir
  SetB := Dir
  corr := corr
  aliceProb := aliceProb

def thermo : Thermo ratScalars where
  Hist := Empty
  fromStart := fun _ => False
  entropy := fun _ _ => 0
  record := fun _ _ _ => False
  eraseHeat := fun _ => 0
  Micro := Spinor
  step := step

def model : Model := { consts := some consts, quanta := some quanta, thermo := some thermo }

/-- Q2: amplitudes add, and the paths up and −up each reach the "up" detector but together give a dark fringe. -/
theorem q2 : Statement .Q2 model := by
  show Goals.Q2 quanta
  have d := Cx.dark 1 (by intro e; have := congrArg Cx.re e; rw [one_re, zero_re] at this; grind)
  refine ⟨inner_add, eigen true, ⟨1, 0⟩, ⟨-1, 0⟩, ?_, ?_, ?_⟩
  · show 0 < normSq (inner (eigen true) ⟨1, 0⟩); rw [inner_up]; exact d.1
  · show 0 < normSq (inner (eigen true) ⟨-1, 0⟩); rw [inner_up]; exact d.2.1
  · show normSq (inner (eigen true) (sadd ⟨1, 0⟩ ⟨-1, 0⟩)) = 0; rw [inner_up]; exact d.2.2

/-- Q3: the Born rule, and the unit state (3/5)·up + (4/5)·down gives "up" with chance 9/25. -/
theorem q3 : Statement .Q3 model := by
  show Goals.Q3 quanta
  refine ⟨fun _ _ _ _ => rfl, (), true, tilted, tilted_unit, ?_, ?_⟩
  · show 0 < prob true tilted; rw [prob_tilted]; exact pp_between.1
  · show prob true tilted < 1; rw [prob_tilted]; exact pp_between.2

/-- Q6: after a result the state is that result's own state, so the same measurement gives it again for sure. -/
theorem q6 : Statement .Q6 model := by
  show Goals.Q6 quanta
  refine ⟨⟨(), true, tilted, ?_, ?_⟩, fun _ r _ _ => ?_⟩
  · show 0 < prob true tilted; rw [prob_tilted]; exact pp_between.1
  · show prob true tilted < 1; rw [prob_tilted]; exact pp_between.2
  · show prob r (eigen r) = 1
    cases r
    · unfold prob; rw [inner_down]; exact normSq_one
    · unfold prob; rw [inner_up]; exact normSq_one

/-- M5: a full turn about z, two half turns diag(−i, i), multiplies a spin-½ state by −1, and two full turns bring
it back. -/
theorem m5 : Statement .M5 model := by
  show Goals.M5 quanta
  refine ⟨⟨eigen true, rfl, ?_⟩, fun (s : Spinor) _ => ⟨fullTurn_eq s, ?_⟩, fun _ h => ?_⟩
  rotate_right
  · have h' : (1 : Nat) % 2 = 0 := h
    omega
  · intro e
    have := congrArg Cx.re (congrArg Spinor.up e)
    have h : ((-1 : Cx) * 1).re = (1 : Cx).re := this
    simp [one_re, one_im] at h
    grind
  · show fullTurn (fullTurn s) = s
    rw [fullTurn_eq, fullTurn_eq]; unfold ssmul
    apply Spinor.ext' <;> simp only <;> grind

theorem chsh_eq (a c b d : Dir) :
    quanta.chsh a c b d = -Bell.chshDot a.x a.y a.z c.x c.y c.z b.x b.y b.z d.x d.y d.z := by
  show corr a b + corr a d + corr c b - corr c d = _
  rw [corr_eq, corr_eq, corr_eq, corr_eq]; unfold Bell.chshDot Bell.dot; grind

/-- Q5: the singlet's correlations are minus dot products of unit directions, so each lies in [−1, 1] and the CHSH
sum squares to at most 8 (Tsirelson, from the Bell kit); the settings x, y against two directions of the 3-4-5
triangle give 2.8; and Alice's chance of +1 is one half whatever Bob measures. -/
theorem q5 : Statement .Q5 model := by
  show Goals.Q5 quanta
  refine ⟨fun (a b : Dir) => ?_, fun (a c b d : Dir) => ?_, ⟨xdir, ydir, bdir, ddir, ?_⟩, fun (a b b' : Dir) => ?_⟩
  · show -1 ≤ corr a b ∧ corr a b ≤ 1
    have := Bell.dot_within_one a.x a.y a.z b.x b.y b.z a.unit b.unit
    rw [corr_eq]; constructor <;> grind
  · show quanta.chsh a c b d * quanta.chsh a c b d ≤ 8
    rw [chsh_eq]
    have := Bell.tsirelson_le a.x a.y a.z c.x c.y c.z b.x b.y b.z d.x d.y d.z a.unit c.unit b.unit d.unit
    generalize Bell.chshDot a.x a.y a.z c.x c.y c.z b.x b.y b.z d.x d.y d.z = w at *
    have e : -w * -w = w * w := by grind
    have key : (-w * -w : Rat) ≤ 8 := by rw [e]; exact this
    exact key
  · show 14 ≤ 5 * quanta.chsh xdir ydir bdir ddir
    rw [chsh_eq]
    have := hp; have := hq
    have e : Bell.chshDot xdir.x xdir.y xdir.z ydir.x ydir.y ydir.z bdir.x bdir.y bdir.z ddir.x ddir.y ddir.z
        = -(p + q) - (p + q) := by
      show Bell.chshDot 1 0 0 0 1 0 (-p) (-q) 0 (-q) p 0 = _
      unfold Bell.chshDot Bell.dot; grind
    rw [e]; have := hp; have := hq
    have e2 : 5 * -(-(p + q) - (p + q)) = 2 * (5 * p) + 2 * (5 * q) := by grind
    have key : (14 : Rat) ≤ 5 * -(-(p + q) - (p + q)) := by rw [e2, hp, hq]; decide +kernel
    exact key
  · have h := aliceProb_half a b; have h' := aliceProb_half a b'
    show 0 ≤ aliceProb a b ∧ aliceProb a b ≤ 1 ∧ aliceProb a b = aliceProb a b'
    refine ⟨by grind, by grind, by grind⟩

/-- T4: the evolution step is undone exactly by its inverse rotation, and it moves "up" somewhere else. -/
theorem t4 : Statement .T4 model := by
  show Goals.T4 thermo
  refine ⟨⟨eigen true, ?_⟩, back, fun x => ⟨back_step x, step_back x⟩⟩
  intro e
  have := congrArg Cx.re (congrArg Spinor.down e)
  have h : (ofRat p * 0 - ofRat q * 1 : Cx).re = (0 : Cx).re := this
  simp [one_re, one_im, zero_re, zero_im] at h
  have := hq
  grind

end QM

def quantumMechanics : Theory := {
  name := "Quantum mechanics (1925–1932)",
  about := "Non-relativistic quantum mechanics as Heisenberg, Schrödinger, Dirac and von Neumann left it: complex amplitudes, the Born rule, unitary evolution and the projection postulate, with no relativity, fields or gravity. The targets it meets are proved for one spin ½ and a pair of them, each from one of the theory's starting rules. Sources: Dirac, The Principles of Quantum Mechanics (1930); von Neumann (1932); Sakurai, Modern Quantum Mechanics; Bell (1964); Clauser, Horne, Shimony and Holt (1969); Tsirelson (1980).",
  model := QM.model,
  met := [⟨.M5, QM.m5⟩, ⟨.Q2, QM.q2⟩, ⟨.Q3, QM.q3⟩, ⟨.Q5, QM.q5⟩, ⟨.Q6, QM.q6⟩, ⟨.T4, QM.t4⟩],
  answers := [
  { id := "M1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M2", evidence := .checked,
    note := "Tunnelling gives alpha decay (Gamow) and a state coupled to a continuum decays exponentially to a good approximation (Weisskopf and Wigner); not in Lean, which needs analysis core Lean lacks.",
    origin := "Gamow (1928); Weisskopf and Wigner (1930)" },
  { id := "M3", evidence := .forcedFit,
    note := "Each kind's mass is a number put into its Schrödinger equation.",
    origin := "Schrödinger (1926)" },
  { id := "M4", evidence := .forcedFit,
    note := "Charges are put in by hand; nothing here makes them whole steps.",
    origin := "Dirac, The Principles of Quantum Mechanics (1930)" },
  { id := "M5", evidence := .proved, proofs := [``QM.m5, ``QM.fullTurn_eq],
    note := "Proved for a spin-½ state of two complex amplitudes: a full turn about z, two half turns diag(−i, i), multiplies it by −1 and two full turns restore it. That a turn acts through half its angle is the theory's rule for spin ½ (Pauli), built into the turn used here.",
    origin := "Pauli (1927); Sakurai, Modern Quantum Mechanics, ch. 3" },
  { id := "M6", evidence := .forcedFit,
    note := "Antisymmetric states for electrons are a rule added to match the periodic table; why spin ½ goes with it needs relativistic field theory.",
    origin := "Pauli (1925); Heisenberg (1926); Dirac (1926)" },
  { id := "M7", evidence := .checked,
    note := "Identical particles are handled by the symmetrization postulate: only symmetric or antisymmetric states are allowed. A starting rule, not proved here.",
    origin := "Dirac (1926); Sakurai, ch. 7" },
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
  { id := "F1", evidence := .borrowed,
    note := "The Coulomb potential is taken over from classical electromagnetism and put into the Schrödinger equation.",
    origin := "Schrödinger (1926)" },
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
  { id := "G2", evidence := .borrowed,
    note := "Newton's potential can be put into the Schrödinger equation, and neutron interference in Earth's field agrees, but gravity itself is not explained.",
    origin := "Colella, Overhauser and Werner (1975)" },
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
  { id := "L1", evidence := .ruledOut,
    note := "The Schrödinger equation is Galilean: velocities add without limit.",
    origin := "Schrödinger (1926)" },
  { id := "L2", evidence := .ruledOut,
    note := "It has no preferred frame, but its frame changes are Galileo's, not Lorentz's.",
    origin := "Sakurai, ch. 2" },
  { id := "L3", evidence := .forcedFit,
    note := "Three space directions and a separate time are assumed." },
  { id := "L4", evidence := .ruledOut,
    note := "A wave packet spreads instantly over all space; nothing limits it to the speed of light.",
    origin := "Hegerfeldt (1974)" },
  { id := "L5", evidence := .ruledOut,
    note := "Time is absolute here: moving clocks don't run slow." },
  { id := "L6", evidence := .ruledOut,
    note := "Galilean boosts commute up to a shift; no rotation is left over. The Thomas factor in fine structure has to be added by hand.",
    origin := "Thomas (1926)" },
  { id := "Q1", evidence := .checked,
    note := "Position and momentum obey xp − px = iħ, a starting rule. No finite matrices can satisfy it (the trace of a commutator is zero), so it needs infinite-dimensional states, which this sheet's two-level pieces and core Lean don't supply.",
    origin := "Born and Jordan (1925); Dirac (1930)" },
  { id := "Q2", evidence := .proved, proofs := [``QM.q2, ``QM.inner_add],
    note := "Proved for the two-level states: amplitudes add, and two paths that each reach a detector cancel to a dark fringe. Superposition is the theory's starting rule.",
    origin := "Dirac (1930), ch. 1" },
  { id := "Q3", evidence := .proved, proofs := [``QM.q3, ``QM.prob_tilted],
    note := "The Born rule is a starting postulate, used here as the definition of the odds; the state (3/5)·up + (4/5)·down gives up with chance 9/25. Deriving the rule from less (Gleason) is not attempted.",
    origin := "Born (1926); Gleason (1957)" },
  { id := "Q4", evidence := .checked,
    note := "Amplitudes are complex by construction, and the quantum score 6√2 in the network game is computed in the paper; the game is not modelled here.",
    origin := "Renou et al., Nature 600 (2021)" },
  { id := "Q5", evidence := .proved, proofs := [``QM.q5, ``QM.corr_eq, ``QM.aliceProb_half],
    note := "Proved for two spin-½ particles in the singlet state: the correlation of spins along unit directions a and b is −a·b, so CHSH squared is at most 8 (Tsirelson) and rational settings from the 3-4-5 triangle reach 2.8; Alice's odds are one half whatever Bob measures. Alice's odds use the expanded form of the projector average.",
    origin := "Bell (1964); Clauser, Horne, Shimony and Holt (1969); Tsirelson (1980)" },
  { id := "Q6", evidence := .proved, proofs := [``QM.q6],
    note := "Proved from the projection postulate: after a result the state is that result's own state, so repeating gives it again. How one result comes about (the measurement problem) is not explained; the postulate is assumed.",
    origin := "von Neumann, Mathematical Foundations of Quantum Mechanics (1932)" },
  { id := "Q7", evidence := .checked, value := some 13598,
    note := "The Schrödinger equation gives hydrogen's levels −13.6 eV/n²: 13.5983 eV to ionize with the reduced mass, inside the range at this precision; finer digits need relativistic and QED corrections. Needs differential equations, not in core Lean.",
    origin := "Schrödinger (1926); Pauli (1926)" },
  { id := "Q8", evidence := .ruledOut, value := some 100000000000000,
    note := "Pauli's spin theory puts g = 2 in by hand, so g/2 = 1 exactly; the measured excess needs QED.",
    origin := "Pauli (1927); Schwinger (1948)" },
  { id := "Q9", evidence := .checked,
    note := "Follows from the commutator by the Cauchy–Schwarz inequality; needs the infinite-dimensional states of Q1, so not in Lean here.",
    origin := "Kennard (1927); Robertson (1929)" },
  { id := "T1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "T2", evidence := .partly,
    note := "Unitary evolution keeps von Neumann's entropy fixed; a rise needs coarse-graining and a low-entropy start, both added from outside.",
    origin := "von Neumann (1932)" },
  { id := "T3", evidence := .borrowed,
    note := "Landauer's bound comes from statistical mechanics with quantum states counted; not derived here.",
    origin := "Landauer (1961)" },
  { id := "T4", evidence := .proved, proofs := [``QM.t4, ``QM.back_step, ``QM.step_keeps],
    note := "Proved for a one-step evolution of the two-level states: a rotation with p² + q² = 1 is undone exactly by its inverse and keeps total probability. Unitary evolution is the theory's starting rule; measurement (Q6) is the exception it doesn't explain.",
    origin := "Schrödinger (1926); Wigner (1931)" },
  { id := "C1", evidence := .checked,
    note := "Evolution commutes with the Hamiltonian, so energy's average and spread stay fixed (a textbook step, not in Lean here).",
    origin := "Ehrenfest (1927); Sakurai, ch. 2" },
  { id := "C2", evidence := .checked,
    note := "Follows from translation symmetry of the Hamiltonian; not in Lean here.",
    origin := "Wigner (1931)" },
  { id := "C3", evidence := .checked,
    note := "Follows from rotation symmetry of the Hamiltonian; not in Lean here.",
    origin := "Wigner (1931)" },
  { id := "C4", evidence := .partly,
    note := "Particle number is fixed and probability obeys a continuity equation, so total charge can't change; but nothing here lets charge move between kinds.",
    origin := "Schrödinger (1926)" },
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
    note := "α is a measured input." },
  { id := "N2", evidence := .forcedFit,
    note := "Both masses are inputs." },
  { id := "N3", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N4", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "N5", evidence := .notYet,
    note := "Says nothing about this." }
] }

end Theories
