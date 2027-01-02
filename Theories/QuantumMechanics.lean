import RealityCheck.Basic
import RealityCheck.SharpPosition
import RealityCheck.Complex
import RealityCheck.Bell
import RealityCheck.Undo
import RealityCheck.Hydrogen
import RealityCheck.MatterWaves
import RealityCheck.Lift
import RealityCheck.ExponentialDecay
import RealityCheck.SmoothCurves
import RealityCheck.GridWaves
import RealityCheck.TwoSpins
import RealityCheck.SpinWaves
import RealityCheck.PairWaves
import RealityCheck.NarrowWave
import RealityCheck.WideGrid
import RealityCheck.RingPhase
import RealityCheck.StraightSteps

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
M5, M7, Q1, Q2, Q3, Q5, Q6, Q10 and T4. Each proof rests on one of the theory's own starting rules (superposition,
the Born rule, the projection postulate, unitary evolution, the half-angle rule for spin ½, the symmetrization
postulate), and the answer's note says which; none of those rules is derived from anything deeper here. Hydrogen's
levels (Q7) come from Schrödinger's radial equation, solved by its series in the shared kit RealityCheck.Hydrogen.
Dec 6, 2026: Q1 (a second measurement axis), M7 (symmetric pair observables) and Q7 added, and three numbers
worked out from declared inputs: the neutron's gravity phase (G13) and its lowest state above a mirror (G14),
from Schrödinger's equation in the potential m·g·z (shared kit RealityCheck.MatterWaves, the
slopes of the Airy state included), and the flux step h/2e (Q12), with the carriers' pair charge written in.

The model the run scores is `exact`, on the constructive reals, and every goal it meets is proved without the
axiom of choice. It is built in three steps:

1. the spin alone, on exact fractions (`quanta`);
2. spin and wave together, still on fractions (`quantaL`): a finite mix of oscillator levels for each spin value, where position and
   momentum act. The spin alone sits inside it with the same chances (`prob_emb`), and the uncertainty principle (Q9) holds on the same
   states (RealityCheck.Oscillator, SharpPosition);
3. the same kit carried to the constructive reals by one step for every goal (RealityCheck.Lift), where two pieces join it that need
   those numbers: an excited atom's decay (M2, RealityCheck.ExponentialDecay), the limit of equal ticks, and two coupled spins (C1 to C3,
   RealityCheck.TwoSpins), whose phases are the limit of first-order steps.

No model made of smooth waves, with a spin at each place, is handed over. For those the same facts are theorems of their own in the
library's kits (SpinWaves, PairWaves, WaveUncertainty, WideGrid), each about waves that bring their own areas, and the answers below
name them. CHANGELOG.md says which earlier pieces this replaced, and when.

The fields the model doesn't use (charges, forces) are left empty or zero.

Domain: quantum and atomic. The non-relativistic theory claims quantum behaviour and atoms; it has no
relativity, no fields and no gravity, so its Galilean answers on the speed limit are outside its domain. Its
wrong answer inside its domain (the electron's magnetic moment, which needs field theory) still counts.
-/

namespace Theories

open RealityCheck RealityCheck.Constructive

namespace QM

open RealityCheck.Cx

/-- A spin-½ state: two complex amplitudes, for spin up and spin down along z. -/
structure Spinor where
  up : Cx Fraction
  down : Cx Fraction

theorem Spinor.ext' {s t : Spinor} (h1 : s.up = t.up) (h2 : s.down = t.down) : s = t := by
  cases s; cases t; simp only at h1 h2; subst h1; subst h2; rfl

def szero : Spinor := ⟨0, 0⟩
def sadd (s t : Spinor) : Spinor := ⟨s.up + t.up, s.down + t.down⟩
def ssmul (a : Cx Fraction) (s : Spinor) : Spinor := ⟨a * s.up, a * s.down⟩
/-- The inner product ⟨s|t⟩ = s̄₁t₁ + s̄₂t₂. -/
def inner (s t : Spinor) : Cx Fraction := conj s.up * t.up + conj s.down * t.down

/-- The two results of measuring spin along z, and the states they leave. -/
def eigen (r : Bool) : Spinor := if r then ⟨1, 0⟩ else ⟨0, 1⟩

/-- The Born rule: the chance of a result is the squared size of its amplitude. -/
def prob (r : Bool) (s : Spinor) : Fraction := normSq (inner (eigen r) s)

/-- Half a turn about z: exp(−iπσ_z/2) = diag(−i, i). A full turn is two of them. -/
def halfTurn (s : Spinor) : Spinor := ⟨-I * s.up, I * s.down⟩
def fullTurn (s : Spinor) : Spinor := halfTurn (halfTurn s)

theorem inner_up (s : Spinor) : inner (eigen true) s = s.up := by
  show conj 1 * s.up + conj 0 * s.down = s.up
  apply Cx.ext' <;> simp [one_re, one_im, zero_re, zero_im] <;> constructive_arith

theorem inner_down (s : Spinor) : inner (eigen false) s = s.down := by
  show conj 0 * s.up + conj 1 * s.down = s.down
  apply Cx.ext' <;> simp [one_re, one_im, zero_re, zero_im] <;> constructive_arith

theorem inner_add (d s t : Spinor) : inner d (sadd s t) = inner d s + inner d t := by
  unfold inner sadd; constructive_arith

theorem fullTurn_eq (s : Spinor) : fullTurn s = ssmul (-1) s := by
  have h := I_mul_I (α := Fraction)
  unfold fullTurn halfTurn ssmul
  apply Spinor.ext' <;> simp only <;> constructive_arith

/-- Three fifths and four fifths: a rational point on the unit circle. -/
def p : Fraction := 3 / 5
def q : Fraction := 4 / 5
theorem hp : 5 * p = 3 := by have : (3:Fraction) / 5 * 5 = 3 := OrderedFieldFacts.div_mul_cancel (by constructive_arith); unfold p; constructive_arith
theorem hq : 5 * q = 4 := by have : (4:Fraction) / 5 * 5 = 4 := OrderedFieldFacts.div_mul_cancel (by constructive_arith); unfold q; constructive_arith
theorem pq : p * p + q * q = 1 := by have := hp; have := hq; constructive_arith

/-- The state (3/5)·up + (4/5)·down. -/
def tilted : Spinor := ⟨ofScalar p, ofScalar q⟩

theorem tilted_unit : inner tilted tilted = 1 := by
  have := pq
  unfold inner tilted
  apply Cx.ext' <;> simp [one_re, one_im] <;> constructive_arith

theorem prob_tilted : prob true tilted = p * p := by
  unfold prob; rw [inner_up]; exact normSq_ofScalar p

theorem pp_between : 0 < p * p ∧ p * p < 1 := by
  have := hp; have := pq
  have a : 0 < p := by constructive_arith
  have b : 0 < q := by have := hq; constructive_arith
  have := OrderedFieldFacts.mul_pos a a; have := OrderedFieldFacts.mul_pos b b
  constructor <;> constructive_arith

/-- The state (−4/5)·up + (3/5)·down, at right angles to `tilted`. -/
def tiltedDown : Spinor := ⟨ofScalar (-q), ofScalar p⟩

theorem tiltedDown_unit : inner tiltedDown tiltedDown = 1 := by
  have := pq
  unfold inner tiltedDown
  apply Cx.ext' <;> simp [one_re, one_im] <;> constructive_arith

/-- Two measurements of spin: along z (`true`), and along a second direction in the x–z plane (`false`) whose
two results leave `tilted` and `tiltedDown` (spin along n = (24/25, 0, −7/25), half-angle cos 3/5, sin 4/5:
`tilted_along` and `tiltedDown_along` below check they are its two states). -/
def eigenAx : Bool → Bool → Spinor
  | true, r => eigen r
  | false, true => tilted
  | false, false => tiltedDown

/-- The Born rule for either measurement. -/
def probAx (o r : Bool) (s : Spinor) : Fraction := normSq (inner (eigenAx o r) s)

/-! ### Two spins: the singlet pair and its correlations -/

/-- A two-spin state: four amplitudes. -/
structure Pair where
  uu : Cx Fraction
  ud : Cx Fraction
  du : Cx Fraction
  dd : Cx Fraction

/-- A direction in space with rational parts: a unit vector. -/
structure Dir where
  x : Fraction
  y : Fraction
  z : Fraction
  unit : Bell.dot x y z x y z = 1

/-- Spin along a direction, σ·n = [[z, x − iy], [x + iy, −z]], acting on one spin. -/
def spinAlong (n : Dir) (s : Spinor) : Spinor :=
  ⟨ofScalar n.z * s.up + (ofScalar n.x - I * ofScalar n.y) * s.down, (ofScalar n.x + I * ofScalar n.y) * s.up - ofScalar n.z * s.down⟩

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

def pinner (s t : Pair) : Cx Fraction := conj s.uu * t.uu + conj s.ud * t.ud + conj s.du * t.du + conj s.dd * t.dd

/-- The singlet's average of an observable X: ⟨ψ|X|ψ⟩/⟨ψ|ψ⟩, with ⟨ψ|ψ⟩ = 2. -/
def avg (X : Pair → Pair) : Fraction := (pinner singlet (X singlet)).re / 2

theorem avg_mul (X : Pair → Pair) : avg X * 2 = (pinner singlet (X singlet)).re := OrderedFieldFacts.div_mul_cancel (by constructive_arith)

theorem cancel2 (x y : Fraction) (h : x * 2 = y * 2) : x = y := by constructive_arith

/-- The correlation of Alice's and Bob's results. -/
def corr (a b : Dir) : Fraction := avg (fun t => onA a (onB b t))

/-- The singlet's correlation is minus the dot product of the two directions. -/
theorem corr_eq (a b : Dir) : corr a b = -Bell.dot a.x a.y a.z b.x b.y b.z := by
  apply cancel2
  unfold corr; rw [avg_mul]
  simp [pinner, singlet, onA, onB, spinAlong, Bell.dot, I, one_re, one_im, zero_re, zero_im]
  constructive_arith

theorem avg_one : avg (fun t => t) = 1 := by
  apply cancel2; rw [avg_mul]
  simp [pinner, singlet, one_re, one_im, zero_re, zero_im]; constructive_arith

theorem avg_A (a : Dir) : avg (onA a) = 0 := by
  apply cancel2; rw [avg_mul]
  simp [pinner, singlet, onA, spinAlong, I, one_re, one_im, zero_re, zero_im]; constructive_arith

theorem avg_B (b : Dir) : avg (onB b) = 0 := by
  apply cancel2; rw [avg_mul]
  simp [pinner, singlet, onB, spinAlong, I, one_re, one_im, zero_re, zero_im]; constructive_arith

/-! ### Alice's odds, summed over Bob's results -/

def sgn (b : Bool) : Fraction := if b then 1 else -1

/-- The chance that Alice gets result α along a and Bob gets β along b: the singlet's average of the two
projectors (1 + α·σ_a)/2 and (1 + β·σ_b)/2, multiplied out. -/
def joint (a b : Dir) (α β : Bool) : Fraction :=
  (avg (fun t => t) + sgn α * avg (onA a) + sgn β * avg (onB b) + sgn α * sgn β * corr a b) / 4

theorem joint4 (a b : Dir) (α β : Bool) : joint a b α β * 4 = 1 + sgn α * sgn β * corr a b := by
  unfold joint; rw [avg_one, avg_A, avg_B, OrderedFieldFacts.div_mul_cancel (by constructive_arith)]; constructive_arith

theorem j_tt (a b : Dir) : joint a b true true * 4 = 1 + corr a b := by
  have := joint4 a b true true; have s1 : sgn true = 1 := rfl; rw [s1] at this; constructive_arith
theorem j_ff (a b : Dir) : joint a b false false * 4 = 1 + corr a b := by
  have := joint4 a b false false; have s1 : sgn false = -1 := rfl; rw [s1] at this; constructive_arith
theorem j_tf (a b : Dir) : joint a b true false * 4 = 1 - corr a b := by
  have := joint4 a b true false; have s1 : sgn true = 1 := rfl; have s2 : sgn false = -1 := rfl
  rw [s1, s2] at this; constructive_arith
theorem j_ft (a b : Dir) : joint a b false true * 4 = 1 - corr a b := by
  have := joint4 a b false true; have s1 : sgn true = 1 := rfl; have s2 : sgn false = -1 := rfl
  rw [s1, s2] at this; constructive_arith

/-- A second right triangle, 20-21-29, whose two directions bring the CHSH sum to 82/29 ≈ 2.8276. -/
def pb : Fraction := 20 / 29
def qb : Fraction := 21 / 29
theorem hp2 : 29 * pb = 20 := by have : (20:Fraction) / 29 * 29 = 20 := OrderedFieldFacts.div_mul_cancel (by constructive_arith); unfold pb; constructive_arith
theorem hq2 : 29 * qb = 21 := by have : (21:Fraction) / 29 * 29 = 21 := OrderedFieldFacts.div_mul_cancel (by constructive_arith); unfold qb; constructive_arith
theorem pq2 : pb * pb + qb * qb = 1 := by have := hp2; have := hq2; constructive_arith

def xdir : Dir := ⟨1, 0, 0, by unfold Bell.dot; constructive_arith⟩
def ydir : Dir := ⟨0, 1, 0, by unfold Bell.dot; constructive_arith⟩
def bdir : Dir := ⟨-pb, -qb, 0, by have := pq2; unfold Bell.dot; constructive_arith⟩
def ddir : Dir := ⟨-qb, pb, 0, by have := pq2; unfold Bell.dot; constructive_arith⟩

/-- The direction of the second measurement: n = (24/25, 0, −7/25), a unit vector. -/
def ndir : Dir := ⟨24 / 25, 0, -7 / 25, by unfold Bell.dot; decide +kernel⟩

/-- `tilted` is the +1 state of spin along n, and `tiltedDown` the −1 state, so the second measurement of the
model is spin along a real direction. -/
theorem tilted_along : spinAlong ndir tilted = tilted := by
  unfold spinAlong ndir tilted p q
  apply Spinor.ext' <;> simp only <;> apply Cx.ext' <;> decide +kernel

theorem tiltedDown_along : spinAlong ndir tiltedDown = ssmul (-1) tiltedDown := by
  unfold spinAlong ndir tiltedDown ssmul p q
  apply Spinor.ext' <;> simp only <;> apply Cx.ext' <;> decide +kernel

/-! ### Nine measurements in a square (contextuality)

Peres and Mermin's square for two spins. The three measurements in any row or column commute, so they can be
made together, and each has results ±1:

    σz on the first      σz on the second     σz on both
    σx on the second     σx on the first      σx on both
    σz, σx               σx, σz               σy on both -/

def zdir : Dir := ⟨0, 0, 1, by unfold Bell.dot; constructive_arith⟩

/-- The measurement in row `j`, column `k` of the square, as it acts on a pair. -/
def sq : Fin 3 → Fin 3 → Pair → Pair
  | 0, 0 => onA zdir
  | 0, 1 => onB zdir
  | 0, 2 => fun t => onA zdir (onB zdir t)
  | 1, 0 => onB xdir
  | 1, 1 => onA xdir
  | 1, 2 => fun t => onA xdir (onB xdir t)
  | 2, 0 => fun t => onA zdir (onB xdir t)
  | 2, 1 => fun t => onA xdir (onB zdir t)
  | 2, 2 => fun t => onA ydir (onB ydir t)

/-- The chance that three measurements A, B, C that can be made together give results α, β, γ in the singlet
state: the average of the three projectors (1 + α·A)/2, (1 + β·B)/2 and (1 + γ·C)/2, multiplied out. -/
def triple (A B C : Pair → Pair) (α β γ : Bool) : Fraction :=
  (avg (fun t => t) + sgn α * avg A + sgn β * avg B + sgn γ * avg C
    + sgn α * sgn β * avg (fun t => A (B t)) + sgn α * sgn γ * avg (fun t => A (C t))
    + sgn β * sgn γ * avg (fun t => B (C t)) + sgn α * sgn β * sgn γ * avg (fun t => A (B (C t)))) / 8

/-- The square's table of chances: row `j` when `row` is true, column `j` when it is false. -/
def square (row : Bool) (j : Fin 3) : Bool → Bool → Bool → Fraction :=
  if row then triple (sq j 0) (sq j 1) (sq j 2) else triple (sq 0 j) (sq 1 j) (sq 2 j)

/-! ### One step of evolution -/

/-- A step of evolution that keeps total probability: the rotation (x, y) ↦ (p·x + q·y, p·y − q·x) with
p² + q² = 1. -/
def step (s : Spinor) : Spinor := ⟨ofScalar p * s.up + ofScalar q * s.down, ofScalar p * s.down - ofScalar q * s.up⟩
def back (s : Spinor) : Spinor := ⟨ofScalar p * s.up - ofScalar q * s.down, ofScalar q * s.up + ofScalar p * s.down⟩

theorem back_step (s : Spinor) : back (step s) = s := by
  have := pq
  unfold back step
  apply Spinor.ext' <;> simp only <;> apply Cx.ext' <;> simp <;> constructive_arith

theorem step_back (s : Spinor) : step (back s) = s := by
  have := pq
  unfold back step
  apply Spinor.ext' <;> simp only <;> apply Cx.ext' <;> simp <;> constructive_arith

/-- The step keeps total probability (the kit's `mix_unitary` with real a and b). -/
theorem step_keeps (s : Spinor) : normSq (step s).up + normSq (step s).down = normSq s.up + normSq s.down := by
  have := pq
  unfold step normSq; simp; constructive_arith

/-! ### Pairs of one kind: symmetric observables -/

/-- Swapping the two particles of a pair. -/
def pswap (t : Pair) : Pair := ⟨t.uu, t.du, t.ud, t.dd⟩

/-- Two particles, one in each state: the product state s ⊗ t. -/
def both (s t : Spinor) : Pair := ⟨s.up * t.up, s.up * t.down, s.down * t.up, s.down * t.down⟩

theorem swap_both (s t : Spinor) : pswap (both s t) = both t s := by
  unfold pswap both
  have e1 : s.up * t.down = t.down * s.up := by constructive_arith
  have e2 : s.down * t.up = t.up * s.down := by constructive_arith
  have e3 : s.up * t.up = t.up * s.up := by constructive_arith
  have e4 : s.down * t.down = t.down * s.down := by constructive_arith
  rw [e1, e2, e3, e4]

/-- Alice's spin on a swapped pair is Bob's spin, swapped. -/
theorem onA_swap (n : Dir) (t : Pair) : onA n (pswap t) = pswap (onB n t) := rfl
theorem onB_swap (n : Dir) (t : Pair) : onB n (pswap t) = pswap (onA n t) := rfl

theorem pinner_swap (s t : Pair) : pinner (pswap s) (pswap t) = pinner s t := by
  unfold pinner pswap; constructive_arith

/-- The pair observables: the total spin of the two along a direction n, σ·n on the first plus σ·n on the second,
as an (unnormalized) expectation value ⟨ψ|S_n|ψ⟩. For two particles of one kind the theory allows only observables
that treat the two alike (the symmetrization postulate); the total spin is one. -/
def totalSpin (n : Dir) (t : Pair) : Fraction := (pinner t (onA n t)).re + (pinner t (onB n t)).re

/-- No total spin tells the two orders of a pair apart. -/
theorem totalSpin_swap (n : Dir) (t : Pair) : totalSpin n (pswap t) = totalSpin n t := by
  unfold totalSpin
  rw [onA_swap, onB_swap, pinner_swap, pinner_swap]
  constructive_arith

/-- The kit of Schrödinger's radial equation, in hartrees: hydrogen's levels −1/(2n²), and the bound energies of
the radial equation (`RealityCheck.Hydrogen`). -/
abbrev hLevel : Nat → Fraction := Hydrogen.level

/-- The kinds: the spin-½ particle every state here describes, and for decay (M2) an atom, its excited state and
the photon the excited atom gives off. -/
inductive Kind
  | spinHalf
  | atom
  | excited
  | photon

/-! ### The pieces handed over -/

def quanta : Quanta fractionScalars where
  Amp := Cx Fraction
  normSq := Cx.normSq
  i := I
  State := Spinor
  szero := szero
  sadd := sadd
  ssmul := ssmul
  inner := inner
  Obs := Bool
  Outcome := Bool
  prob := probAx
  after := fun o r _ _ => eigenAx o r
  fullTurn := fullTurn
  Pair := Pair
  pzero := ⟨0, 0, 0, 0⟩
  both := both
  swap := pswap
  PairObs := Dir
  expect := totalSpin
  Kind := Kind
  kindOf := fun _ => .spinHalf
  restMass := fun _ => (1 : Fraction)
  mass := fun k => match k with | .photon => (0 : Fraction) | _ => 1
  charge := fun _ => (0 : Fraction)
  baryon := fun _ => 0
  spin2 := fun k => match k with | .spinHalf => 1 | .photon => 2 | _ => 0
  anti := fun k => k
  photon := .photon
  free := fun _ => False
  composite := fun _ => False
  colourless := fun _ => False
  quark := fun _ => False
  carrier := fun _ => False
  decays := fun k => match k with | .excited => [[.atom, .photon]] | _ => []
  survival := fun _ _ => (0 : Fraction)
  becomes := fun _ _ => False
  coulomb := fun _ _ _ _ => (0 : Fraction)
  ampere := fun _ _ _ _ => (0 : Fraction)
  Wave := Empty
  waveSpeed := fun w => nomatch w
  weakL := fun _ => (0 : Fraction)
  weakR := fun _ => (0 : Fraction)
  weakStrength := (0 : Fraction)
  strongCoupling := fun _ _ => (0 : Fraction)
  yukawa := fun _ => (0 : Fraction)
  hydrogenLevel := hLevel
  boundEnergy := Hydrogen.schrodingerBound
  SetA := Dir
  SetB := Dir
  joint := joint
  square := square

/-- The state (4/5)·up + (3/5)·down, mostly up like `eigen true`; one step keeps it mostly up while it turns
`eigen true` mostly down. -/
def mostlyUp : Spinor := ⟨ofScalar (4 / 5), ofScalar (3 / 5)⟩

/-- Time and information (T4). The coarse cell is the likelier result of measuring up or down (0 for up, 1 for
down), and the start is two states that are both likelier up. One step of the evolution sends them to different
cells, and the step is undone exactly: a spin echo in one step. -/
def thermo : Thermo fractionScalars where
  Micro := Spinor
  step := step
  micros := [eigen true, mostlyUp]
  cell := fun s => if Cx.normSq s.down ≤ Cx.normSq s.up then 0 else 1
  startCell := 0
  eraseHeat := fun _ => (0 : Fraction)

/-! ### Three numbers worked out from declared inputs (G13, G14, Q12) -/

/-- Local gravity at the ILL, where the neutron's states above a mirror were seen. -/
def gILL : Input :=
  { name := "g_ILL", quantity := "g", num := 98057, den := 10 ^ 4, sigmaNum := 10, unit := "m/s²",
    source := "Local gravity at the Institut Laue–Langevin, Grenoble (45.19° N, about 210 m up), from the WGS 84 normal gravity formula with the free-air correction; computed, not measured on site, so one standard deviation is taken as 0.001 m/s²" }

/-- The measured constants the three numbers use. None is a measurement of the neutron's gravity phase, of its
lowest state above a mirror, or of the flux step. -/
def inputs : List Input := [
  { name := "h", quantity := "h", num := 662607015, den := 10 ^ 42, unit := "J·s",
    source := "Planck's constant, exact by definition (SI, 2019)" },
  { name := "e", quantity := "e", num := 1602176634, den := 10 ^ 28, unit := "C",
    source := "The elementary charge, exact by definition (SI, 2019)" },
  { name := "m_n", quantity := "m_n", num := 167492750056, den := 10 ^ 38, sigmaNum := 85, unit := "kg",
    source := "The neutron's mass, CODATA 2022" },
  { name := "pi", quantity := "pi", num := 314159265358979, den := 100000000000000, source := "mathematics" },
  { name := "lambda_COW", quantity := "lambda_COW", num := 18796, den := 10 ^ 14, sigmaNum := 10, unit := "m",
    source := "The interferometer's neutron wavelength, 1.8796(10) Å, given as data by Littrell, Allman and Werner (1997), as tabulated in Abele and Leeb (2012)" },
  { name := "A_COW", quantity := "A_COW", num := 3026, den := 10 ^ 6, sigmaNum := 1, unit := "m²",
    source := "The area the interferometer's two paths enclose, 30.26(1) cm², given as data by Littrell, Allman and Werner (1997), as tabulated in Abele and Leeb (2012)" },
  { name := "g_MURR", quantity := "g", num := 98001, den := 10 ^ 4, sigmaNum := 10, unit := "m/s²",
    source := "Local gravity at the University of Missouri Research Reactor (38.95° N, about 230 m up), from the WGS 84 normal gravity formula with the free-air correction; computed, not measured at the reactor, so one standard deviation is taken as 0.001 m/s²" },
  gILL,
  { name := "airy_a1", quantity := "airy_zero_1", num := 233810741, den := 10 ^ 8,
    source := "mathematics: the first zero of the Airy function Ai is at −2.33810741… (Abramowitz and Stegun, Handbook of Mathematical Functions, 1964, §10.4)" } ]

open Formula in
/-- G13: the neutron's gravity phase 2π·λ·m²·g·A/h², in units of 0.01 rad (`MatterWaves.cowPhase_eq`). -/
def cowFormula : Formula :=
  .div (.mul (.mul (.mul (.mul (.mul (.mul (.nat 2) (.input "pi")) (.input "lambda_COW")) (.pow (.input "m_n") 2))
    (.input "g_MURR")) (.input "A_COW")) (.nat 100)) (.pow (.input "h") 2)

theorem g13_value :
    ∃ x : Fraction, Formula.Eval (inputEnv fractionScalars inputs) cowFormula x ∧ InRange (sc := fractionScalars) "G13" x := by
  refine ⟨_, .over (.mul (.mul (.mul (.mul (.mul (.mul .nat (.input rfl)) (.input rfl)) (.pow (.input rfl)))
    (.input rfl)) (.input rfl)) .nat) (.pow (.input rfl)) ?_, ?_⟩
  · exact fracNe _ _ (by decide +kernel)
  · exact InRange.of (22125, 22398) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))

/-- The kit's interferometer phase for a parallelogram of area A = L·H, times 100. -/
theorem cowPhase_area {h π m g l L H A : Fraction} (h0 : h ≠ 0) (π0 : π ≠ 0) (l0 : l ≠ 0) (hA : L * H = A) :
    MatterWaves.cowPhase h π m g l L H * 100 = 2 * π * l * (m * m) * g * A * 100 / (h * h) := by
  rw [MatterWaves.cowPhase_eq h0 π0 l0, hA, OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_ring

/-- The formula is that phase at the declared values, for any parallelogram of the declared area. -/
theorem g13_is_cowPhase (L H : Fraction) (hA : L * H = 3026 / 10 ^ 6) :
    MatterWaves.cowPhase (662607015 / 10 ^ 42 : Fraction) (314159265358979 / 100000000000000) (167492750056 / 10 ^ 38)
      (98001 / 10 ^ 4) (18796 / 10 ^ 14) L H * 100
    = 2 * (314159265358979 / 100000000000000) * (18796 / 10 ^ 14) * ((167492750056 / 10 ^ 38) * (167492750056 / 10 ^ 38))
      * (98001 / 10 ^ 4) * (3026 / 10 ^ 6) * 100 / ((662607015 / 10 ^ 42) * (662607015 / 10 ^ 42)) :=
  cowPhase_area (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

open Formula in
/-- Q12: the flux step h/q for carriers of charge q = 2e, in units of 10⁻¹⁸ Wb (`MatterWaves.pair_step`). -/
def fluxFormula : Formula := .div (.mul (.input "h") (.nat (10 ^ 18))) (.mul (.nat 2) (.input "e"))

theorem q12_value :
    ∃ x : Fraction, Formula.Eval (inputEnv fractionScalars inputs) fluxFormula x ∧ InRange (sc := fractionScalars) "Q12" x := by
  refine ⟨_, .over (.mul (.input rfl) .nat) (.mul .nat (.input rfl)) ?_, ?_⟩
  · exact fracNe _ _ (by decide +kernel)
  · exact InRange.of (1240, 2895) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))

open Formula in
/-- G14: the lowest state's turning point a₁·ℓ, with ℓ³ = h²/(8π²m²g) (`MatterWaves.gravLength_hbar`,
`MatterWaves.bounce_turning`), in units of 0.1 µm (the 10²¹ is (10⁷)³). -/
def bounceFormula : Formula :=
  .mul (.input "airy_a1")
    (.root (.div (.mul (.pow (.input "h") 2) (.nat (10 ^ 21)))
      (.mul (.mul (.nat 8) (.pow (.input "pi") 2)) (.mul (.pow (.input "m_n") 2) (.input "g_ILL")))) 3)


/-- The gravitational length in units of 0.1 µm, to six figures. -/
def ellG : Fraction := 586882 / 10000

/-- The value of g, inside two standard deviations of the declared one, at which ℓ is exactly `ellG`: the
rationals have no cube roots, so the number is worked out there instead of at the declared g. -/
def gILL' : Fraction :=
  (662607015 / 10 ^ 42) * (662607015 / 10 ^ 42) * fracOfInt (10 ^ 21) /
    (8 * ((314159265358979 / 100000000000000) * (314159265358979 / 100000000000000))
      * ((167492750056 / 10 ^ 38) * (167492750056 / 10 ^ 38)) * (ellG * ellG * ellG))

theorem gILL'_near : Near (sc := fractionScalars) gILL' (gILL.value fractionScalars) (2 * gILL.sigma fractionScalars) :=
  ⟨fracLe _ _ (by decide +kernel), fracLe _ _ (by decide +kernel)⟩

theorem g14_value : ∃ x : Fraction, Formula.Eval (overrideEnv fractionScalars inputs "g_ILL" gILL') bounceFormula x ∧
    InRange (sc := fractionScalars) "G14" x := by
  refine ⟨_, .mul (.input rfl) (.root (.over (.mul (.pow (.input rfl)) .nat)
    (.mul (.mul .nat (.pow (.input rfl))) (.mul (.pow (.input rfl)) (.input rfl))) ?_) (y := ellG) ?_ ?_), ?_⟩
  · exact fracNe _ _ (by decide +kernel)
  · exact fracLe _ _ (by decide +kernel)
  · exact fracEq _ _ (by decide +kernel)
  · exact InRange.of (83, 161) (by decide) (fracLe _ _ (by decide +kernel)) (fracLe _ _ (by decide +kernel))

theorem g14_within : InputsWithin fractionScalars inputs (overrideEnv fractionScalars inputs "g_ILL" gILL') :=
  within_override fractionScalars inputs (i₀ := gILL) rfl gILL'_near

/-- At that g, ℓ = `ellG`·10⁻⁷ m is the gravitational length (2m²gℓ³ = ħ²), so the Airy state of the kit has
energy m·g·ℓ·a₁ and turns back at the height a₁·ℓ. -/
theorem g14_gravLength :
    2 * (167492750056 / 10 ^ 38) * (167492750056 / 10 ^ 38) * gILL' * ((ellG / 10 ^ 7) * (ellG / 10 ^ 7) * (ellG / 10 ^ 7))
      = (662607015 / 10 ^ 42) / (2 * (314159265358979 / 100000000000000))
        * ((662607015 / 10 ^ 42) / (2 * (314159265358979 / 100000000000000))) :=
  of_decide_eq_true (by decide +kernel)

/-- The three numbers, rounded to the targets' units. -/
def predictQM (k : String) : Option Int :=
  if k = "G13" then some 22378 else if k = "G14" then some 137 else if k = "Q12" then some 2068 else none

/-- The finite core: every piece above, in the rationals. -/
def modelQ : Model := { quanta := some quanta, thermo := some thermo, predict := predictQM }


/-- The three derived numbers, on the fractions. -/
def derivedQ : List (Derived fractionScalars inputs) := [
  { key := "G13", formula := cowFormula, note := "2π·λ·m²·g·A/h², in units of 0.01 rad", proof := Derived.atDeclared g13_value },
  { key := "G14", formula := bounceFormula,
    note := "a₁·(h²/(8π²m²g))^(1/3), in units of 0.1 µm, at a g within two standard deviations of the declared one",
    proof := ⟨_, g14_within, g14_value⟩ },
  { key := "Q12", formula := fluxFormula, note := "h/2e, in units of 10⁻¹⁸ Wb", proof := Derived.atDeclared q12_value } ]

theorem g13Q : Statement .G13 modelQ := NumGoal.of 22378 rfl (by decide)
theorem g14Q : Statement .G14 modelQ := NumGoal.of 137 rfl (by decide)
theorem q12Q : Statement .Q12 modelQ := NumGoal.of 2068 rfl (by decide)

def pathA : Spinor := ⟨1, 1⟩
def pathB : Spinor := ⟨-1, 1⟩

/-- Q2: the paths (1, 1) and (−1, 1) each reach the "up" detector, together they give it a dark fringe, and the
"down" detector still clicks. -/
theorem q2Q : Statement .Q2 modelQ := by
  show Goals.Q2 quanta
  refine ⟨true, true, false, pathA, pathB, ?_, ?_, ?_, ?_⟩
  · show (0:Fraction) < normSq (inner (eigen true) pathA); rw [inner_up]; decide +kernel
  · show (0:Fraction) < normSq (inner (eigen true) pathB); rw [inner_up]; decide +kernel
  · show normSq (inner (eigen true) (sadd pathA pathB)) = (0:Fraction); rw [inner_up]; decide +kernel
  · show (0:Fraction) < normSq (inner (eigen false) (sadd pathA pathB)); rw [inner_down]; decide +kernel

/-- A squared size is a quadratic form, so it has no three-way term. -/
theorem third_zero (u v w : Cx Fraction) :
    normSq (u + v + w) - normSq (u + v) - normSq (u + w) - normSq (v + w) + normSq u + normSq v + normSq w = 0 := by
  have h : ∀ z w : Cx Fraction, normSq (z + w) = (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) :=
    fun _ _ => rfl
  have h3 : normSq (u + v + w)
      = (u.re + v.re + w.re) * (u.re + v.re + w.re) + (u.im + v.im + w.im) * (u.im + v.im + w.im) := rfl
  rw [h3, h u v, h u w, h v w]; unfold normSq; constructive_arith

theorem tol_ok (t x y z : Fraction) (ht : t = 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    t - 0 ≤ 36 * (x + y + z) / 10000 ∧ 0 - t ≤ 36 * (x + y + z) / 10000 := by
  have e : 36 * (x + y + z) / 10000 * 10000 = 36 * (x + y + z) := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  generalize 36 * (x + y + z) / 10000 = d at *
  subst ht; constructor <;> constructive_arith

/-- Q3: chances are squared sizes of amplitudes that add (the Born rule), so the three-path term is exactly
zero, inside any window; and pairs do interfere (Q2). -/
theorem q3Q : Statement .Q3 modelQ := by
  refine (Agreement.Q3_iff (α := Fraction) quanta).mpr ?_
  refine ⟨fun (o r : Bool) (a b c : Spinor) x y z hx _ hy _ hz _ => ?_, q2Q⟩
  refine tol_ok _ x y z ?_ hx hy hz
  show normSq (inner (eigenAx o r) (sadd (sadd a b) c)) - normSq (inner (eigenAx o r) (sadd a b))
      - normSq (inner (eigenAx o r) (sadd a c)) - normSq (inner (eigenAx o r) (sadd b c))
      + normSq (inner (eigenAx o r) a) + normSq (inner (eigenAx o r) b) + normSq (inner (eigenAx o r) c) = (0:Fraction)
  simp only [inner_add]
  exact third_zero _ _ _

/-- Q6: after a result the state is that result's own state, so the same measurement gives it again for sure. -/
theorem q6Q : Statement .Q6 modelQ := by
  refine (Agreement.Q6_iff (α := Fraction) quanta (fun o r _ => eigenAx o r) fun _ _ _ _ => rfl).mpr ?_
  refine ⟨⟨true, true, tilted, ?_, ?_⟩, fun (o r : Bool) _ _ => ?_⟩
  · show 0 < prob true tilted; rw [prob_tilted]; exact pp_between.1
  · show prob true tilted < 1; rw [prob_tilted]; exact pp_between.2
  · show probAx o r (eigenAx o r) = 1
    cases o <;> cases r
    · show normSq (inner tiltedDown tiltedDown) = 1; rw [tiltedDown_unit]; exact normSq_one
    · show normSq (inner tilted tilted) = 1; rw [tilted_unit]; exact normSq_one
    · show normSq (inner (eigen false) (eigen false)) = 1; rw [inner_down]; exact normSq_one
    · show normSq (inner (eigen true) (eigen true)) = 1; rw [inner_up]; exact normSq_one

/-- Q1: measure spin along z and get up; it repeats for sure. Measure along n in between and get +1 (chance 9/25);
then z gives up again only with chance 9/25. The projection postulate, with two axes. -/
theorem q1Q : Statement .Q1 modelQ := by
  refine (Agreement.Q1_iff (α := Fraction) quanta (fun o r _ => eigenAx o r) fun _ _ _ _ => rfl).mpr ?_
  refine ⟨true, false, true, true, eigen true, ?_, ?_, ?_, ?_⟩
  · show (0 : Fraction) < normSq (inner (eigen true) (eigen true)); rw [inner_up]; decide +kernel
  · show normSq (inner (eigen true) (eigen true)) = (1 : Fraction); rw [inner_up]; decide +kernel
  · show (0 : Fraction) < normSq (inner tilted (eigen true)); unfold tilted p q; decide +kernel
  · show prob true tilted < 1; rw [prob_tilted]; exact pp_between.2

/-- M7: swapping a pair's two particles exchanges them; the pair observables (total spin along any direction)
can't tell the two orders apart; every state of the one kind has its mass; up and down can share a pair; and the
total spin along z tells "both up" from nothing at all. -/
theorem m7Q : Statement .M7 modelQ := by
  refine (Agreement.M7_iff (α := Fraction) quanta).mpr ?_
  refine ⟨swap_both, fun (n : Dir) s t _ => ?_, fun _ => rfl, ⟨eigen true, eigen false, ?_, rfl, ?_⟩,
    ⟨zdir, both (eigen true) (eigen true), ⟨0, 0, 0, 0⟩, ?_⟩⟩
  · show totalSpin n (both t s) = totalSpin n (both s t)
    rw [← swap_both s t, totalSpin_swap]
  · intro e
    have h := congrArg (fun x : Spinor => x.up.re) e
    exact absurd h (by decide +kernel)
  · intro e
    have h := congrArg (fun x : Pair => x.ud.re) e
    exact absurd h (by decide +kernel)
  · show totalSpin zdir (both (eigen true) (eigen true)) ≠ totalSpin zdir ⟨0, 0, 0, 0⟩
    unfold totalSpin; decide +kernel

/-- Q7: hydrogen's levels from Schrödinger's radial equation. Its bound energies, the energies at which the
series solution is a polynomial, are exactly −1/(2n²) (`Hydrogen.schrodingerBound_iff`); they rise in steps, stay
below zero, crowd up to it, and their gaps follow 1 − 1/n². -/
theorem q7Q : Statement .Q7 modelQ := by
  show Goals.Q7 quanta
  refine ⟨fun n => ⟨Hydrogen.level_steps n, Hydrogen.level_neg n⟩, fun ε hε => Hydrogen.level_crowd (α := Fraction) ε hε,
    fun x => Hydrogen.schrodingerBound_iff x, Hydrogen.level_ratio (α := Fraction)⟩

/-- M5: a full turn about z, two half turns diag(−i, i), multiplies a spin-½ state by −1, and two full turns bring
it back. -/
theorem m5Q : Statement .M5 modelQ := by
  show Goals.M5 quanta
  refine ⟨⟨eigen true, rfl, ?_⟩, fun (s : Spinor) _ => ⟨fullTurn_eq s, ?_⟩, fun _ h => ?_⟩
  rotate_right
  · have h' : (1 : Nat) % 2 = 0 := h
    constructive_arith
  · intro e
    have := congrArg Cx.re (congrArg Spinor.up e)
    have h : ((-1 : Cx Fraction) * 1).re = (1 : Cx Fraction).re := this
    simp [one_re, one_im] at h
    constructive_arith
  · show fullTurn (fullTurn s) = s
    rw [fullTurn_eq, fullTurn_eq]; unfold ssmul
    apply Spinor.ext' <;> simp only <;> constructive_arith

/-- Each side's own odds are one half, whatever the other side measures. -/
theorem alice_half (a b : Dir) : joint a b true true + joint a b true false = 1 / 2 := by
  have := j_tt a b; have := j_tf a b; constructive_linarith
theorem bob_half (a b : Dir) : joint a b true true + joint a b false true = 1 / 2 := by
  have := j_tt a b; have := j_ft a b; constructive_linarith

/-- The correlation worked out from the table of joint chances is the singlet's correlation. -/
theorem gcorr (a b : Dir) : quanta.corr a b = corr a b := by
  show joint a b true true + joint a b false false - joint a b true false - joint a b false true = corr a b
  have := j_tt a b; have := j_ff a b; have := j_tf a b; have := j_ft a b; constructive_arith

theorem sum4 (w x y z w' x' y' z' : Fraction) (h1 : w = w') (h2 : x = x') (h3 : y = y') (h4 : z = z') :
    w + x + y - z = w' + x' + y' - z' := by subst h1 h2 h3 h4; rfl

theorem chsh_eq (a c b d : Dir) :
    quanta.chsh a c b d = -Bell.chshDot a.x a.y a.z c.x c.y c.z b.x b.y b.z d.x d.y d.z := by
  refine (sum4 _ _ _ _ _ _ _ _ (gcorr a b) (gcorr a d) (gcorr c b) (gcorr c d)).trans ?_
  rw [corr_eq, corr_eq, corr_eq, corr_eq]; unfold Bell.chshDot Bell.dot; constructive_arith

theorem reach (w : Fraction) (h : w = 2 * pb + 2 * qb) : 28266 ≤ 10000 * w := by
  have := hp2; have := hq2; constructive_arith

/-- Q5: the singlet's table of joint chances. Each chance is (1 ± correlation)/4, so none is negative and the
four add to 1; each side's own odds are one half whatever the other measures; and the settings x, y against two
directions of the 20-21-29 triangle give 82/29 ≈ 2.8276. (Quantum theory also caps the CHSH sum at 2√2,
Tsirelson's bound, proved in the Bell kit; the goal no longer asks for it.) -/
theorem q5Q : Statement .Q5 modelQ := by
  show Goals.Q5 quanta
  refine ⟨fun (a b : Dir) x y => ?_, fun (a b : Dir) => ?_, fun (a b b' : Dir) => ?_, fun (a a' b : Dir) => ?_,
    ⟨xdir, ydir, bdir, ddir, ?_⟩⟩
  · show 0 ≤ joint a b x y
    have h := Bell.dot_within_one a.x a.y a.z b.x b.y b.z a.unit b.unit
    have e := corr_eq a b
    have := j_tt a b; have := j_ff a b; have := j_tf a b; have := j_ft a b
    cases x <;> cases y <;> constructive_arith
  · show joint a b true true + joint a b true false + joint a b false true + joint a b false false = 1
    have := j_tt a b; have := j_ff a b; have := j_tf a b; have := j_ft a b; constructive_arith
  · show joint a b true true + joint a b true false = joint a b' true true + joint a b' true false
    rw [alice_half, alice_half]
  · show joint a b true true + joint a b false true = joint a' b true true + joint a' b false true
    rw [bob_half, bob_half]
  · refine reach _ ?_
    rw [chsh_eq]
    show -Bell.chshDot 1 0 0 0 1 0 (-pb) (-qb) 0 (-qb) pb 0 = 2 * pb + 2 * qb
    unfold Bell.chshDot Bell.dot; constructive_arith

/-- A scalar of this sheet read as the rational it is. -/
def asFraction (x : Fraction) : Fraction := x

theorem square_nn : ∀ (row : Bool) (j : Fin 3) (x y z : Bool), decide ((0 : Fraction) ≤ square row j x y z) = true := by
  decide +kernel

theorem square_total : ∀ (row : Bool) (j : Fin 3),
    decide (square row j true true true + square row j true true false + square row j true false true
      + square row j true false false + square row j false true true + square row j false true false
      + square row j false false true + square row j false false false = (1 : Fraction)) = true := by
  decide +kernel

theorem square_odds : ∀ j k : Fin 3,
    decide (asFraction (quanta.squareOdds true j k) = asFraction (quanta.squareOdds false k j)) = true := by
  decide +kernel

theorem square_sum : decide ((538 : Fraction) ≤ 100 * asFraction quanta.squareSum) = true := by decide +kernel

/-- Q10: the singlet's table of chances for the nine measurements of the square. Each row's and column's chances
are the average of its three projectors, so none is negative and each eight add to 1; a measurement's own odds
are one half in its row and in its column; every row's product is +1 for certain and so are the first two
columns', while the third column's is −1 for certain, so the sum is 6. Lean works the table out from the
operators and the state. -/
theorem q10Q : Statement .Q10 modelQ := by
  show Goals.Q10 quanta
  have h1 := fun row j x y z => of_decide_eq_true (square_nn row j x y z)
  have h2 := fun row j => of_decide_eq_true (square_total row j)
  have h3 := fun j k => of_decide_eq_true (square_odds j k)
  have h4 := of_decide_eq_true square_sum
  exact ⟨h1, h2, h3, h4⟩

/-- T4: two states that are both likelier up are sent by one step to different cells, and the step is undone
exactly by `back`. -/
theorem t4Q : Statement .T4 modelQ := by
  show Goals.T4 thermo
  refine ⟨by decide +kernel, ⟨1, by decide +kernel⟩, back, fun x => ⟨back_step x, step_back x⟩⟩

/-! ### Spin and motion together, still on the fractions

The pieces above are the spin alone. Here a state is a spin and a wave together: a finite mix of oscillator levels for each
spin value (`RealityCheck/Oscillator.lean`), where position and momentum act. The spin alone sits inside it as the ground
level (`emb`), with the same chances (`prob_emb`), so what was shown above carries over; and on the same states the
uncertainty bound holds, and position can be made as sharp as you like (`SharpPosition.lean`). The sheet's model is this kit,
`quantaL`, carried to the constructive reals, below. -/

open RealityCheck.Oscillator (Levels Mix)
open RealityCheck.Oscillator.Levels (len)

/-- A spin with its wave on the ground level. -/
def emb (s : Spinor) : Levels := Levels.mk
  { amp := fun b n => if n = 0 then (if b then s.up else s.down) else 0
    top := 1
    ends := fun _ _ h => ite_eq_right (Nat.ne_of_gt h) }

theorem emb_add (s t : Spinor) : Levels.add (emb s) (emb t) = emb (sadd s t) := Levels.sound fun b n => by
  show (if n = 0 then _ else 0) + (if n = 0 then _ else 0) = if n = 0 then _ else (0 : Cx Fraction)
  split
  · cases b <;> rfl
  · constructive_ring

/-- What a spin result leaves of the wave: on each level, the amplitude ⟨e|sₙ⟩ for that result's spin state e. -/
def readTable (e : Spinor) (b b' : Bool) : Cx Fraction :=
  if b then (if b' then conj e.up else conj e.down) else 0
def read (e : Spinor) (s : Levels) : Levels := s.onSpin (readTable e)

/-- The Born rule for a spin and its wave: the squared length of what the result leaves. -/
def probL (o r : Bool) (s : Levels) : Fraction := len (read (eigenAx o r) s)

theorem read_add (e : Spinor) (s t : Levels) : read e (s.add t) = (read e s).add (read e t) := by
  induction s using Levels.ind; induction t using Levels.ind
  refine Levels.sound fun b n => ?_
  show _ * (_ + _) + _ * (_ + _) = _ * _ + _ * _ + (_ * _ + _ * _); constructive_ring

theorem prob_emb (o r : Bool) (s : Spinor) : probL o r (emb s) = probAx o r s := by
  show (0 + ofScalar 1 * (conj (conj (eigenAx o r).up * s.up + conj (eigenAx o r).down * s.down)
      * (conj (eigenAx o r).up * s.up + conj (eigenAx o r).down * s.down)
    + conj (0 * s.up + 0 * s.down) * (0 * s.up + 0 * s.down))).re = normSq (inner (eigenAx o r) s)
  unfold inner
  generalize conj (eigenAx o r).up * s.up + conj (eigenAx o r).down * s.down = z
  rw [show (0 : Cx Fraction) * s.up + 0 * s.down = 0 by constructive_ring]
  rw [show (0 : Cx Fraction) + ofScalar 1 * (conj z * z + conj 0 * 0) = conj z * z by
    rw [show ofScalar 1 = (1 : Cx Fraction) from rfl]; constructive_ring]
  unfold normSq; simp; constructive_ring

theorem len_add (s t : Levels) : len (s.add t) = len s + len t + 2 * (s.inner t).re := by
  have h := Levels.len_mix 1 1 s t
  rw [Levels.smul_one, Levels.smul_one, normSq_one] at h
  rw [h, show conj (1 : Cx Fraction) * 1 * s.inner t = s.inner t by
    rw [show conj (1 : Cx Fraction) = 1 from ext' rfl (by decide +kernel)]; constructive_ring]
  constructive_ring

/-- A squared length has no three-way term. -/
theorem third_len (a b c : Levels) :
    len ((a.add b).add c) - len (a.add b) - len (a.add c) - len (b.add c) + len a + len b + len c = 0 := by
  have h : ((a.add b).inner c).re = (a.inner c).re + (b.inner c).re := by rw [Levels.add_inner]; rfl
  rw [len_add (a.add b), h, len_add, len_add, len_add]; constructive_ring

/-- A full turn about z, two half turns diag(−i, i) on every level: it multiplies the state by −1. -/
def halfTurnL (s : Levels) : Levels := s.onSpin fun b b' => if b = b' then (if b then -I else I) else 0
def fullTurnL (s : Levels) : Levels := halfTurnL (halfTurnL s)
theorem fullTurnL_eq (s : Levels) : fullTurnL s = s.smul (-1) := by
  induction s using Levels.ind with | h s =>
  have i2 := I_mul_I (α := Fraction)
  refine Levels.sound fun b n => ?_
  cases b
  · show 0 * (-I * s.amp true n + 0 * s.amp false n) + I * (0 * s.amp true n + I * s.amp false n) = -1 * s.amp false n
    rw [← i2]; constructive_ring
  · show -I * (-I * s.amp true n + 0 * s.amp false n) + 0 * (0 * s.amp true n + I * s.amp false n) = -1 * s.amp true n
    rw [← i2]; constructive_ring

/-! Two particles: a two-spin state for each pair of levels. -/

structure PairMix where
  at_ : Nat → Nat → Pair
  top : Nat
  ends : ∀ m n, top ≤ m ∨ top ≤ n → at_ m n = ⟨0, 0, 0, 0⟩
def PairMix.setoid : Setoid PairMix :=
  ⟨fun P Q => ∀ m n, P.at_ m n = Q.at_ m n, fun _ _ _ => rfl, fun h m n => (h m n).symm, fun h k m n => (h m n).trans (k m n)⟩
def PairL : Type := Quotient PairMix.setoid

/-- Total spin along n, summed over every pair of levels up to N, each with its length. -/
def spinTerm (n : Dir) (P : PairMix) (i j : Nat) : Cx Fraction :=
  ofScalar (Mix.weight i * Mix.weight j * totalSpin n (P.at_ i j))
def spinSum (n : Dir) (P : PairMix) (N : Nat) : Cx Fraction := Oscillator.sum (fun i => Oscillator.sum (spinTerm n P i) N) N

theorem spinTerm_end (n : Dir) (P : PairMix) {i j : Nat} (h : P.top ≤ i ∨ P.top ≤ j) : spinTerm n P i j = 0 := by
  unfold spinTerm
  rw [P.ends i j h, show totalSpin n ⟨0, 0, 0, 0⟩ = 0 by unfold totalSpin pinner; simp [zero_re, zero_im]; constructive_ring]
  exact ext' (by simp [zero_re]; constructive_ring) rfl

theorem sum_zero (N : Nat) : Oscillator.sum (fun _ => 0) N = 0 :=
  Oscillator.sum_stop (M := 0) (fun _ _ => rfl) (Nat.zero_le N)

/-- The sum may run as far as you like past the pair's end. -/
theorem spinSum_past (n : Dir) (P : PairMix) {N : Nat} (h : P.top ≤ N) : spinSum n P N = spinSum n P P.top := by
  unfold spinSum
  rw [show Oscillator.sum (fun i => Oscillator.sum (spinTerm n P i) N) N
      = Oscillator.sum (fun i => Oscillator.sum (spinTerm n P i) P.top) N from Oscillator.sum_congr fun i _ =>
        Oscillator.sum_stop (fun j hj => spinTerm_end n P (Or.inr hj)) h]
  exact Oscillator.sum_stop (fun i hi => (Oscillator.sum_congr fun j _ => spinTerm_end n P (Or.inl hi)).trans (sum_zero _)) h

theorem spinSum_congr (n : Dir) {P Q : PairMix} (h : ∀ i j, P.at_ i j = Q.at_ i j) : spinSum n P P.top = spinSum n Q Q.top := by
  rw [← spinSum_past n P (Nat.le_add_right P.top Q.top), ← spinSum_past n Q (Nat.le_add_left Q.top P.top)]
  exact Oscillator.sum_congr fun i _ => Oscillator.sum_congr fun j _ => by unfold spinTerm; rw [h]

def expectL (n : Dir) (P : PairL) : Fraction :=
  Quotient.lift (fun P : PairMix => (spinSum n P P.top).re) (fun _ _ h => congrArg Cx.re (spinSum_congr n h)) P

def swapMix (P : PairMix) : PairMix where
  at_ i j := pswap (P.at_ j i)
  top := P.top
  ends i j h := by rw [P.ends j i h.symm]; rfl
def swapL : PairL → PairL :=
  Quotient.lift (fun P => Quotient.mk _ (swapMix P)) fun _ _ h => Quotient.sound fun i j => congrArg pswap (h j i)

/-- The two spins at levels i and j, multiplied out. -/
def bothMix (s t : Mix) : PairMix where
  at_ i j := both ⟨s.amp true i, s.amp false i⟩ ⟨t.amp true j, t.amp false j⟩
  top := s.top + t.top
  ends i j h := by
    have z : ∀ x : Cx Fraction, 0 * x = 0 ∧ x * 0 = 0 := fun x => ⟨by constructive_ring, by constructive_ring⟩
    unfold both
    rcases h with h | h
    · simp only [s.ends _ i (Nat.le_trans (Nat.le_add_right _ _) h), z]
    · simp only [t.ends _ j (Nat.le_trans (Nat.le_add_left _ _) h), z]
def bothL : Levels → Levels → PairL :=
  Quotient.lift₂ (fun s t => Quotient.mk _ (bothMix s t)) fun _ _ _ _ h k => Quotient.sound fun i j => by
    show both _ _ = both _ _; rw [h true i, h false i, k true j, k false j]
def pzeroL : PairL := Quotient.mk _ ⟨fun _ _ => ⟨0, 0, 0, 0⟩, 0, fun _ _ _ => rfl⟩

theorem swapL_both (s t : Levels) : swapL (bothL s t) = bothL t s := by
  induction s using Levels.ind; induction t using Levels.ind
  exact Quotient.sound fun i j => swap_both _ _

/-- The order of a double sum doesn't matter. -/
theorem sum_comm (f : Nat → Nat → Cx Fraction) (M : Nat) : ∀ N,
    Oscillator.sum (fun i => Oscillator.sum (f i) M) N = Oscillator.sum (fun j => Oscillator.sum (fun i => f i j) N) M
  | 0 => (sum_zero M).symm
  | N + 1 => by
    show Oscillator.sum (fun i => Oscillator.sum (f i) M) N + Oscillator.sum (f N) M = _
    rw [sum_comm f M N, ← Oscillator.sum_add]; rfl

/-- No total spin tells the two orders of a pair apart. -/
theorem expectL_swap (n : Dir) (P : PairL) : expectL n (swapL P) = expectL n P := by
  induction P using Quotient.ind with | _ P =>
  show (spinSum n (swapMix P) P.top).re = (spinSum n P P.top).re
  unfold spinSum
  rw [sum_comm (spinTerm n P)]
  exact congrArg Cx.re (Oscillator.sum_congr fun i _ => Oscillator.sum_congr fun j _ => by
    show ofScalar (_ * _ * totalSpin n (pswap _)) = ofScalar _
    rw [totalSpin_swap, OrderedFieldFacts.mul_comm (Mix.weight i)])

/-- The exact pieces, with spin and motion together. After a result the spin is that result's own state and the wave is
back on the ground level: a measurement that also sets the particle down at rest. (Keeping the wave's shape takes the root of its
length, which a fraction needn't have; `SpinWaves.asks_agree` keeps it, for waves with a spin at each place.) -/
def quantaL : Quanta fractionScalars :=
  { quanta with
    Amp := Cx Fraction
    normSq := Cx.normSq
    i := I
    State := Levels
    szero := Levels.zero
    sadd := Levels.add
    ssmul := Levels.smul
    inner := Levels.inner
    Obs := Bool
    Outcome := Bool
    prob := probL
    after := fun o r _ _ => emb (eigenAx o r)
    xOp := Levels.x
    pOp := Levels.p
    fullTurn := fullTurnL
    Pair := PairL
    pzero := pzeroL
    both := bothL
    swap := swapL
    PairObs := Dir
    expect := expectL
    Kind := Kind
    kindOf := fun _ => .spinHalf
    restMass := fun _ => (1 : Fraction) }

/-- ħ = 1, the unit of action; the constants no target here needs are left 0. -/
def constsL : Constants fractionScalars := { c := (0 : Fraction), hbar := (1 : Fraction), kB := (0 : Fraction), year := (0 : Fraction) }

theorem q2L : Goals.Q2 quantaL := by
  obtain ⟨(o : Bool), (r : Bool), (r' : Bool), (s : Spinor), (t : Spinor), h1, h2, h3, h4⟩ := q2Q
  refine ⟨o, r, r', emb s, emb t, ?_, ?_, ?_, ?_⟩
  · show (0 : Fraction) < probL o r (emb s); rw [prob_emb]; exact h1
  · show (0 : Fraction) < probL o r (emb t); rw [prob_emb]; exact h2
  · show probL o r ((emb s).add (emb t)) = (0 : Fraction); rw [emb_add, prob_emb]; exact h3
  · show (0 : Fraction) < probL o r' ((emb s).add (emb t)); rw [emb_add, prob_emb]; exact h4

theorem q3L : Goals.Q3 quantaL := by
  refine (Agreement.Q3_iff (α := Fraction) quantaL).mpr ?_
  refine ⟨fun (o r : Bool) (a b c : Levels) x y z hx _ hy _ hz _ => ?_, q2L⟩
  refine tol_ok _ x y z ?_ hx hy hz
  show len (read (eigenAx o r) ((a.add b).add c)) - len (read (eigenAx o r) (a.add b)) - len (read (eigenAx o r) (a.add c))
    - len (read (eigenAx o r) (b.add c)) + len (read (eigenAx o r) a) + len (read (eigenAx o r) b)
    + len (read (eigenAx o r) c) = (0 : Fraction)
  simp only [read_add]
  exact third_len _ _ _

theorem again (o r : Bool) : probAx o r (eigenAx o r) = 1 :=
  ((Agreement.Q6_iff (α := Fraction) quanta (fun o r _ => eigenAx o r) fun _ _ _ _ => rfl).mp q6Q).2 o r (eigenAx o r)
    (by cases o <;> cases r <;> decide +kernel)

theorem q6L : Goals.Q6 quantaL := by
  obtain ⟨⟨(o : Bool), (r : Bool), (s : Spinor), h1, h2⟩, _⟩ := q6Q
  refine ⟨⟨o, r, emb s, ?_, ?_⟩, fun (o r : Bool) _ _ => ?_⟩
  · show (0 : Fraction) < probL o r (emb s); rw [prob_emb]; exact h1
  · show probL o r (emb s) < (1 : Fraction); rw [prob_emb]; exact h2
  · show probL o r (emb (eigenAx o r)) = (1 : Fraction); rw [prob_emb]; exact again o r

theorem q1L : Goals.Q1 quantaL := by
  obtain ⟨(o : Bool), (o' : Bool), (r : Bool), (r' : Bool), (s : Spinor), h, h', h1, h2, h3, h4⟩ := q1Q
  refine ⟨o, o', r, r', emb s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Apart (probL o r (emb s)) (0 : Fraction); rw [prob_emb]; exact h
  · show Apart (probL o' r' (emb (eigenAx o r))) (0 : Fraction); rw [prob_emb]; exact h'
  · show (0 : Fraction) < probL o r (emb s); rw [prob_emb]; exact h1
  · show probL o r (emb (eigenAx o r)) = (1 : Fraction); rw [prob_emb]; exact h2
  · show (0 : Fraction) < probL o' r' (emb (eigenAx o r)); rw [prob_emb]; exact h3
  · show probL o r (emb (eigenAx o' r')) < (1 : Fraction); rw [prob_emb]; exact h4

theorem m5L : Goals.M5 quantaL := by
  refine ⟨⟨emb (eigen true), rfl, fun e => ?_⟩, fun (s : Levels) _ => ⟨fullTurnL_eq s, ?_⟩, fun _ h => absurd (show (1 : Nat) % 2 = 0 from h) (by decide)⟩
  · have h := congrArg (fun s : Levels => (s.amp true 0).re) e
    exact absurd (show ((-1 : Cx Fraction) * 1).re = (1 : Fraction) from h) (by decide +kernel)
  · show fullTurnL (fullTurnL s) = s
    rw [fullTurnL_eq, fullTurnL_eq]
    refine Levels.ext fun b n => ?_
    rw [Levels.smul_amp, Levels.smul_amp]; constructive_ring

theorem m7L : Goals.M7 quantaL := by
  refine (Agreement.M7_iff (α := Fraction) quantaL).mpr ?_
  refine ⟨swapL_both, fun (n : Dir) (s : Levels) (t : Levels) _ => ?_, fun _ => rfl, ⟨emb (eigen true), emb (eigen false), ?_, rfl, ?_⟩,
    ⟨zdir, bothL (emb (eigen true)) (emb (eigen true)), pzeroL, ?_⟩⟩
  · show expectL n (bothL t s) = expectL n (bothL s t)
    rw [← swapL_both s t, expectL_swap]
  · intro e
    have h := congrArg (fun s : Levels => (s.amp true 0).re) e
    exact absurd (show (1 : Fraction) = 0 from h) (by decide +kernel)
  · intro e
    have h : ∀ i j, (bothMix _ _).at_ i j = (⟨0, 0, 0, 0⟩ : Pair) := Quotient.exact e
    exact absurd (congrArg (fun x : Pair => x.ud.re) (h 0 0)) (by decide +kernel)
  · show expectL zdir (bothL (emb (eigen true)) (emb (eigen true))) ≠ expectL zdir pzeroL
    decide +kernel

/-- The goals about pairs of settings and hydrogen read pieces the motion doesn't touch. -/
theorem q5L : Goals.Q5 quantaL := q5Q
theorem q7L : Goals.Q7 quantaL := q7Q
theorem q10L : Goals.Q10 quantaL := q10Q

theorem square_len (s : Levels) : normSq (s.inner s) = len s * len s := by
  have h : (s.inner s).im = 0 := Levels.product.self_im s
  show (s.inner s).re * (s.inner s).re + (s.inner s).im * (s.inner s).im = _
  rw [h]; show len s * len s + 0 * 0 = _; constructive_ring

/-- A number above zero, at most 1 and below ε. -/
theorem small_share (ε : Fraction) (hε : 0 < ε) : ∃ η : Fraction, 0 < η ∧ η ≤ 1 ∧ η < ε := by
  if h : ε ≤ 1 then
    refine ⟨ε * (1 / 2), OrderedFieldFacts.mul_pos hε (by decide +kernel), ?_, ?_⟩ <;>
    · have e : ε * (1 / 2) + ε * (1 / 2) = ε := by
        rw [← OrderedFieldFacts.mul_add, show (1 : Fraction) / 2 + 1 / 2 = 1 by decide +kernel, OrderedFieldFacts.mul_one]
      have p := OrderedFieldFacts.mul_pos hε (show (0 : Fraction) < 1 / 2 by decide +kernel)
      generalize ε * (1 / 2) = d at *; constructive_linarith
  else
    exact ⟨1 / 2, by decide +kernel, by decide +kernel,
      OrderedFieldFacts.lt_of_lt_of_le (by decide +kernel) (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_not_le h))⟩

/-- **Q9 without choice**: position and momentum are the oscillator's steps down and up; the bound is Robertson's, from
the inner product's rules and ⟨xs|ps⟩ − ⟨ps|xs⟩ = i; and squeezed mixes make position as sharp as you like. -/
theorem q9L : Goals.Q9 constsL quantaL := by
  refine ⟨show (0 : Fraction) < 1 by decide +kernel, Levels.x_symm, Levels.p_symm, ?_, ?_⟩
  · intro (ε : Fraction) hε
    -- a squared spread of η with η ≤ 1 and η < ε
    obtain ⟨η, h0, h1, h2⟩ := small_share ε hε
    obtain ⟨s, unit, hs⟩ := Levels.sharp η h0
    refine ⟨s, unit, ?_⟩
    show normSq (Levels.inner (Levels.product.off (Levels.x s) s) (Levels.product.off (Levels.x s) s)) < ε
    rw [square_len]
    have a : len (Levels.product.off (Levels.x s) s) ≤ η :=
      OrderedFieldFacts.le_trans (Levels.product.off_le s (Levels.x s) unit) hs
    have a0 := Levels.len_nonneg (Levels.product.off (Levels.x s) s)
    generalize len (Levels.product.off (Levels.x s) s) = u at *
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_trans a h1) a0
    rw [OrderedFieldFacts.mul_one] at b
    exact OrderedFieldFacts.lt_of_le_of_lt (OrderedFieldFacts.le_trans b a) h2
  · intro (s : Levels) unit
    have h := Levels.uncertainty s unit
    show (1 : Fraction) * 1 * (1 * 1) ≤ 16 *
      (normSq (Levels.inner (Levels.product.off (Levels.x s) s) (Levels.product.off (Levels.x s) s))
        * normSq (Levels.inner (Levels.product.off (Levels.p s) s) (Levels.product.off (Levels.p s) s)))
    rw [square_len, square_len]
    change 1 ≤ 4 * (len _ * len _) at h
    generalize len (Levels.product.off (Levels.x s) s) = u at *; generalize len (Levels.product.off (Levels.p s) s) = v at *
    have k := OrderedFieldFacts.mul_self_nonneg (4 * (u * v) - 1)
    rw [show (4 * (u * v) - 1) * (4 * (u * v) - 1) = 16 * (u * u * (v * v)) - 8 * (u * v) + 1 by constructive_ring] at k
    rw [show (1 : Fraction) * 1 * (1 * 1) = 1 by decide +kernel]
    generalize u * u * (v * v) = X at *; generalize u * v = Y at *; constructive_linarith

/-! ### The sheet's model: the same pieces on the constructive reals

The fractions hold spin, motion and hydrogen's levels, but no steady decay and no steady turn: e^(−t) and cos t are not fractions.
So the kit above is carried to the constructive reals (`Quanta.carry`): the same states and measurements, every reading at the
place of the same fraction, and each goal met once on the fractions and carried by one proof (`Goals.q1_carry` and so on). The two
pieces that need the new numbers join it there: the excited atom's decay (`ExponentialDecay`), for M2, and the two spins in a
field (`TwoSpins`), for C1 to C3.

**What is still put in by hand:** that the excited atom keeps no record of its age, and its rate, which sets the unit of time
(from those two the curve follows, `ExponentialDecay.survival_only`, but no state coupled to a continuum of others is worked out
here); the two spins' energy with its two couplings; that an energy state turns at the rate of its energy (Schrödinger's
equation, solved); and, for C2 and C3, which two waves the levels are. -/

/-- The excited atom's chance to survive a time, in units of its lifetime; the other kinds don't decay. -/
def survivalE : Kind → ConstructiveReal → ConstructiveReal
  | .excited, t => ExponentialDecay.survival 1 t
  | _, _ => 1

def constsE : Constants constructiveRealScalars := constsL.carry (sc := constructiveRealScalars) ConstructiveReal.fractions
def quantaE : Quanta constructiveRealScalars := quantaL.carry (sc := constructiveRealScalars) ConstructiveReal.fractions survivalE
def thermoE : Thermo constructiveRealScalars := thermo.carry (sc := constructiveRealScalars) (fun _ => (0 : ConstructiveReal))

/-- The sheet's model: every piece on the constructive reals, spin and motion on the same states. -/
def exact : Model :=
  { sc := constructiveRealScalars, consts := some constsE, quanta := some quantaE, thermo := some thermoE,
    conserved := some TwoSpins.kit, moreConserved := [TwoSpins.boxKit, TwoSpins.ringKit], predict := predictQM }

theorem m5_exact : Statement .M5 exact := by show Goals.M5 quantaE; exact Goals.m5_carry _ _ _ _ _ _ m5L
theorem m7_exact : Statement .M7 exact := by show Goals.M7 quantaE; exact Goals.m7_carry _ _ _ _ _ _ m7L
theorem q1_exact : Statement .Q1 exact := by show Goals.Q1 quantaE; exact Goals.q1_carry _ _ _ _ _ _ q1L
theorem q2_exact : Statement .Q2 exact := by show Goals.Q2 quantaE; exact Goals.q2_carry _ _ _ _ _ _ q2L
theorem q3_exact : Statement .Q3 exact := by show Goals.Q3 quantaE; exact Goals.q3_carry _ _ _ _ _ _ q3L
theorem q5_exact : Statement .Q5 exact := by show Goals.Q5 quantaE; exact Goals.q5_carry _ _ _ _ _ _ q5L
theorem q6_exact : Statement .Q6 exact := by show Goals.Q6 quantaE; exact Goals.q6_carry _ _ _ _ _ _ q6L
theorem q7_exact : Statement .Q7 exact := by show Goals.Q7 quantaE; exact Goals.q7_carry _ _ _ _ _ _ q7L
theorem q9_exact : Statement .Q9 exact := by show Goals.Q9 constsE quantaE; exact Goals.q9_carry _ _ _ _ _ _ q9L
theorem q10_exact : Statement .Q10 exact := by show Goals.Q10 quantaE; exact Goals.q10_carry _ _ _ _ _ _ q10L
theorem t4_exact : Statement .T4 exact := by show Goals.T4 thermoE; exact Goals.t4_carry _ _ t4Q
theorem g13_exact : Statement .G13 exact := NumGoal.of 22378 rfl (by decide)
theorem g14_exact : Statement .G14 exact := NumGoal.of 137 rfl (by decide)
theorem q12_exact : Statement .Q12 exact := NumGoal.of 2068 rfl (by decide)

/-- **M2 without choice**: the excited atom decays to the atom and a photon, and its chance to survive loses the same factor over
every lifetime, exactly. -/
theorem m2_exact : Statement .M2 exact := by
  show Goals.M2 quantaE
  obtain ⟨start, below, above, falls, steps⟩ := ExponentialDecay.survival_steps (Γ := (1 : ConstructiveReal)) (τ := (1 : ConstructiveReal))
    ConstructiveOrderedField.zero_lt_one ConstructiveOrderedField.zero_lt_one
  have positive := fun n : Nat => ConstructiveOrderedField.mul_nonneg (ConstructiveOrderedField.le_of_lt above)
    (ConstructiveOrderedField.le_of_lt (ExponentialDecay.survival_pos (1 : ConstructiveReal) (ofInt (sc := constructiveRealScalars) n * (1 : ConstructiveReal))))
  exact ⟨Kind.excited, (1 : ConstructiveReal), List.cons_ne_nil _ _, ConstructiveOrderedField.zero_lt_one, start, below, above, falls,
    fun n _ => NearPart.of_eq (sc := constructiveRealScalars) (steps n) (positive n)⟩

/-- **C1 to C3 without choice**, on the two spins and the same pair read as two particles in a box and on a ring. -/
theorem c1_exact : Statement .C1 exact := Or.inl TwoSpins.c1
theorem c2_exact : Statement .C2 exact := Or.inr ⟨TwoSpins.boxKit, List.Mem.head _, TwoSpins.c2⟩
theorem c3_exact : Statement .C3 exact := Or.inr ⟨TwoSpins.ringKit, List.Mem.tail _ (List.Mem.head _), TwoSpins.c3⟩

end QM

def quantumMechanics : Theory := {
  name := "Quantum mechanics (1925–1932)",
  domains := [.quantum],
  about := "Non-relativistic quantum mechanics as Heisenberg, Schrödinger, Dirac and von Neumann left it: complex amplitudes, the Born rule, unitary evolution and the projection postulate, with no relativity, fields or gravity. The targets it meets are proved for states that are spin and wave together, a spin ½ on a finite mix of oscillator levels, and pairs of them, each from one of the theory's starting rules, with the uncertainty principle worked out from position and momentum acting on those states, for hydrogen's levels from Schrödinger's radial equation, and for three numbers worked out from declared inputs: the neutron's gravity phase and its lowest state above a mirror, from Schrödinger's equation in Earth's field, and the flux step h/2e, with the carriers' pair charge written in. The model is on the library's constructive reals, built on an exact rational core, and every target it meets is proved without the axiom of choice: an excited atom's decay is the limit of equal ticks, and the phases of two coupled spins passing energy between them are the limit of first-order steps; the same pair, read as two particles, trades momentum in a joined box and angular momentum on a ring. Sources: Dirac, The Principles of Quantum Mechanics (1930); von Neumann (1932); Sakurai, Modern Quantum Mechanics; Bell (1964); Clauser, Horne, Shimony and Holt (1969); Tsirelson (1980); Colella, Overhauser and Werner (1975); Nesvizhevsky et al. (2002); Deaver and Fairbank (1961).",
  model := QM.exact, inputs := QM.inputs,
  met := [⟨.M2, QM.m2_exact⟩, ⟨.C1, QM.c1_exact⟩, ⟨.C2, QM.c2_exact⟩, ⟨.C3, QM.c3_exact⟩, ⟨.M5, QM.m5_exact⟩, ⟨.M7, QM.m7_exact⟩,
    ⟨.Q1, QM.q1_exact⟩, ⟨.Q2, QM.q2_exact⟩, ⟨.Q3, QM.q3_exact⟩, ⟨.Q5, QM.q5_exact⟩, ⟨.Q6, QM.q6_exact⟩, ⟨.Q7, QM.q7_exact⟩,
    ⟨.Q9, QM.q9_exact⟩, ⟨.Q10, QM.q10_exact⟩, ⟨.T4, QM.t4_exact⟩, ⟨.G13, QM.g13_exact⟩, ⟨.G14, QM.g14_exact⟩, ⟨.Q12, QM.q12_exact⟩],
  derived := QM.derivedQ.map (Derived.carry (sc := constructiveRealScalars) ConstructiveReal.fractions),
  answers := [
  { id := "M1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M2", evidence := .proved, proofs := [``QM.m2_exact, ``ExponentialDecay.survival_limit, ``ExponentialDecay.survival_only],
    note := "Proved for an excited atom that decays to the atom and a photon: its chance to survive a time t is e^(−t/τ), the same factor over every lifetime, and Lean checks that this curve is the limit of n equal ticks, each losing the fraction t/(nτ), as n grows (ExponentialDecay.survival_limit). Why the rate is steady: the excited atom is one state and keeps no record of its age, and e^(−t/τ) is the only chance to survive that keeps no memory and starts out at that rate, losing the share t/τ over a short tick t to within its square (ExponentialDecay.survival_only). A thin pass: that the atom keeps no memory, and its rate, are written in, as Weisskopf and Wigner's constant rate; they are not derived here from a state coupled to a continuum, and the small departures from the exponential at very short and very long times are not in the model.",
    origin := "Gamow (1928); Weisskopf and Wigner (1930)" },
  { id := "M4", evidence := .forcedFit,
    note := "Charges are put in by hand; nothing here makes them whole steps.",
    origin := "Dirac, The Principles of Quantum Mechanics (1930)" },
  { id := "M5", evidence := .proved, proofs := [``QM.m5_exact, ``QM.fullTurnL_eq, ``QM.fullTurn_eq, ``SpinWaves.full_turn],
    note := "Proved for a spin ½ and its wave, two complex amplitudes on each oscillator level: a full turn about z, two half turns that each multiply up by −i and down by i, multiplies every state by −1, and two full turns restore it. That a turn acts through half its angle is the theory's rule for spin ½ (Pauli), built into the turn used here. The turn exp(−iθσz/2) at θ = 2π gives the same −1 on waves with a spin at each place (SpinWaves.full_turn).",
    origin := "Pauli (1927); Sakurai, Modern Quantum Mechanics, ch. 3" },
  { id := "M6", evidence := .forcedFit,
    note := "Antisymmetric states for electrons are a rule added to match the periodic table; why spin ½ goes with it needs relativistic field theory.",
    origin := "Pauli (1925); Heisenberg (1926); Dirac (1926)" },
  { id := "M7", evidence := .proved, proofs := [``QM.m7_exact, ``QM.swapL_both, ``QM.expectL_swap, ``QM.totalSpin_swap, ``PairWaves.average_swapped],
    note := "Proved for pairs of spin-½ particles of one kind, a two-spin value at each pair of oscillator levels: swapping a pair exchanges the two particles, levels and spins (ψ ⊗ φ becomes φ ⊗ ψ), and the pair observables, the total spin along any direction summed over all pairs of levels, give the same expectation either way round (Lean checks that swapping turns the first particle's spin into the second's, and that the sum over pairs of levels may be taken in either order). Up and down can share a pair, and the total spin along z tells \"both up\" from nothing. That only observables treating the two alike are allowed is the theory's symmetrization postulate, a starting rule; why particles of one kind are identical is not explained. Every state's mass is its kind's (each pair state is of the spin-½ kind, mass 1 in its own unit). For pair waves with two spins at each pair of places, and their averages handed over as areas, the same is proved on its own (PairWaves.average_swapped).",
    origin := "Heisenberg (1926); Dirac (1926); Sakurai, ch. 7" },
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
    note := "Two states that mix and beat is ordinary quantum mechanics, but which neutrinos exist and how they mix is particle physics, outside this sheet." },
  { id := "F1", evidence := .unproven,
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
  { id := "F6", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G2", evidence := .unproven,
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
  { id := "G10", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G11", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "G13", evidence := .proved, value := some 22378, proofs := [``QM.g13_value, ``MatterWaves.cowPhase_eq, ``QM.g13_is_cowPhase],
    built := "the phase formula 2π·λ·m²·g·A/h² is worked out in Lean from Schrödinger's equation in the potential m·g·z, to first order (MatterWaves.cowPhase_eq); the first-order (WKB) step is not in Lean",
    note := "223.78 rad for the Littrell–Allman–Werner interferometer: Lean checks that in the potential m·g·z a neutron of energy ħ²k₀²/2m has, to first order, its wave number shortened by m²g·z/(ħ²k₀), so the upper path of a parallelogram of area A falls behind by 2π·λ·m²·g·A/h² (the kit's cowPhase_eq), and works that out from h, π, the neutron's mass, the wavelength, the area and g at the reactor (from the WGS 84 gravity formula, not a measurement on site), proving it lies in the measured window. The first-order step (the WKB phase, good to a part in 10⁸ here) and the interferometer's bending and Sagnac corrections are not in Lean; the most precise runs sit up to 1% below the formula, which is still not explained.",
    origin := "Colella, Overhauser and Werner (1975); Littrell, Allman and Werner (1997); Abele and Leeb (2012)" },
  { id := "G14", evidence := .proved, value := some 137, proofs := [``QM.g14_value, ``QM.g14_within, ``QM.g14_gravLength, ``MatterWaves.airy_solves, ``MatterWaves.bounce_schrodinger, ``MatterWaves.bounce_turning, ``MatterWaves.gravLength_hbar],
    built := "the height is the turning point of Schrödinger's equation in the potential m·g·z, worked out in Lean from Airy's equation (MatterWaves.airy_solves); the first zero of Ai is a declared input",
    note := "13.7 µm: Lean checks that if f solves Airy's equation f'' = x·f then f(z/ℓ − a) solves Schrödinger's equation in the potential m·g·z with energy m·g·ℓ·a, where 2m²gℓ³ = ħ² (MatterWaves.airy_solves, slopes included and with no use of choice), so the state turns back at the height a·ℓ; with a the first zero of Ai, so that the state vanishes at the mirror, that height is worked out from h, π, the neutron's mass and g at the ILL and proved to lie in the measured window. The rationals have no cube roots, so the number is worked out at a g of 9.80568 m/s², inside two standard deviations of the declared 9.8057 (WGS 84 formula, not measured on site). Not in Lean: that Ai is the solution that dies away upward and where its first zero lies, which comes in as a declared constant of mathematics (2.33810741, Abramowitz and Stegun).",
    origin := "Airy (1838); Landau and Lifshitz, Quantum Mechanics, §24; Nesvizhevsky et al., Nature 415 (2002) and Eur. Phys. J. C 40 (2005)" },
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
  { id := "L7", evidence := .ruledOut,
    note := "Mass is a fixed number for each particle here: a bound system weighs what its parts weigh, whatever energy it gives off." },
  { id := "Q1", evidence := .proved, proofs := [``QM.q1_exact, ``QM.prob_emb, ``QM.tilted_along, ``QM.tiltedDown_along, ``SpinWaves.asked_next],
    note := "Proved for a spin ½ and its wave with two measurements; a measurement leaves the outcome's spin state with the wave on its ground level, where the chances are the spin's own, exactly (QM.prob_emb): spin along z, and spin along n = (24/25, 0, −7/25), whose two states (3/5, 4/5) and (−4/5, 3/5) Lean checks are its +1 and −1 states. Up along z repeats for sure; after +1 along n (chance 9/25), z gives up again only with chance 9/25. On a wave with a spin at each place a measurement may keep the wave's shape, and there what a first result leaves decides the next one's chance the same way (SpinWaves.asked_next). The projection postulate and the Born rule are the theory's starting rules. The same fact for position and momentum, xp − px = iħ, is proved in PhysLean.",
    origin := "Born and Jordan (1925); Stern and Gerlach (1922); Dirac (1930)" },
  { id := "Q2", evidence := .proved, proofs := [``QM.q2_exact, ``QM.prob_emb, ``QM.inner_add],
    note := "Proved for a spin ½ and its wave: the paths (1, 1) and (−1, 1), each with the wave on its ground level, each reach the \"up\" detector, together they give it a dark fringe, and the \"down\" detector still clicks. Superposition is the theory's starting rule.",
    origin := "Dirac (1930), ch. 1" },
  { id := "Q3", evidence := .proved, proofs := [``QM.q3_exact, ``QM.third_len, ``QM.third_zero, ``SpinWaves.three_paths],
    note := "The Born rule is a starting postulate, used here as the definition of the odds: a chance is the squared size of an amplitude, summed over all oscillator levels, and amplitudes add. A squared size has no three-way term (QM.third_len, and SpinWaves.three_paths for waves with a value at each place), so the three-path term is exactly zero, inside any window; pairs do interfere (Q2). Deriving the rule from less (Gleason) is not attempted.",
    origin := "Born (1926); Gleason (1957)" },
  { id := "Q5", evidence := .proved, proofs := [``QM.q5_exact, ``QM.corr_eq],
    built := "the joint chances are worked out in Lean from the singlet state and spin projectors (QM.corr_eq), not chosen",
    note := "Proved for two spin-½ particles in the singlet state: the correlation of spins along unit directions a and b is −a·b, so each joint chance is (1 ± a·b)/4: none is negative, the four add to 1, and each side's own odds are one half whatever the other measures. CHSH squared is at most 8 (Tsirelson), and rational settings from the 20-21-29 triangle reach 82/29 ≈ 2.8276, above the measured 2.8266. The joint chances use the expanded form of the projector average. The table is worked out from the spin part alone; the pair's places don't enter it.",
    origin := "Bell (1964); Clauser, Horne, Shimony and Holt (1969); Tsirelson (1980)" },
  { id := "Q6", evidence := .proved, proofs := [``QM.q6_exact, ``QM.again, ``SpinWaves.asks_agree],
    note := "Proved from the projection postulate: after a result the spin is that result's own state, so repeating gives it again. The measurement in this model also sets the wave down on its ground level. For a wave with a spin at each place, where what is left keeps its shape and is scaled back to size 1, the same is proved on its own (SpinWaves.asks_agree). How one result comes about (the measurement problem) is not explained; the postulate is assumed.",
    origin := "von Neumann, Mathematical Foundations of Quantum Mechanics (1932)" },
  { id := "Q7", evidence := .proved, value := some 13598, proofs := [``QM.q7_exact, ``Hydrogen.schrodingerBound_iff, ``Hydrogen.stops],
    built := "the levels are the bound energies of Schrödinger's radial equation for the Coulomb potential, solved in Lean (Hydrogen.schrodingerBound_iff); the step that a series which runs on can't be normalized is not in Lean",
    note := "Proved from Schrödinger's radial equation for the Coulomb potential, in atomic units (the goal is about ratios). With E = −κ²/2 and the substitution u = ρ^(ℓ+1)·e^(−κρ)·Σ cₖρᵏ the equation holds term by term when (k+1)(k+2ℓ+2)·cₖ₊₁ = 2(κ(k+ℓ+1) − 1)·cₖ; a bound state is one whose series is a nonzero polynomial, and Lean proves that happens exactly when κ = 1/n, so the bound energies are exactly −1/(2n²). They rise in steps, stay below zero, crowd up to it, and their gaps follow 1 − 1/n². Not in Lean: that a series which runs on grows like e^(2κρ) and so can't be normalized (the textbook step that makes \"bound\" mean \"polynomial\"). The levels are −13.6 eV/n², 13.5983 eV to ionize with the reduced mass; finer digits need relativistic and QED corrections. PhysLean (Physlib) defines these levels but has not yet proved they are the Hamiltonian's spectrum.",
    origin := "Schrödinger (1926); Pauli (1926); Pauling and Wilson, Introduction to Quantum Mechanics (1935), §16" },
  { id := "Q8", evidence := .ruledOut, value := some 100000000000000,
    note := "Pauli's spin theory puts g = 2 in by hand, so g/2 = 1 exactly; the measured excess needs QED.",
    origin := "Pauli (1927); Schwinger (1948)" },
  { id := "Q9", evidence := .proved, proofs := [``QM.q9_exact, ``QM.q9L, ``Oscillator.Levels.uncertainty, ``Oscillator.Levels.sharp, ``WaveUncertainty.wave_uncertainty, ``WaveUncertainty.canonical, ``NarrowWave.narrow, ``GridWaves.grid_uncertainty, ``GridWaves.one_point_no_spread, ``WideGrid.bound_from_grids, ``WideGrid.place_own_centre, ``WideGrid.momentum_own_centre, ``GridWaves.no_finite_rule, ``GridWaves.ring_rule, ``GridWaves.line_rule, ``RingPhase.phase_limit],
    note := "Proved for a spin ½ on a line whose wave is a finite mix of oscillator levels, on fractions alone (QM.q9L), and carried to the constructive reals. The sheet gives position and momentum acting on states: they step the level up and down (Heisenberg's matrices), the theory's rule and a starting assumption, with ħ = 1 in its own units. Lean proves that both are symmetric and that their two orders differ by i, and the goal works both spreads out from them: their product is at least ħ/2 in every unit state, by Robertson's argument from the rules of an inner product alone, and cut-off squeezed mixes, averaged, make position as sharp as you like in a state of length exactly 1. No model made of smooth waves is handed over; for those the same facts are theorems of their own, about waves that bring their size, their spreads and the bounds on their slopes with them. The bound holds for every smooth wave that dies away (WaveUncertainty.wave_uncertainty), x p − p x = iħ with p = −iħ d/dx (WaveUncertainty.canonical), and there are waves as narrow as you like (NarrowWave.narrow). The bound is also a limit of finite steps: on a row of points, with momentum read from each place's two neighbours, an exact bound holds for any number of points, with how much the wave looks like itself one step on in place of 1 (GridWaves.grid_uncertainty). As a grid gets wider and finer together, that factor and the spreads read on it settle on the wave's, about fixed centres or about the grid's own averages, so the grid's bound reaches the line's (WideGrid.bound_from_grids). That asks of the wave one bound that serves every place and areas that one step length serves on every stretch; only one wave is shown to have them, the bump wave (WideGrid.wave_even, WideGrid.wave_means). In its plain form the bound fails on every grid, since a wave on one point has no position spread (GridWaves.one_point_no_spread). In Weyl's form the rule x p − p x = iħ is a limit of finite steps too: on a ring of N points a clock and a shift pick up ω^(mn), exactly (GridWaves.ring_rule), and with grid spacing √(2π/N) those phases close in on e^{ist} as N grows (RingPhase.phase_limit). No finite table keeps the plain rule (GridWaves.no_finite_rule).",
    origin := "Heisenberg (1927); Kennard (1927); Weyl (1928); Robertson (1929)" },
  { id := "Q10", evidence := .proved, proofs := [``QM.q10_exact],
    built := "the square's table is worked out in Lean from Peres and Mermin's operators and the singlet state; that the measurements in a row or column commute is used, not proved",
    note := "Proved for two spin-½ particles in the singlet state with Peres and Mermin's square (σz and σx on each spin, their products, and σy on both). Each row's and column's chances are the average of its three projectors, multiplied out, and Lean works the table out from the operators and the state: none is negative, each eight add to 1, every measurement's own odds are one half in its row and in its column, and the rows' products are +1 and the third column's −1 for certain, so the sum is 6, above the measured 5.46. The three measurements of a row or column commute; that is used to write the chances and is not itself proved here. The table is worked out from the spin part alone; the pair's places don't enter it.",
    origin := "Kochen and Specker (1967); Peres (1990); Mermin (1990); Cabello (2008)" },
  { id := "Q11", evidence := .ruledOut, value := some 0,
    note := "Pauli's spin theory puts g = 2 in by hand, so the anomaly is exactly 0; the measured excess needs field theory.",
    origin := "Pauli (1927); Schwinger (1948)" },
  { id := "Q12", evidence := .proved, value := some 2068, proofs := [``QM.q12_value, ``MatterWaves.fluxAllowed_iff, ``MatterWaves.pair_step],
    note := "2067.83 × 10⁻¹⁸ Wb: Lean checks that a single-valued wave function of carriers of charge q round the ring (q·Φ a whole multiple of h) allows exactly the fluxes n·h/q, and that for a pair, q = e + e, the step is h/2e, which is worked out from h and e and proved to lie in the measured window. That the carriers are pairs is written in, from Cooper's bound pair and the pairing theory of 1957; this sheet's two-level model does not hold it, and the many-body argument is not in Lean. London's argument without pairs gave h/e, twice too much.",
    origin := "London (1948); Cooper (1956); Bardeen, Cooper and Schrieffer (1957); Byers and Yang (1961); Deaver and Fairbank (1961); Doll and Näbauer (1961)" },
  { id := "T2", evidence := .partly,
    note := "Unitary evolution keeps von Neumann's entropy fixed; a rise needs coarse-graining and a low-entropy start, both added from outside.",
    origin := "von Neumann (1932)" },
  { id := "T3", evidence := .unproven,
    note := "Landauer's bound comes from statistical mechanics with quantum states counted; not derived here.",
    origin := "Landauer (1961)" },
  { id := "T4", evidence := .proved, proofs := [``QM.t4_exact, ``QM.back_step, ``QM.step_keeps, ``SpinWaves.mixed_back],
    note := "Proved for a one-step evolution of a spin ½, a rotation with p² + q² = 1: it sends two states that are both likelier up (the coarse cell is the likelier result of measuring up or down) to different cells, and it is undone exactly by its inverse and keeps total probability, a spin echo in one step. The same step at every place of a wave is undone exactly too (SpinWaves.mixed_back). Unitary evolution is the theory's starting rule; measurement (Q6) is the exception it doesn't explain.",
    origin := "Schrödinger (1926); Wigner (1931)" },
  { id := "T5", evidence := .established,
    note := "Lattice vibrations come in quanta, so stiff, light solids like diamond hold little heat until they are hot: Einstein's model, then Debye's. Not in Lean: the Debye integral needs the exponential, which the rationals (and the formula language) lack, and no honest input closes it. Debye's model with diamond's elastic Debye temperature (about 2240 K) gives about 4.1 J/(mol·K) at room temperature, below the window, and Einstein's with the 1332 cm⁻¹ Raman line about 1.7; landing in the window takes a temperature fitted to the heat capacity itself (the target's own measurement) or the measured phonon spectrum.",
    origin := "Einstein (1907); Debye (1912)" },
  { id := "C1", evidence := .proved, proofs := [``QM.c1_exact, ``TwoSpins.energy_states, ``TwoSpins.energy_is_average, ``TwoSpins.swing, ``TwoSpins.z_flip, ``StraightSteps.turn_limit],
    note := "Proved for two spins ½ in a field along z, coupled by exchange (H = B(σz₁ + σz₂)/2 + J·P/2, with P the swap of the two spins (Heisenberg's exchange, J σ₁·σ₂/4 up to a constant), in units that make B/2 = J/2 = 1): the total energy, each spin's energy in the field plus the exchange energy held between them, stays the same at every time. Each of the pair's four energy states only turns, and applying the energy to it gives it back times its own energy (TwoSpins.energy_states). Started up-down, the first spin's part along the field swings as a cosine, down from the start by t = 1, its field energy handed to the second while the exchange energy stays zero throughout (TwoSpins.swing), and at t = π/2, a quarter turn, the first spin is all the way down (TwoSpins.z_flip). Both spins along x turn about the field as if alone (Larmor). The Hamiltonian is written in, a starting rule of the theory, and so is that an energy state turns at the rate of its energy; such a turn e^(−iEt) is the limit of n equal first-order steps 1 − iEt/n (StraightSteps.turn_limit). The rationals admit no such flow (a homomorphism from ℚ to the rational points of the circle is trivial, since ℚ is divisible and they are not), so this part of the sheet needs the constructive reals.",
    origin := "Heisenberg (1926), exchange; Ehrenfest (1927); Sakurai, ch. 2" },
  { id := "C2", evidence := .proved, proofs := [``QM.c2_exact, ``TwoSpins.swing, ``TwoSpins.z_flip, ``SmoothCurves.wave_momentum, ``TwoSpins.z_sum_kept],
    note := "Proved for two particles in a long box with its ends joined, each in one of two plane waves, of momentum 2 or 1 in units of ħ·2π/L (Lean checks that −i d/dx turns the wave e^(ikx) into k times itself, so the wave carries momentum ħk: SmoothCurves.wave_momentum; that the two levels are such waves is written in). A contact force swaps the two momenta at a fixed rate, as a head-on collision of equal masses does in one dimension. The total momentum stays the same at every time, and started with the first particle at 2 and the second at 1, momentum passes from the first to the second, by the same swing as C1, until at a quarter turn, t = π/2, the two have traded (TwoSpins.z_flip). Two particles in the same wave move as if alone. Thin: only two plane waves are kept for each particle, and the swapping force is written in, not worked out from a potential in space; it keeps the total because it commutes with it, which is the theory's own reason (Noether).",
    origin := "Born and von Kármán (1912), the joined box; Wigner (1931); Sakurai, ch. 4" },
  { id := "C3", evidence := .proved, proofs := [``QM.c3_exact, ``TwoSpins.swing, ``SmoothCurves.wave_momentum, ``TwoSpins.z_sum_kept],
    note := "Proved for two particles on a ring, each in a wave of angular momentum 3 or 1 about the axis, in units of ħ (the same derivative, with the angle in place of x). The same swapping force trades their angular momenta while the total stays the same; motion in the ring's plane has angular momentum only along the axis, and the two waves differ by two steps so neither has any average momentum along a line. Thin in the same ways as C2: two waves each, and the force written in.",
    origin := "Wigner (1931); Sakurai, ch. 3" },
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
  { id := "K7", evidence := .notYet,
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
    note := "Says nothing about this." },
  { id := "N6", evidence := .notYet,
    note := "Says nothing about this." }
] }

end Theories
