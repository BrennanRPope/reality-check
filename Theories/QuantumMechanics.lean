import RealityCheck.Basic
import RealityCheck.Complex
import RealityCheck.Bell
import RealityCheck.Undo
import RealityCheck.Hydrogen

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
Dec 6, 2026: Q1 (a second measurement axis), M7 (symmetric pair observables) and Q7 added.
Q9 needs states that are wavefunctions, and M2 and the conservation laws need the exponential and the sine of a
time, which the rationals lack; they stay "in the literature, not yet in Lean", with the reason in each note.
The fields the two-level model doesn't use (kinds' charges, decays, forces) are left empty or zero.

Domain: quantum and atomic. The non-relativistic theory claims quantum behaviour and atoms; it has no
relativity, no fields and no gravity, so its Galilean answers on the speed limit are outside its domain. Its
wrong answer inside its domain (the electron's magnetic moment, which needs field theory) still counts.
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

/-- The state (−4/5)·up + (3/5)·down, at right angles to `tilted`. -/
def tiltedDown : Spinor := ⟨ofRat (-q), ofRat p⟩

theorem tiltedDown_unit : inner tiltedDown tiltedDown = 1 := by
  have := pq
  unfold inner tiltedDown
  apply Cx.ext' <;> simp [one_re, one_im] <;> grind

/-- Two measurements of spin: along z (`true`), and along a second direction in the x–z plane (`false`) whose
two results leave `tilted` and `tiltedDown` (spin along n = (24/25, 0, −7/25), half-angle cos 3/5, sin 4/5:
`tilted_along` and `tiltedDown_along` below check they are its two states). -/
def eigenAx : Bool → Bool → Spinor
  | true, r => eigen r
  | false, true => tilted
  | false, false => tiltedDown

/-- The Born rule for either measurement. -/
def probAx (o r : Bool) (s : Spinor) : Rat := normSq (inner (eigenAx o r) s)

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

theorem joint4 (a b : Dir) (α β : Bool) : joint a b α β * 4 = 1 + sgn α * sgn β * corr a b := by
  unfold joint; rw [avg_one, avg_A, avg_B, Rat.div_mul_cancel (by grind)]; grind

theorem j_tt (a b : Dir) : joint a b true true * 4 = 1 + corr a b := by
  have := joint4 a b true true; have s1 : sgn true = 1 := rfl; rw [s1] at this; grind
theorem j_ff (a b : Dir) : joint a b false false * 4 = 1 + corr a b := by
  have := joint4 a b false false; have s1 : sgn false = -1 := rfl; rw [s1] at this; grind
theorem j_tf (a b : Dir) : joint a b true false * 4 = 1 - corr a b := by
  have := joint4 a b true false; have s1 : sgn true = 1 := rfl; have s2 : sgn false = -1 := rfl
  rw [s1, s2] at this; grind
theorem j_ft (a b : Dir) : joint a b false true * 4 = 1 - corr a b := by
  have := joint4 a b false true; have s1 : sgn true = 1 := rfl; have s2 : sgn false = -1 := rfl
  rw [s1, s2] at this; grind

/-- A second right triangle, 20-21-29, whose two directions bring the CHSH sum to 82/29 ≈ 2.8276. -/
def pb : Rat := 20 / 29
def qb : Rat := 21 / 29
theorem hp2 : 29 * pb = 20 := by have : (20:Rat) / 29 * 29 = 20 := Rat.div_mul_cancel (by grind); unfold pb; grind
theorem hq2 : 29 * qb = 21 := by have : (21:Rat) / 29 * 29 = 21 := Rat.div_mul_cancel (by grind); unfold qb; grind
theorem pq2 : pb * pb + qb * qb = 1 := by have := hp2; have := hq2; grind

def xdir : Dir := ⟨1, 0, 0, by unfold Bell.dot; grind⟩
def ydir : Dir := ⟨0, 1, 0, by unfold Bell.dot; grind⟩
def bdir : Dir := ⟨-pb, -qb, 0, by have := pq2; unfold Bell.dot; grind⟩
def ddir : Dir := ⟨-qb, pb, 0, by have := pq2; unfold Bell.dot; grind⟩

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

def zdir : Dir := ⟨0, 0, 1, by unfold Bell.dot; grind⟩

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
def triple (A B C : Pair → Pair) (α β γ : Bool) : Rat :=
  (avg (fun t => t) + sgn α * avg A + sgn β * avg B + sgn γ * avg C
    + sgn α * sgn β * avg (fun t => A (B t)) + sgn α * sgn γ * avg (fun t => A (C t))
    + sgn β * sgn γ * avg (fun t => B (C t)) + sgn α * sgn β * sgn γ * avg (fun t => A (B (C t)))) / 8

/-- The square's table of chances: row `j` when `row` is true, column `j` when it is false. -/
def square (row : Bool) (j : Fin 3) : Bool → Bool → Bool → Rat :=
  if row then triple (sq j 0) (sq j 1) (sq j 2) else triple (sq 0 j) (sq 1 j) (sq 2 j)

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

/-! ### Pairs of one kind: symmetric observables -/

/-- Swapping the two particles of a pair. -/
def pswap (t : Pair) : Pair := ⟨t.uu, t.du, t.ud, t.dd⟩

/-- Two particles, one in each state: the product state s ⊗ t. -/
def both (s t : Spinor) : Pair := ⟨s.up * t.up, s.up * t.down, s.down * t.up, s.down * t.down⟩

theorem swap_both (s t : Spinor) : pswap (both s t) = both t s := by
  unfold pswap both
  have e1 : s.up * t.down = t.down * s.up := by grind
  have e2 : s.down * t.up = t.up * s.down := by grind
  have e3 : s.up * t.up = t.up * s.up := by grind
  have e4 : s.down * t.down = t.down * s.down := by grind
  rw [e1, e2, e3, e4]

/-- Alice's spin on a swapped pair is Bob's spin, swapped. -/
theorem onA_swap (n : Dir) (t : Pair) : onA n (pswap t) = pswap (onB n t) := rfl
theorem onB_swap (n : Dir) (t : Pair) : onB n (pswap t) = pswap (onA n t) := rfl

theorem pinner_swap (s t : Pair) : pinner (pswap s) (pswap t) = pinner s t := by
  unfold pinner pswap; grind

/-- The pair observables: the total spin of the two along a direction n, σ·n on the first plus σ·n on the second,
as an (unnormalized) expectation value ⟨ψ|S_n|ψ⟩. For two particles of one kind the theory allows only observables
that treat the two alike (the symmetrization postulate); the total spin is one. -/
def totalSpin (n : Dir) (t : Pair) : Rat := (pinner t (onA n t)).re + (pinner t (onB n t)).re

/-- No total spin tells the two orders of a pair apart. -/
theorem totalSpin_swap (n : Dir) (t : Pair) : totalSpin n (pswap t) = totalSpin n t := by
  unfold totalSpin
  rw [onA_swap, onB_swap, pinner_swap, pinner_swap]
  grind

/-- The kit of Schrödinger's radial equation, in hartrees: hydrogen's levels −1/(2n²), and the bound energies of
the radial equation (`RealityCheck.Hydrogen`). -/
abbrev hLevel : Nat → Rat := Hydrogen.level

/-! ### The pieces handed over -/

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
  Obs := Bool
  Outcome := Bool
  prob := probAx
  after := fun o r _ => eigenAx o r
  spreadX := fun _ => (0 : Rat)
  spreadP := fun _ => (0 : Rat)
  fullTurn := fullTurn
  Pair := Pair
  pzero := ⟨0, 0, 0, 0⟩
  both := both
  swap := pswap
  PairObs := Dir
  expect := totalSpin
  Kind := Unit
  kindOf := fun _ => ()
  restMass := fun _ => (1 : Rat)
  mass := fun _ => (1 : Rat)
  charge := fun _ => (0 : Rat)
  baryon := fun _ => 0
  spin2 := fun _ => 1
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
  coulomb := fun _ _ _ => (0 : Rat)
  ampere := fun _ _ _ => (0 : Rat)
  Wave := Empty
  waveSpeed := fun w => nomatch w
  weakL := fun _ => (0 : Rat)
  weakR := fun _ => (0 : Rat)
  weakStrength := (0 : Rat)
  strongCoupling := fun _ => (0 : Rat)
  yukawa := fun _ => (0 : Rat)
  hydrogenLevel := hLevel
  boundEnergy := Hydrogen.schrodingerBound
  SetA := Dir
  SetB := Dir
  joint := joint
  square := square

/-- Only the evolution step is handed over (for T4). The spinors are not a finite list, so no coarse cells are
given and T2 is not claimed. -/
def thermo : Thermo ratScalars where
  Micro := Spinor
  step := step
  micros := []
  cell := fun _ => 0
  startCell := 0
  eraseHeat := fun _ => (0 : Rat)

def model : Model := { quanta := some quanta, thermo := some thermo }

def pathA : Spinor := ⟨1, 1⟩
def pathB : Spinor := ⟨-1, 1⟩

/-- Q2: the paths (1, 1) and (−1, 1) each reach the "up" detector, together they give it a dark fringe, and the
"down" detector still clicks. -/
theorem q2 : Statement .Q2 model := by
  show Goals.Q2 quanta
  refine ⟨true, true, false, pathA, pathB, ?_, ?_, ?_, ?_⟩
  · show (0:Rat) < normSq (inner (eigen true) pathA); rw [inner_up]; decide +kernel
  · show (0:Rat) < normSq (inner (eigen true) pathB); rw [inner_up]; decide +kernel
  · show normSq (inner (eigen true) (sadd pathA pathB)) = (0:Rat); rw [inner_up]; decide +kernel
  · show (0:Rat) < normSq (inner (eigen false) (sadd pathA pathB)); rw [inner_down]; decide +kernel

/-- A squared size is a quadratic form, so it has no three-way term. -/
theorem third_zero (u v w : Cx) :
    normSq (u + v + w) - normSq (u + v) - normSq (u + w) - normSq (v + w) + normSq u + normSq v + normSq w = 0 := by
  have h : ∀ z w : Cx, normSq (z + w) = (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) :=
    fun _ _ => rfl
  have h3 : normSq (u + v + w)
      = (u.re + v.re + w.re) * (u.re + v.re + w.re) + (u.im + v.im + w.im) * (u.im + v.im + w.im) := rfl
  rw [h3, h u v, h u w, h v w]; unfold normSq; grind

theorem tol_ok (t x y z : Rat) (ht : t = 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    t - 0 ≤ 36 * (x + y + z) / 10000 ∧ 0 - t ≤ 36 * (x + y + z) / 10000 := by
  have e : 36 * (x + y + z) / 10000 * 10000 = 36 * (x + y + z) := Rat.div_mul_cancel (by grind)
  generalize 36 * (x + y + z) / 10000 = d at *
  subst ht; constructor <;> grind

/-- Q3: chances are squared sizes of amplitudes that add (the Born rule), so the three-path term is exactly
zero, inside any window; and pairs do interfere (Q2). -/
theorem q3 : Statement .Q3 model := by
  show Goals.Q3 quanta
  refine ⟨fun (o r : Bool) (a b c : Spinor) x y z hx _ hy _ hz _ => ?_, q2⟩
  refine tol_ok _ x y z ?_ hx hy hz
  show normSq (inner (eigenAx o r) (sadd (sadd a b) c)) - normSq (inner (eigenAx o r) (sadd a b))
      - normSq (inner (eigenAx o r) (sadd a c)) - normSq (inner (eigenAx o r) (sadd b c))
      + normSq (inner (eigenAx o r) a) + normSq (inner (eigenAx o r) b) + normSq (inner (eigenAx o r) c) = (0:Rat)
  simp only [inner_add]
  exact third_zero _ _ _

/-- Q6: after a result the state is that result's own state, so the same measurement gives it again for sure. -/
theorem q6 : Statement .Q6 model := by
  show Goals.Q6 quanta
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
theorem q1 : Statement .Q1 model := by
  show Goals.Q1 quanta
  refine ⟨true, false, true, true, eigen true, ?_, ?_, ?_, ?_⟩
  · show (0 : Rat) < normSq (inner (eigen true) (eigen true)); rw [inner_up]; decide +kernel
  · show normSq (inner (eigen true) (eigen true)) = (1 : Rat); rw [inner_up]; decide +kernel
  · show (0 : Rat) < normSq (inner tilted (eigen true)); unfold tilted p q; decide +kernel
  · show prob true tilted < 1; rw [prob_tilted]; exact pp_between.2

/-- M7: swapping a pair's two particles exchanges them; the pair observables (total spin along any direction)
can't tell the two orders apart; every state of the one kind has its mass; up and down can share a pair; and the
total spin along z tells "both up" from nothing at all. -/
theorem m7 : Statement .M7 model := by
  show Goals.M7 quanta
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
theorem q7 : Statement .Q7 model := by
  show Goals.Q7 quanta
  refine ⟨fun n => ⟨Hydrogen.level_steps n, Hydrogen.level_neg n⟩, fun ε hε => Hydrogen.level_crowd ε hε,
    fun x => Hydrogen.schrodingerBound_iff x, Hydrogen.level_ratio⟩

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

/-- The correlation worked out from the table of joint chances is the singlet's correlation. -/
theorem gcorr (a b : Dir) : quanta.corr a b = corr a b := by
  show joint a b true true + joint a b false false - joint a b true false - joint a b false true = corr a b
  have := j_tt a b; have := j_ff a b; have := j_tf a b; have := j_ft a b; grind

theorem sum4 (w x y z w' x' y' z' : Rat) (h1 : w = w') (h2 : x = x') (h3 : y = y') (h4 : z = z') :
    w + x + y - z = w' + x' + y' - z' := by subst h1 h2 h3 h4; rfl

theorem chsh_eq (a c b d : Dir) :
    quanta.chsh a c b d = -Bell.chshDot a.x a.y a.z c.x c.y c.z b.x b.y b.z d.x d.y d.z := by
  refine (sum4 _ _ _ _ _ _ _ _ (gcorr a b) (gcorr a d) (gcorr c b) (gcorr c d)).trans ?_
  rw [corr_eq, corr_eq, corr_eq, corr_eq]; unfold Bell.chshDot Bell.dot; grind

theorem reach (w : Rat) (h : w = 2 * pb + 2 * qb) : 28266 ≤ 10000 * w := by
  have := hp2; have := hq2; grind

/-- Q5: the singlet's table of joint chances. Each chance is (1 ± correlation)/4, so none is negative and the
four add to 1; each side's own odds are one half whatever the other measures; the correlations are minus dot
products of unit directions, so the CHSH sum squares to at most 8 (Tsirelson, from the Bell kit); and the settings
x, y against two directions of the 20-21-29 triangle give 82/29 ≈ 2.8276. -/
theorem q5 : Statement .Q5 model := by
  show Goals.Q5 quanta
  refine ⟨fun (a b : Dir) x y => ?_, fun (a b : Dir) => ?_, fun (a b b' : Dir) => ?_, fun (a a' b : Dir) => ?_,
    fun (a c b d : Dir) => ?_, ⟨xdir, ydir, bdir, ddir, ?_⟩⟩
  · show 0 ≤ joint a b x y
    have h := Bell.dot_within_one a.x a.y a.z b.x b.y b.z a.unit b.unit
    have e := corr_eq a b
    have := j_tt a b; have := j_ff a b; have := j_tf a b; have := j_ft a b
    cases x <;> cases y <;> grind
  · show joint a b true true + joint a b true false + joint a b false true + joint a b false false = 1
    have := j_tt a b; have := j_ff a b; have := j_tf a b; have := j_ft a b; grind
  · show joint a b true true + joint a b true false = joint a b' true true + joint a b' true false
    have := j_tt a b; have := j_tf a b; have := j_tt a b'; have := j_tf a b'; grind
  · show joint a b true true + joint a b false true = joint a' b true true + joint a' b false true
    have := j_tt a b; have := j_ft a b; have := j_tt a' b; have := j_ft a' b; grind
  · show quanta.chsh a c b d * quanta.chsh a c b d ≤ 8
    rw [chsh_eq]
    have := Bell.tsirelson_le a.x a.y a.z c.x c.y c.z b.x b.y b.z d.x d.y d.z a.unit c.unit b.unit d.unit
    generalize Bell.chshDot a.x a.y a.z c.x c.y c.z b.x b.y b.z d.x d.y d.z = w at *
    have e : -w * -w = w * w := by grind
    have key : (-w * -w : Rat) ≤ 8 := by rw [e]; exact this
    exact key
  · refine reach _ ?_
    rw [chsh_eq]
    show -Bell.chshDot 1 0 0 0 1 0 (-pb) (-qb) 0 (-qb) pb 0 = 2 * pb + 2 * qb
    unfold Bell.chshDot Bell.dot; grind

/-- A scalar of this sheet read as the rational it is. -/
def asRat (x : Rat) : Rat := x

theorem square_nn : ∀ (row : Bool) (j : Fin 3) (x y z : Bool), decide ((0 : Rat) ≤ square row j x y z) = true := by
  decide +kernel

theorem square_total : ∀ (row : Bool) (j : Fin 3),
    decide (square row j true true true + square row j true true false + square row j true false true
      + square row j true false false + square row j false true true + square row j false true false
      + square row j false false true + square row j false false false = (1 : Rat)) = true := by
  decide +kernel

theorem square_odds : ∀ j k : Fin 3,
    decide (asRat (quanta.squareOdds true j k) = asRat (quanta.squareOdds false k j)) = true := by
  decide +kernel

theorem square_sum : decide ((538 : Rat) ≤ 100 * asRat quanta.squareSum) = true := by decide +kernel

/-- Q10: the singlet's table of chances for the nine measurements of the square. Each row's and column's chances
are the average of its three projectors, so none is negative and each eight add to 1; a measurement's own odds
are one half in its row and in its column; every row's product is +1 for certain and so are the first two
columns', while the third column's is −1 for certain, so the sum is 6. Lean works the table out from the
operators and the state. -/
theorem q10 : Statement .Q10 model := by
  show Goals.Q10 quanta
  have h1 := fun row j x y z => of_decide_eq_true (square_nn row j x y z)
  have h2 := fun row j => of_decide_eq_true (square_total row j)
  have h3 := fun j k => of_decide_eq_true (square_odds j k)
  have h4 := of_decide_eq_true square_sum
  exact ⟨h1, h2, h3, h4⟩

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
  domains := [.quantum],
  about := "Non-relativistic quantum mechanics as Heisenberg, Schrödinger, Dirac and von Neumann left it: complex amplitudes, the Born rule, unitary evolution and the projection postulate, with no relativity, fields or gravity. The targets it meets are proved for one spin ½ and a pair of them, each from one of the theory's starting rules, and for hydrogen's levels from Schrödinger's radial equation. Sources: Dirac, The Principles of Quantum Mechanics (1930); von Neumann (1932); Sakurai, Modern Quantum Mechanics; Bell (1964); Clauser, Horne, Shimony and Holt (1969); Tsirelson (1980).",
  model := QM.model,
  met := [⟨.M5, QM.m5⟩, ⟨.M7, QM.m7⟩, ⟨.Q1, QM.q1⟩, ⟨.Q7, QM.q7⟩, ⟨.Q2, QM.q2⟩, ⟨.Q3, QM.q3⟩, ⟨.Q5, QM.q5⟩, ⟨.Q6, QM.q6⟩, ⟨.Q10, QM.q10⟩, ⟨.T4, QM.t4⟩],
  answers := [
  { id := "M1", evidence := .notYet,
    note := "Says nothing about this." },
  { id := "M2", evidence := .established,
    note := "Tunnelling gives alpha decay (Gamow) and a state coupled to a continuum decays exponentially to a good approximation (Weisskopf and Wigner); not in Lean, which needs analysis core Lean lacks.",
    origin := "Gamow (1928); Weisskopf and Wigner (1930)" },
  { id := "M4", evidence := .forcedFit,
    note := "Charges are put in by hand; nothing here makes them whole steps.",
    origin := "Dirac, The Principles of Quantum Mechanics (1930)" },
  { id := "M5", evidence := .proved, proofs := [``QM.m5, ``QM.fullTurn_eq],
    note := "Proved for a spin-½ state of two complex amplitudes: a full turn about z, two half turns diag(−i, i), multiplies it by −1 and two full turns restore it. That a turn acts through half its angle is the theory's rule for spin ½ (Pauli), built into the turn used here.",
    origin := "Pauli (1927); Sakurai, Modern Quantum Mechanics, ch. 3" },
  { id := "M6", evidence := .forcedFit,
    note := "Antisymmetric states for electrons are a rule added to match the periodic table; why spin ½ goes with it needs relativistic field theory.",
    origin := "Pauli (1925); Heisenberg (1926); Dirac (1926)" },
  { id := "M7", evidence := .proved, proofs := [``QM.m7, ``QM.totalSpin_swap, ``QM.swap_both],
    note := "Proved for pairs of spin-½ particles of one kind: swapping a pair exchanges the two (s ⊗ t becomes t ⊗ s), and the pair observables, the total spin along any direction, give the same expectation either way round (Lean checks that swapping turns the first particle's spin into the second's). Up and down can share a pair, and the total spin along z tells \"both up\" from nothing. That only observables treating the two alike are allowed is the theory's symmetrization postulate, a starting rule; why particles of one kind are identical is not explained. Every state's mass is its kind's (the one kind, mass 1 in its own unit).",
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
  { id := "G13", evidence := .established, value := some 22380,
    note := "Schrödinger's equation with the potential m·g·h gives a phase 2π·λ·m²·g·A/h², 223.80 rad for this interferometer. Not in Lean here: the sheet has no checked source for g at the reactor, and the best runs sit up to 1% below the formula, which is not explained.",
    origin := "Colella, Overhauser and Werner (1975); Littrell, Allman and Werner (1997)" },
  { id := "G14", evidence := .established, value := some 137,
    note := "Schrödinger's equation with a linear potential above a hard floor has Airy-function states; the lowest reaches 13.7 µm. Not in Lean: the height needs a cube root and a zero of the Airy function, which the rationals lack.",
    origin := "Nesvizhevsky et al. (2002, 2005)" },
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
  { id := "Q1", evidence := .proved, proofs := [``QM.q1, ``QM.tilted_along, ``QM.tiltedDown_along],
    note := "Proved for one spin ½ with two measurements: spin along z, and spin along n = (24/25, 0, −7/25), whose two states (3/5, 4/5) and (−4/5, 3/5) Lean checks are its +1 and −1 states. Up along z repeats for sure; after +1 along n (chance 9/25), z gives up again only with chance 9/25. The projection postulate and the Born rule are the theory's starting rules. The same fact for position and momentum, xp − px = iħ, is proved in PhysLean and restated in RealityCheckPhyslib/Commutator.lean.",
    origin := "Born and Jordan (1925); Stern and Gerlach (1922); Dirac (1930)" },
  { id := "Q2", evidence := .proved, proofs := [``QM.q2, ``QM.inner_add],
    note := "Proved for the two-level states: the paths (1, 1) and (−1, 1) each reach the \"up\" detector, together they give it a dark fringe, and the \"down\" detector still clicks. Superposition is the theory's starting rule.",
    origin := "Dirac (1930), ch. 1" },
  { id := "Q3", evidence := .proved, proofs := [``QM.q3, ``QM.third_zero],
    note := "The Born rule is a starting postulate, used here as the definition of the odds: a chance is the squared size of an amplitude, and amplitudes add. A squared size has no three-way term, so the three-path term is exactly zero, inside any window; pairs do interfere (Q2). Deriving the rule from less (Gleason) is not attempted.",
    origin := "Born (1926); Gleason (1957)" },
  { id := "Q5", evidence := .proved, proofs := [``QM.q5, ``QM.corr_eq],
    note := "Proved for two spin-½ particles in the singlet state: the correlation of spins along unit directions a and b is −a·b, so each joint chance is (1 ± a·b)/4: none is negative, the four add to 1, and each side's own odds are one half whatever the other measures. CHSH squared is at most 8 (Tsirelson), and rational settings from the 20-21-29 triangle reach 82/29 ≈ 2.8276, above the measured 2.8266. The joint chances use the expanded form of the projector average.",
    origin := "Bell (1964); Clauser, Horne, Shimony and Holt (1969); Tsirelson (1980)" },
  { id := "Q6", evidence := .proved, proofs := [``QM.q6],
    note := "Proved from the projection postulate: after a result the state is that result's own state, so repeating gives it again. How one result comes about (the measurement problem) is not explained; the postulate is assumed.",
    origin := "von Neumann, Mathematical Foundations of Quantum Mechanics (1932)" },
  { id := "Q7", evidence := .proved, value := some 13598, proofs := [``QM.q7, ``Hydrogen.schrodingerBound_iff, ``Hydrogen.stops],
    note := "Proved from Schrödinger's radial equation for the Coulomb potential, in atomic units (the goal is about ratios). With E = −κ²/2 and the substitution u = ρ^(ℓ+1)·e^(−κρ)·Σ cₖρᵏ the equation holds term by term when (k+1)(k+2ℓ+2)·cₖ₊₁ = 2(κ(k+ℓ+1) − 1)·cₖ; a bound state is one whose series is a nonzero polynomial, and Lean proves that happens exactly when κ = 1/n, so the bound energies are exactly −1/(2n²). They rise in steps, stay below zero, crowd up to it, and their gaps follow 1 − 1/n². Not in Lean: that a series which runs on grows like e^(2κρ) and so can't be normalized (the textbook step that makes \"bound\" mean \"polynomial\"). The levels are −13.6 eV/n², 13.5983 eV to ionize with the reduced mass; finer digits need relativistic and QED corrections. PhysLean (Physlib) defines these levels but has not yet proved they are the Hamiltonian's spectrum.",
    origin := "Schrödinger (1926); Pauli (1926); Pauling and Wilson, Introduction to Quantum Mechanics (1935), §16" },
  { id := "Q8", evidence := .ruledOut, value := some 100000000000000,
    note := "Pauli's spin theory puts g = 2 in by hand, so g/2 = 1 exactly; the measured excess needs QED.",
    origin := "Pauli (1927); Schwinger (1948)" },
  { id := "Q9", evidence := .established,
    note := "Follows from the commutator by the Cauchy–Schwarz inequality; needs the infinite-dimensional states of Q1, so not in Lean here.",
    origin := "Kennard (1927); Robertson (1929)" },
  { id := "Q10", evidence := .proved, proofs := [``QM.q10],
    note := "Proved for two spin-½ particles in the singlet state with Peres and Mermin's square (σz and σx on each spin, their products, and σy on both). Each row's and column's chances are the average of its three projectors, multiplied out, and Lean works the table out from the operators and the state: none is negative, each eight add to 1, every measurement's own odds are one half in its row and in its column, and the rows' products are +1 and the third column's −1 for certain, so the sum is 6, above the measured 5.46. The three measurements of a row or column commute; that is used to write the chances and is not itself proved here.",
    origin := "Kochen and Specker (1967); Peres (1990); Mermin (1990); Cabello (2008)" },
  { id := "Q11", evidence := .ruledOut, value := some 0,
    note := "Pauli's spin theory puts g = 2 in by hand, so the anomaly is exactly 0; the measured excess needs field theory.",
    origin := "Pauli (1927); Schwinger (1948)" },
  { id := "Q12", evidence := .established, value := some 2068,
    note := "With the current carried by pairs of charge 2e, a single-valued wave function makes the trapped flux a whole multiple of h/2e = 2067.83 × 10⁻¹⁸ Wb. Not claimed in Lean: h/2e is one line of arithmetic, but the 2 rests on the pairing theory of 1957, which this sheet's two-level model does not hold. London's argument without pairs gave h/e, twice too much.",
    origin := "London (1948); Bardeen, Cooper and Schrieffer (1957); Deaver and Fairbank (1961)" },
  { id := "T2", evidence := .partly,
    note := "Unitary evolution keeps von Neumann's entropy fixed; a rise needs coarse-graining and a low-entropy start, both added from outside.",
    origin := "von Neumann (1932)" },
  { id := "T3", evidence := .unproven,
    note := "Landauer's bound comes from statistical mechanics with quantum states counted; not derived here.",
    origin := "Landauer (1961)" },
  { id := "T4", evidence := .proved, proofs := [``QM.t4, ``QM.back_step, ``QM.step_keeps],
    note := "Proved for a one-step evolution of the two-level states: a rotation with p² + q² = 1 is undone exactly by its inverse and keeps total probability. Unitary evolution is the theory's starting rule; measurement (Q6) is the exception it doesn't explain.",
    origin := "Schrödinger (1926); Wigner (1931)" },
  { id := "T5", evidence := .established,
    note := "Lattice vibrations come in quanta, so stiff, light solids like diamond hold little heat until they are hot: Einstein's model, then Debye's. Not in Lean: the Debye integral needs analysis, and the number needs diamond's measured vibration frequencies.",
    origin := "Einstein (1907); Debye (1912)" },
  { id := "C1", evidence := .established,
    note := "Evolution commutes with the Hamiltonian, so energy's average and spread stay fixed (a textbook step, not in Lean here).",
    origin := "Ehrenfest (1927); Sakurai, ch. 2" },
  { id := "C2", evidence := .established,
    note := "Follows from translation symmetry of the Hamiltonian; not in Lean here.",
    origin := "Wigner (1931)" },
  { id := "C3", evidence := .established,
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
