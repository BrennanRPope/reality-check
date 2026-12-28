import RealityCheck.Goals
import RealityCheck.QuarterTurn

/-!
# Two spins that trade energy, without choice (for C1 to C3)

Two spin-½ particles sit in a uniform field along z and are coupled by exchange. The picture: four hands, each turning at its
own steady rate. Up-up, down-down and the symmetric and antisymmetric mixtures of up-down and down-up are the energy states, so
time only turns each one's amplitude, by e^(−iEt) (`phase`), and never changes its size.

- **The energy** is an operator on the four up and down amplitudes (`energyOn`): each spin's z part, times the field, and the swap
  of the two spins, times the exchange. Applied to each of the four states it gives the same state back, times one number, that
  state's energy (`energy_up_up`, `energy_down_down`, `energy_symmetric`, `energy_antisymmetric`), and every state of the pair is
  a sum of the four (`energy_states`). The numbers are the rates `evolve` turns them at. The total handed over is the operator's
  average (`energy_is_average`), and each spin's z is the average of its own z part (`first_z`, `second_z`).
- **What stays.** Every total here is made of the four sizes, so nothing can change it (`energy_kept`, `carried_kept`).
- **What moves.** Started as up-down, the two mixtures turn apart, and the first spin's z part is cos of twice the exchange
  rate times t (`swing`): up at the start, more down than up at t = 1. Its energy in the field has gone to the second spin,
  while the exchange energy is zero throughout. After a quarter turn of its phase the first spin is all the way down (`z_flip`).
- **On its own**, a spin turns about the field (Larmor precession). Two spins that both lie along x do just that, side by side,
  at every time (`both_alone`).

The same pair is then read as two particles trading a momentum (`boxKit`) or an angular momentum (`ringKit`): each particle's two
levels are two plane waves instead of up and down, and the algebra is the same.

**What is put in by hand:** the energy operator with its two couplings; that an energy state turns at the rate of its energy
(Schrödinger's equation, solved; `phase_tick` is its first step); and, for C2 and C3, which two waves the levels are. C2 and C3
rest on the same swing as C1. The units make half the field energy and half the exchange energy 1, with ħ = 1; π
comes in only as the time of the full swap, a quarter turn, π/2.

Known physics (Heisenberg 1926 for the exchange; Larmor precession). `Theories/QuantumMechanics.lean` hands this pair over in
its exact model, for C1 to C3, and has the same pair on Mathlib's reals. On the constructive reals; core Lean only, no choice.
-/

namespace RealityCheck.TwoSpins

open Lean.Grind Constructive ConstructiveOrderedField ConstructiveReal Cx

local notation "R" => ConstructiveReal

/-! ## Phases -/

/-- The phase e^(−iEt) of a state of energy E. -/
def phase (E t : R) : Cx R := turn (-(E * t))

theorem phase_start (E : R) (z : Cx R) : phase E 0 * z = z := by
  show turn (-(E * 0)) * z = z
  rw [show -(E * 0) = (0 : R) by constructive_ring, turn_zero]; constructive_ring

theorem phase_flow (E s t : R) (z : Cx R) : phase E (s + t) * z = phase E s * (phase E t * z) := by
  show turn (-(E * (s + t))) * z = turn (-(E * s)) * (turn (-(E * t)) * z)
  rw [show -(E * (s + t)) = -(E * s) + -(E * t) by constructive_ring, turn_add]; constructive_ring

theorem phase_mul (E F t : R) : phase E t * phase F t = phase (E + F) t := by
  show turn (-(E * t)) * turn (-(F * t)) = turn (-((E + F) * t))
  rw [← turn_add]; exact congrArg turn (by constructive_ring)

theorem conj_phase (E t : R) : conj (phase E t) = phase (-E) t :=
  (conj_turn _).trans (congrArg turn (show -(-(E * t)) = -(-E * t) by constructive_ring))

/-- **A phase never changes a size.** -/
theorem normSq_phase_mul (E t : R) (z : Cx R) : normSq (phase E t * z) = normSq z := by
  rw [normSq_mul, show normSq (phase E t) = 1 from normSq_turn _]; constructive_ring

/-- **The rate of a phase**: over a short time, with Et of size at most e, the phase moves from 1 to 1 − iEt, to within e² each way.
This is what "turns at the rate E" means. -/
theorem phase_tick {E t e : R} (h0 : 0 ≤ e) (h1 : e ≤ 1) (up : E * t ≤ e) (down : -e ≤ E * t) :
    ((phase E t).re ≤ 1 + e * e ∧ 1 + -(e * e) ≤ (phase E t).re) ∧
      ((phase E t).im ≤ -(E * t) + e * e ∧ -(E * t) + -(e * e) ≤ (phase E t).im) := by
  refine turn_tick (t := -(E * t)) h0 h1 (le_iff_sub_nonneg.mpr ?_) (le_iff_sub_nonneg.mpr ?_)
  · rw [show e - -(E * t) = E * t - -e by constructive_ring]; exact le_iff_sub_nonneg.mp down
  · rw [show -(E * t) - -e = e - E * t by constructive_ring]; exact le_iff_sub_nonneg.mp up

/-! ## The pair -/

/-- The state: amplitudes of up-up and down-down, and the symmetric and antisymmetric parts of the mixed states
(up-down = `sy + an`, down-up = `sy − an`). -/
@[ext] structure Sys where
  uu : Cx R
  dd : Cx R
  sy : Cx R
  an : Cx R

/-- Half a spin's level spacing in the field. Its value sets the unit of energy. -/
def fieldRate : R := 1
/-- Half the exchange coupling, chosen equal to `fieldRate`. -/
def exchangeRate : R := 1

/-- The evolution: each energy state turns at its own rate. -/
def evolve (t : R) (x : Sys) : Sys :=
  ⟨phase (fieldRate + fieldRate + exchangeRate) t * x.uu, phase (-(fieldRate + fieldRate) + exchangeRate) t * x.dd,
    phase exchangeRate t * x.sy, phase (-exchangeRate) t * x.an⟩

theorem evolve_zero (x : Sys) : evolve 0 x = x :=
  Sys.ext (phase_start _ _) (phase_start _ _) (phase_start _ _) (phase_start _ _)

theorem evolve_add (s t : R) (x : Sys) : evolve (s + t) x = evolve s (evolve t x) :=
  Sys.ext (phase_flow _ _ _ _) (phase_flow _ _ _ _) (phase_flow _ _ _ _) (phase_flow _ _ _ _)

def ud (x : Sys) : Cx R := x.sy + x.an
def du (x : Sys) : Cx R := x.sy - x.an

/-- One spin as seen on its own: its transverse spin `w = ⟨σx⟩ + i⟨σy⟩` and its `z = ⟨σz⟩`. -/
@[ext] structure Part where
  w : Cx R
  z : R

/-- A spin's own state, from the pair's four amplitudes: both up, this one up, the other one up, both down. -/
def seen (both mine other neither : Cx R) : Part :=
  ⟨2 * (conj both * other + conj mine * neither), normSq both + normSq mine - normSq other - normSq neither⟩

/-- The first and second spin's own state: the same reading, with the two mixed amplitudes swapped. -/
def part (i : Fin 2) (x : Sys) : Part := if i = 0 then seen x.uu (ud x) (du x) x.dd else seen x.uu (du x) (ud x) x.dd

theorem part_zero (x : Sys) : part 0 x = seen x.uu (ud x) (du x) x.dd := ite_eq_left rfl
theorem part_one (x : Sys) : part 1 x = seen x.uu (du x) (ud x) x.dd := ite_eq_right (by decide)

/-- A spin alone in the field turns about it, keeping its z part. -/
def alone (t : R) (p : Part) : Part := ⟨phase (-(fieldRate + fieldRate)) t * p.w, p.z⟩

/-- The energy held between the spins: the exchange. -/
def between (x : Sys) : R := exchangeRate * (normSq x.uu + normSq x.dd + 2 * normSq x.sy - 2 * normSq x.an)

/-- The pieces handed over: a spin's energy in the field, and the exchange energy held between them. -/
def kit : Conserved constructiveRealScalars where
  Sys := Sys
  evolve := evolve
  Part := Part
  part := part
  alone := alone
  energyOf p := fieldRate * p.z
  momentumOf _ _ := (0 : R)
  angMomOf _ _ := (0 : R)
  between := between

/-! ## What stays -/

/-- The z parts summed over the pair: twice the weight of up-up less down-down. -/
theorem z_sum (x : Sys) : (part 0 x).z + (part 1 x).z = 2 * (normSq x.uu - normSq x.dd) := by
  rw [part_zero, part_one]
  show normSq x.uu + normSq (ud x) - normSq (du x) - normSq x.dd + (normSq x.uu + normSq (du x) - normSq (ud x) - normSq x.dd) = _
  constructive_ring

theorem z_sum_kept (t : R) (x : Sys) :
    (part 0 (evolve t x)).z + (part 1 (evolve t x)).z = (part 0 x).z + (part 1 x).z := by
  rw [z_sum, z_sum]
  show 2 * (normSq (phase _ t * x.uu) - normSq (phase _ t * x.dd)) = _
  rw [normSq_phase_mul, normSq_phase_mul]

theorem between_kept (t : R) (x : Sys) : between (evolve t x) = between x := by
  show exchangeRate * (normSq (phase _ t * x.uu) + normSq (phase _ t * x.dd) + 2 * normSq (phase _ t * x.sy)
    - 2 * normSq (phase _ t * x.an)) = _
  rw [normSq_phase_mul, normSq_phase_mul, normSq_phase_mul, normSq_phase_mul]; rfl

theorem energy_eq (x : Sys) : kit.energy x = fieldRate * ((part 0 x).z + (part 1 x).z) + between x := by
  show fieldRate * (part 0 x).z + fieldRate * (part 1 x).z + between x = _
  constructive_ring

theorem energy_kept (t : R) (x : Sys) : kit.energy (evolve t x) = kit.energy x := by
  rw [energy_eq, energy_eq, z_sum_kept, between_kept]

/-! ## The energy, and its four states -/

/-- The pair by its four up and down amplitudes: up-up, up-down, down-up, down-down. -/
@[ext] structure Amplitudes where
  uu : Cx R
  ud : Cx R
  du : Cx R
  dd : Cx R

/-- The state `x`, read in up and down. -/
def amplitudes (x : Sys) : Amplitudes := ⟨x.uu, ud x, du x, x.dd⟩

def plus (ψ φ : Amplitudes) : Amplitudes := ⟨ψ.uu + φ.uu, ψ.ud + φ.ud, ψ.du + φ.du, ψ.dd + φ.dd⟩
def times (r : R) (ψ : Amplitudes) : Amplitudes :=
  ⟨ofScalar r * ψ.uu, ofScalar r * ψ.ud, ofScalar r * ψ.du, ofScalar r * ψ.dd⟩

/-- The z part of the first spin and of the second, σz: up stays, down changes sign. -/
def zFirst (ψ : Amplitudes) : Amplitudes := ⟨ψ.uu, ψ.ud, -ψ.du, -ψ.dd⟩
def zSecond (ψ : Amplitudes) : Amplitudes := ⟨ψ.uu, -ψ.ud, ψ.du, -ψ.dd⟩
/-- The two spins swapped. -/
def swap (ψ : Amplitudes) : Amplitudes := ⟨ψ.uu, ψ.du, ψ.ud, ψ.dd⟩

/-- **The energy** (the Hamiltonian): the field on each spin's z part, and the exchange on the swap. -/
def energyOn (ψ : Amplitudes) : Amplitudes := plus (times fieldRate (plus (zFirst ψ) (zSecond ψ))) (times exchangeRate (swap ψ))

/-- **The energy only multiplies.** In plain words: applied to any state of the pair, the energy multiplies each of the four parts
by its own number, and those are the rates at which `evolve` turns them. -/
theorem energy_states (x : Sys) : energyOn (amplitudes x) = amplitudes
    ⟨ofScalar (fieldRate + fieldRate + exchangeRate) * x.uu, ofScalar (-(fieldRate + fieldRate) + exchangeRate) * x.dd,
      ofScalar exchangeRate * x.sy, ofScalar (-exchangeRate) * x.an⟩ := by
  rw [ofScalar_add, ofScalar_add, ofScalar_add, ofScalar_neg, ofScalar_neg, ofScalar_add]
  refine Amplitudes.ext ?_ ?_ ?_ ?_
  · show ofScalar fieldRate * (x.uu + x.uu) + ofScalar exchangeRate * x.uu
      = (ofScalar fieldRate + ofScalar fieldRate + ofScalar exchangeRate) * x.uu
    constructive_ring
  · show ofScalar fieldRate * (x.sy + x.an + -(x.sy + x.an)) + ofScalar exchangeRate * (x.sy - x.an)
      = ofScalar exchangeRate * x.sy + -ofScalar exchangeRate * x.an
    constructive_ring
  · show ofScalar fieldRate * (-(x.sy - x.an) + (x.sy - x.an)) + ofScalar exchangeRate * (x.sy + x.an)
      = ofScalar exchangeRate * x.sy - -ofScalar exchangeRate * x.an
    constructive_ring
  · show ofScalar fieldRate * (-x.dd + -x.dd) + ofScalar exchangeRate * x.dd
      = (-(ofScalar fieldRate + ofScalar fieldRate) + ofScalar exchangeRate) * x.dd
    constructive_ring

/-- Up-up is an energy state: the energy gives it back, times its own energy. So are the other three below. -/
theorem energy_up_up (z : Cx R) : energyOn (amplitudes ⟨z, 0, 0, 0⟩)
    = times (fieldRate + fieldRate + exchangeRate) (amplitudes ⟨z, 0, 0, 0⟩) := by
  rw [energy_states]
  refine Amplitudes.ext rfl ?_ ?_ ?_
  · show ofScalar exchangeRate * 0 + ofScalar (-exchangeRate) * 0 = ofScalar (fieldRate + fieldRate + exchangeRate) * (0 + 0)
    constructive_ring
  · show ofScalar exchangeRate * 0 - ofScalar (-exchangeRate) * 0 = ofScalar (fieldRate + fieldRate + exchangeRate) * (0 - 0)
    constructive_ring
  · show ofScalar (-(fieldRate + fieldRate) + exchangeRate) * 0 = ofScalar (fieldRate + fieldRate + exchangeRate) * 0
    constructive_ring

theorem energy_down_down (z : Cx R) : energyOn (amplitudes ⟨0, z, 0, 0⟩)
    = times (-(fieldRate + fieldRate) + exchangeRate) (amplitudes ⟨0, z, 0, 0⟩) := by
  rw [energy_states]
  refine Amplitudes.ext ?_ ?_ ?_ rfl
  · show ofScalar (fieldRate + fieldRate + exchangeRate) * 0 = ofScalar (-(fieldRate + fieldRate) + exchangeRate) * 0
    constructive_ring
  · show ofScalar exchangeRate * 0 + ofScalar (-exchangeRate) * 0 = ofScalar (-(fieldRate + fieldRate) + exchangeRate) * (0 + 0)
    constructive_ring
  · show ofScalar exchangeRate * 0 - ofScalar (-exchangeRate) * 0 = ofScalar (-(fieldRate + fieldRate) + exchangeRate) * (0 - 0)
    constructive_ring

/-- The symmetric mixture of up-down and down-up. -/
theorem energy_symmetric (z : Cx R) : energyOn (amplitudes ⟨0, 0, z, 0⟩) = times exchangeRate (amplitudes ⟨0, 0, z, 0⟩) := by
  rw [energy_states]
  refine Amplitudes.ext ?_ ?_ ?_ ?_
  · show ofScalar (fieldRate + fieldRate + exchangeRate) * 0 = ofScalar exchangeRate * 0
    constructive_ring
  · show ofScalar exchangeRate * z + ofScalar (-exchangeRate) * 0 = ofScalar exchangeRate * (z + 0)
    constructive_ring
  · show ofScalar exchangeRate * z - ofScalar (-exchangeRate) * 0 = ofScalar exchangeRate * (z - 0)
    constructive_ring
  · show ofScalar (-(fieldRate + fieldRate) + exchangeRate) * 0 = ofScalar exchangeRate * 0
    constructive_ring

/-- The antisymmetric mixture. -/
theorem energy_antisymmetric (z : Cx R) : energyOn (amplitudes ⟨0, 0, 0, z⟩)
    = times (-exchangeRate) (amplitudes ⟨0, 0, 0, z⟩) := by
  rw [energy_states]
  refine Amplitudes.ext ?_ ?_ ?_ ?_
  · show ofScalar (fieldRate + fieldRate + exchangeRate) * 0 = ofScalar (-exchangeRate) * 0
    constructive_ring
  · show ofScalar exchangeRate * 0 + ofScalar (-exchangeRate) * z = ofScalar (-exchangeRate) * (0 + z)
    constructive_ring
  · show ofScalar exchangeRate * 0 - ofScalar (-exchangeRate) * z = ofScalar (-exchangeRate) * (0 - z)
    constructive_ring
  · show ofScalar (-(fieldRate + fieldRate) + exchangeRate) * 0 = ofScalar (-exchangeRate) * 0
    constructive_ring

/-- The inner product of two states. With φ an operator applied to ψ it is that operator's average in ψ. -/
def overlap (ψ φ : Amplitudes) : Cx R := conj ψ.uu * φ.uu + conj ψ.ud * φ.ud + conj ψ.du * φ.du + conj ψ.dd * φ.dd

theorem overlap_plus (ψ φ χ : Amplitudes) : overlap ψ (plus φ χ) = overlap ψ φ + overlap ψ χ := by
  show conj ψ.uu * (φ.uu + χ.uu) + conj ψ.ud * (φ.ud + χ.ud) + conj ψ.du * (φ.du + χ.du) + conj ψ.dd * (φ.dd + χ.dd)
    = conj ψ.uu * φ.uu + conj ψ.ud * φ.ud + conj ψ.du * φ.du + conj ψ.dd * φ.dd
      + (conj ψ.uu * χ.uu + conj ψ.ud * χ.ud + conj ψ.du * χ.du + conj ψ.dd * χ.dd)
  constructive_ring

theorem overlap_times (ψ : Amplitudes) (r : R) (φ : Amplitudes) : overlap ψ (times r φ) = ofScalar r * overlap ψ φ := by
  show conj ψ.uu * (ofScalar r * φ.uu) + conj ψ.ud * (ofScalar r * φ.ud) + conj ψ.du * (ofScalar r * φ.du)
      + conj ψ.dd * (ofScalar r * φ.dd)
    = ofScalar r * (conj ψ.uu * φ.uu + conj ψ.ud * φ.ud + conj ψ.du * φ.du + conj ψ.dd * φ.dd)
  constructive_ring

theorem conj_mul_self (z : Cx R) : conj z * z = ofScalar (normSq z) := by
  rw [← mul_conj]; constructive_ring

/-- Each spin's z is the average of its own z part. -/
theorem first_z (x : Sys) : overlap (amplitudes x) (zFirst (amplitudes x)) = ofScalar (part 0 x).z := by
  rw [part_zero]
  show conj x.uu * x.uu + conj (ud x) * ud x + conj (du x) * -du x + conj x.dd * -x.dd
    = ofScalar (normSq x.uu + normSq (ud x) - normSq (du x) - normSq x.dd)
  rw [show normSq x.uu + normSq (ud x) - normSq (du x) - normSq x.dd
      = normSq x.uu + normSq (ud x) + -normSq (du x) + -normSq x.dd by constructive_ring,
    ofScalar_add, ofScalar_add, ofScalar_add, ofScalar_neg, ofScalar_neg, ← conj_mul_self, ← conj_mul_self, ← conj_mul_self,
    ← conj_mul_self]
  constructive_ring

theorem second_z (x : Sys) : overlap (amplitudes x) (zSecond (amplitudes x)) = ofScalar (part 1 x).z := by
  rw [part_one]
  show conj x.uu * x.uu + conj (ud x) * -ud x + conj (du x) * du x + conj x.dd * -x.dd
    = ofScalar (normSq x.uu + normSq (du x) - normSq (ud x) - normSq x.dd)
  rw [show normSq x.uu + normSq (du x) - normSq (ud x) - normSq x.dd
      = normSq x.uu + -normSq (ud x) + normSq (du x) + -normSq x.dd by constructive_ring,
    ofScalar_add, ofScalar_add, ofScalar_add, ofScalar_neg, ofScalar_neg, ← conj_mul_self, ← conj_mul_self, ← conj_mul_self,
    ← conj_mul_self]
  constructive_ring

/-- What is held between the spins is the average of the exchange on the swap. -/
theorem between_is_average (x : Sys) :
    overlap (amplitudes x) (times exchangeRate (swap (amplitudes x))) = ofScalar (between x) := by
  have scale : ofScalar (between x) = ofScalar exchangeRate
      * ofScalar (normSq x.uu + normSq x.dd + 2 * normSq x.sy - 2 * normSq x.an) := ofScalar_mul exchangeRate _
  rw [scale, show normSq x.uu + normSq x.dd + 2 * normSq x.sy - 2 * normSq x.an
      = normSq x.uu + normSq x.dd + (normSq x.sy + normSq x.sy) + -(normSq x.an + normSq x.an) by constructive_ring,
    ofScalar_add, ofScalar_add, ofScalar_add, ofScalar_neg, ofScalar_add, ofScalar_add, ← conj_mul_self, ← conj_mul_self,
    ← conj_mul_self, ← conj_mul_self]
  have minus : conj (x.sy - x.an) = conj x.sy - conj x.an :=
    Cx.ext' rfl (show -(x.sy.im - x.an.im) = -x.sy.im - -x.an.im by constructive_ring)
  show conj x.uu * (ofScalar exchangeRate * x.uu) + conj (x.sy + x.an) * (ofScalar exchangeRate * (x.sy - x.an))
    + conj (x.sy - x.an) * (ofScalar exchangeRate * (x.sy + x.an)) + conj x.dd * (ofScalar exchangeRate * x.dd) = _
  rw [conj_add, minus]; constructive_ring

/-- **The total handed over is the energy's average.** -/
theorem energy_is_average (x : Sys) : overlap (amplitudes x) (energyOn (amplitudes x)) = ofScalar (kit.energy x) := by
  show overlap (amplitudes x) (plus (times fieldRate (plus (zFirst (amplitudes x)) (zSecond (amplitudes x))))
    (times exchangeRate (swap (amplitudes x)))) = _
  rw [overlap_plus, overlap_times _ fieldRate, overlap_plus, first_z, second_z, between_is_average, energy_eq, ofScalar_add,
    ofScalar_mul, ofScalar_add]

/-! ## Each spin on its own -/

def half : R := ofFraction (1 / 2)
theorem half_add_half : half + half = 1 :=
  eq_of (x := SettlingRun.add (SettlingRun.const (1 / 2)) (SettlingRun.const (1 / 2))) (y := SettlingRun.const 1) fun _ =>
    show (1 : Fraction) / 2 + 1 / 2 = 1 by decide +kernel
theorem half_pos : 0 < half := lt_of_fractions (p := 0) (by decide +kernel)

/-- Both spins along x: the exchange only adds a common phase, so each turns in the field as if alone. -/
def bothX : Sys := ⟨ofScalar half, ofScalar half, ofScalar half, 0⟩

theorem both_seen (i : Fin 2) (t : R) : part i (evolve t bothX)
    = seen (phase (fieldRate + fieldRate + exchangeRate) t * ofScalar half) (phase exchangeRate t * ofScalar half)
        (phase exchangeRate t * ofScalar half) (phase (-(fieldRate + fieldRate) + exchangeRate) t * ofScalar half) := by
  have a : ud (evolve t bothX) = phase exchangeRate t * ofScalar half := by
    show phase exchangeRate t * ofScalar half + phase (-exchangeRate) t * 0 = _; constructive_ring
  have b : du (evolve t bothX) = phase exchangeRate t * ofScalar half := by
    show phase exchangeRate t * ofScalar half - phase (-exchangeRate) t * 0 = _; constructive_ring
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · rw [part_zero, a, b]; rfl
  · rw [part_one, a, b]; rfl

theorem both_seen_start (i : Fin 2) :
    part i bothX = seen (ofScalar half) (ofScalar half) (ofScalar half) (ofScalar half) := by
  have h := both_seen i 0
  rwa [evolve_zero, phase_start, phase_start, phase_start] at h

theorem both_alone (t : R) (i : Fin 2) : part i (evolve t bothX) = alone t (part i bothX) := by
  rw [both_seen, both_seen_start]
  have up : conj (phase (fieldRate + fieldRate + exchangeRate) t) * phase exchangeRate t = phase (-(fieldRate + fieldRate)) t := by
    rw [conj_phase, phase_mul]; exact congrArg (fun E => phase E t) (by constructive_ring)
  have down : conj (phase exchangeRate t) * phase (-(fieldRate + fieldRate) + exchangeRate) t = phase (-(fieldRate + fieldRate)) t := by
    rw [conj_phase, phase_mul]; exact congrArg (fun E => phase E t) (by constructive_ring)
  refine Part.ext ?_ ?_
  · show 2 * (conj (phase (fieldRate + fieldRate + exchangeRate) t * ofScalar half) * (phase exchangeRate t * ofScalar half)
        + conj (phase exchangeRate t * ofScalar half) * (phase (-(fieldRate + fieldRate) + exchangeRate) t * ofScalar half))
      = phase (-(fieldRate + fieldRate)) t * (2 * (conj (ofScalar half) * ofScalar half + conj (ofScalar half) * ofScalar half))
    rw [conj_mul, conj_mul]
    generalize conj (ofScalar half) = h'; generalize ofScalar half = h
    calc _ = 2 * (conj (phase (fieldRate + fieldRate + exchangeRate) t) * phase exchangeRate t * (h' * h)
          + conj (phase exchangeRate t) * phase (-(fieldRate + fieldRate) + exchangeRate) t * (h' * h)) := by constructive_ring
      _ = _ := by rw [up, down]; constructive_ring
  · show normSq (phase (fieldRate + fieldRate + exchangeRate) t * ofScalar half) + normSq (phase exchangeRate t * ofScalar half)
        - normSq (phase exchangeRate t * ofScalar half) - normSq (phase (-(fieldRate + fieldRate) + exchangeRate) t * ofScalar half)
      = normSq (ofScalar half) + normSq (ofScalar half) - normSq (ofScalar half) - normSq (ofScalar half)
    rw [normSq_phase_mul, normSq_phase_mul, normSq_phase_mul]

theorem cos_two_lt_one : cos 2 < 1 := lt_trans cos_two_neg zero_lt_one

/-- By t = 1 a spin along x has turned away from where it started. -/
theorem alone_moves : alone 1 (part 0 bothX) ≠ part 0 bothX := by
  rw [both_seen_start]
  intro e
  have start : (2 : Cx R) * (conj (ofScalar half) * ofScalar half + conj (ofScalar half) * ofScalar half) = 1 := by
    have h : conj (ofScalar half) = ofScalar half := Cx.ext' rfl (show -(0 : R) = 0 by constructive_ring)
    have one : ofScalar half + ofScalar half = (1 : Cx R) := Cx.ext' half_add_half (show (0 : R) + 0 = 0 by constructive_ring)
    rw [h]
    calc _ = (ofScalar half + ofScalar half) * (ofScalar half + ofScalar half) := by constructive_ring
      _ = 1 := by rw [one]; constructive_ring
  have w : phase (-(fieldRate + fieldRate)) 1 * (2 * (conj (ofScalar half) * ofScalar half + conj (ofScalar half) * ofScalar half))
      = 2 * (conj (ofScalar half) * ofScalar half + conj (ofScalar half) * ofScalar half) := congrArg Part.w e
  rw [start, show phase (-(fieldRate + fieldRate)) 1 * 1 = phase (-(fieldRate + fieldRate)) 1 by constructive_ring] at w
  have c : cos (-(-(fieldRate + fieldRate) * 1)) = 1 := congrArg Cx.re w
  rw [show -(-(fieldRate + fieldRate) * 1) = (2 : R) by unfold fieldRate; constructive_ring] at c
  exact ne_of_apart (.inl cos_two_lt_one) c

theorem flow : kit.flow := ⟨evolve_zero, fun s t x _ _ => evolve_add s t x⟩

theorem parts : kit.parts :=
  ⟨⟨fun p => Part.ext (phase_start _ p.w) rfl, fun s t p _ _ => Part.ext (phase_flow _ s t p.w) rfl⟩,
    (1 : R), bothX, le_of_lt zero_lt_one, both_alone 1, alone_moves⟩

/-! ## What moves -/

/-- Started as up-down. -/
def upDown : Sys := ⟨0, 0, ofScalar half, ofScalar half⟩

/-- Two mirror-image hands: the size of their sum less the size of their difference. -/
theorem sum_less_difference (z : Cx R) :
    normSq (z * ofScalar half + conj z * ofScalar half) - normSq (z * ofScalar half - conj z * ofScalar half)
      = z.re * z.re - z.im * z.im := by
  have e : (half + half) * (half + half) * (z.re * z.re - z.im * z.im) = z.re * z.re - z.im * z.im := by
    rw [half_add_half]; constructive_ring
  refine Eq.trans ?_ e
  show (z.re * half - z.im * 0 + (z.re * half - -z.im * 0)) * (z.re * half - z.im * 0 + (z.re * half - -z.im * 0))
      + (z.re * 0 + z.im * half + (z.re * 0 + -z.im * half)) * (z.re * 0 + z.im * half + (z.re * 0 + -z.im * half))
      - ((z.re * half - z.im * 0 - (z.re * half - -z.im * 0)) * (z.re * half - z.im * 0 - (z.re * half - -z.im * 0))
        + (z.re * 0 + z.im * half - (z.re * 0 + -z.im * half)) * (z.re * 0 + z.im * half - (z.re * 0 + -z.im * half)))
    = _
  constructive_ring

/-- **The swing**: started as up-down, the first spin's z part at time t is the cosine of twice the exchange rate times t. In
plain words: the exchange passes "up" back and forth between the two. -/
theorem swing (t : R) : (part 0 (evolve t upDown)).z = cos (-(exchangeRate * t) + -(exchangeRate * t)) := by
  rw [part_zero]
  show normSq (phase (fieldRate + fieldRate + exchangeRate) t * 0)
      + normSq (phase exchangeRate t * ofScalar half + phase (-exchangeRate) t * ofScalar half)
      - normSq (phase exchangeRate t * ofScalar half - phase (-exchangeRate) t * ofScalar half)
      - normSq (phase (-(fieldRate + fieldRate) + exchangeRate) t * 0) = _
  rw [normSq_phase_mul, normSq_phase_mul, normSq_zero, ← conj_phase, cos_add]
  have s := sum_less_difference (phase exchangeRate t)
  change _ = cos (-(exchangeRate * t)) * cos (-(exchangeRate * t)) - sin (-(exchangeRate * t)) * sin (-(exchangeRate * t)) at s
  rw [← s]; constructive_ring

theorem z_start : (part 0 upDown).z = 1 := by
  have h := swing 0
  rwa [evolve_zero, show -(exchangeRate * 0) + -(exchangeRate * 0) = (0 : R) by constructive_ring, cos_zero] at h

theorem z_later : (part 0 (evolve 1 upDown)).z = cos 2 := by
  rw [swing, show -(exchangeRate * 1) + -(exchangeRate * 1) = -(2 : R) by unfold exchangeRate; constructive_ring, cos_neg]

/-- **The full swap**: after a quarter turn of the exchange's phase the first spin, started up, is all the way down. In plain words: the
two hands started level and turn opposite ways, so when each has gone a quarter round they point opposite ways. -/
theorem z_flip : (part 0 (evolve QuarterTurn.quarterTurn upDown)).z = -1 := by
  rw [swing, show -(exchangeRate * QuarterTurn.quarterTurn) + -(exchangeRate * QuarterTurn.quarterTurn)
    = -(QuarterTurn.quarterTurn + QuarterTurn.quarterTurn) by unfold exchangeRate; constructive_ring, cos_neg]
  exact congrArg Cx.re QuarterTurn.turn_half

theorem between_upDown : between upDown = 0 := by
  show exchangeRate * (normSq (0 : Cx R) + normSq (0 : Cx R) + 2 * normSq (ofScalar half) - 2 * normSq (ofScalar half)) = 0
  rw [normSq_zero]; constructive_ring

/-- The two states that tell the totals apart: nothing, and both up. -/
def nothing : Sys := ⟨0, 0, 0, 0⟩
def bothUp : Sys := ⟨1, 0, 0, 0⟩

/-- **C1**: energy passes from one spin to the other while the total stays the same. -/
theorem c1 : Goals.C1 kit := by
  refine ⟨flow, parts, fun _ _ => rfl, energy_kept, ⟨nothing, bothUp, .inl ?_⟩, (1 : R), upDown, between_upDown,
    (between_kept 1 upDown).trans between_upDown, .inl ?_⟩
  · show kit.energy nothing < kit.energy bothUp
    rw [energy_eq, energy_eq, z_sum, z_sum]
    refine Slope.lt_of_eq_add (c := fieldRate * 2 + exchangeRate) ?_ (add_pos (mul_pos zero_lt_one Slope.two_pos) zero_lt_one)
    show fieldRate * (2 * (normSq (1 : Cx R) - normSq (0 : Cx R)))
        + exchangeRate * (normSq (1 : Cx R) + normSq (0 : Cx R) + 2 * normSq (0 : Cx R) - 2 * normSq (0 : Cx R))
      = fieldRate * (2 * (normSq (0 : Cx R) - normSq (0 : Cx R)))
        + exchangeRate * (normSq (0 : Cx R) + normSq (0 : Cx R) + 2 * normSq (0 : Cx R) - 2 * normSq (0 : Cx R))
        + (fieldRate * 2 + exchangeRate)
    rw [normSq_one, normSq_zero]; constructive_ring
  · show fieldRate * (part 0 (evolve 1 upDown)).z < fieldRate * (part 0 upDown).z
    rw [z_later, z_start]
    exact (mul_lt_mul_left (show (0 : R) < fieldRate from zero_lt_one)).mpr cos_two_lt_one

/-! ## The same pair as two particles trading momentum or angular momentum

Each part's two levels can be two plane waves instead of spin up and down. The algebra is the same: the levels differ in energy
by a fixed step, and the exchange swaps the two parts' levels at a fixed rate. Read in a long box with its ends joined, the
levels are two momenta, and the swap is what a head-on collision of equal masses does in one dimension; read on a ring, they are
two angular momenta about its axis. -/

/-- The unit arrow along axis a. -/
def axis (a i : Fin 3) : R := if i = a then 1 else 0
theorem axis_self (a : Fin 3) : axis a a = 1 := ite_eq_left rfl

/-- What a part carries along axis a when its two levels carry u·(v + 1) and u·(v − 1). -/
def carried (a : Fin 3) (u v : R) (p : Part) (i : Fin 3) : R := axis a i * (u * (v + p.z))

theorem carried_total (a : Fin 3) (u v : R) (x : Sys) (i : Fin 3) :
    carried a u v (part 0 x) i + carried a u v (part 1 x) i = axis a i * (u * (v + v + ((part 0 x).z + (part 1 x).z))) := by
  unfold carried; constructive_ring

theorem carried_kept (a : Fin 3) (u v t : R) (x : Sys) (i : Fin 3) :
    carried a u v (part 0 (evolve t x)) i + carried a u v (part 1 (evolve t x)) i
      = carried a u v (part 0 x) i + carried a u v (part 1 x) i := by
  rw [carried_total, carried_total, z_sum_kept]

theorem carried_differs (a : Fin 3) {u : R} (v : R) (hu : 0 < u) :
    carried a u v (part 0 nothing) a + carried a u v (part 1 nothing) a
      < carried a u v (part 0 bothUp) a + carried a u v (part 1 bothUp) a := by
  rw [carried_total, carried_total, z_sum, z_sum, axis_self]
  refine Slope.lt_of_eq_add (c := u * 2) ?_ (mul_pos hu Slope.two_pos)
  show 1 * (u * (v + v + 2 * (normSq (1 : Cx R) - normSq (0 : Cx R)))) = 1 * (u * (v + v + 2 * (normSq (0 : Cx R) - normSq (0 : Cx R)))) + u * 2
  rw [normSq_one, normSq_zero]; constructive_ring

theorem carried_moves (a : Fin 3) {u : R} (v : R) (hu : 0 < u) :
    carried a u v (part 0 (evolve 1 upDown)) a < carried a u v (part 0 upDown) a := by
  unfold carried
  rw [z_later, z_start, axis_self]
  exact Slope.lt_of_eq_add (c := u * (1 - cos 2)) (by constructive_ring) (mul_pos hu (lt_iff_sub_pos.mp cos_two_lt_one))

/-- Two particles in a box with its ends joined, each in a plane wave of momentum 2 or 1 (in units of ħ·2π/L). A contact force
swaps the two momenta at a fixed rate. Momentum is along the box; angular momentum isn't defined in such a box, so none is
handed over. Energies are measured from their mean. -/
def boxKit : Conserved constructiveRealScalars := { kit with momentumOf := carried 0 half 3 }

/-- Two particles on a ring, each in a wave of angular momentum 3 or 1 about the axis (in units of ħ). The waves differ by two
steps, so neither carries any average momentum along a line, and motion in the ring's plane has angular momentum only along the
axis. -/
def ringKit : Conserved constructiveRealScalars := { kit with angMomOf := carried 2 1 2 }

/-- **C2**: momentum passes from one particle to the other in the box while the total stays the same. -/
theorem c2 : Goals.C2 boxKit :=
  ⟨flow, parts, fun _ _ _ => rfl, carried_kept 0 half 3, ⟨nothing, bothUp, 0, .inl (carried_differs 0 3 half_pos)⟩,
    (1 : R), upDown, 0, .inl (carried_moves 0 3 half_pos)⟩

/-- **C3**: angular momentum passes from one particle to the other on the ring while the total stays the same. -/
theorem c3 : Goals.C3 ringKit :=
  ⟨flow, parts, fun _ _ _ => rfl, carried_kept 2 1 2, ⟨nothing, bothUp, 2, .inl (carried_differs 2 2 zero_lt_one)⟩,
    (1 : R), upDown, 2, .inl (carried_moves 2 2 zero_lt_one)⟩

end RealityCheck.TwoSpins
