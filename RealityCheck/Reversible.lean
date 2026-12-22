import RealityCheck.Provers

/-
  Reversible two-step updates: a shared kit for T4 (information is preserved) and L4
  ==================================================================================

  Theory-neutral, core Lean only. Many theories write the next state from the last two,
      next = cur + μ·(cur − prev) + F(cur),
  with F any function of the whole current state (a force, a coupling, a sync). With μ = 1
  this is the Verlet step. Known mathematics, kept here so any theory can cite or copy it:

    - When μ has an inverse the step undoes exactly, for every F, and the last two states
      fix the whole history, past and future (`history_from_two`). No information is lost.
    - μ = 0 forgets the state before (`zero_forgets`).
    - Undoing is itself such a step, with coefficient 1/μ (`readBack_is_write`): a
      time-reversed run is a run of the same family, so the update alone picks no arrow.
    - For one site with a linear force s·cur, a step's 2×2 matrix has determinant μ and n
      steps have μ^n (`det_steps`): μ < 1 contracts phase space, μ = 1 keeps its volume.

  Citing a kit doesn't meet a target: a theory still has to derive that its dynamics is
  such an update with μ invertible.
-/

namespace RealityCheck.Reversible

open Lean.Grind Constructive

set_option linter.unusedSectionVars false



section Writes
variable {R : Type} [CommRing R] {ι : Type}

/-- A two-step update: from each site's last two values write its next one, with memory coefficient μ and any pull that reads the current step. -/
def write (μ : R) (F : (ι → R) → ι → R) (prev cur : ι → R) : ι → R :=
  fun i => cur i + μ * (cur i - prev i) + F cur i

/-- Read the entry before from the last two, using ν, an inverse of μ. -/
def readBack (ν : R) (F : (ι → R) → ι → R) (cur next : ι → R) : ι → R :=
  fun i => cur i + ν * (cur i - next i + F cur i)

/-- 1. Reading back undoes a write, for every pull. -/
theorem readBack_write (μ ν : R) (h : ν * μ = 1) (F : (ι → R) → ι → R) (prev cur : ι → R) :
    readBack ν F cur (write μ F prev cur) = prev := by
  funext i
  unfold readBack write
  have e : ν * (cur i - (cur i + μ * (cur i - prev i) + F cur i) + F cur i)
      = -((ν * μ) * (cur i - prev i)) := by constructive_arith
  rw [e, h]; constructive_arith

/-- 1. And a write undoes a read-back. -/
theorem write_readBack (μ ν : R) (h : μ * ν = 1) (F : (ι → R) → ι → R) (cur next : ι → R) :
    write μ F (readBack ν F cur next) cur = next := by
  funext i
  unfold readBack write
  have e : μ * (cur i - (cur i + ν * (cur i - next i + F cur i)))
      = -((μ * ν) * (cur i - next i + F cur i)) := by constructive_arith
  rw [e, h]; constructive_arith

/-- 4. Time reversal: reading back is a write with coefficient ν and the pull scaled by ν. -/
theorem readBack_is_write (ν : R) (F : (ι → R) → ι → R) (cur next : ι → R) :
    readBack ν F cur next = write ν (fun c i => ν * F c i) next cur := by
  funext i
  unfold readBack write
  constructive_arith

/-- 3. With μ = 0 the write forgets the entry before. -/
theorem zero_forgets (F : (ι → R) → ι → R) (prev prev' cur : ι → R) :
    write (0 : R) F prev cur = write 0 F prev' cur := by
  funext i
  unfold write
  constructive_arith

/-- A run of the update: entries at steps 0, 1, 2, … -/
def Run (μ : R) (F : (ι → R) → ι → R) (L : Nat → ι → R) : Prop :=
  ∀ t, L (t + 2) = write μ F (L t) (L (t + 1))

/-- One step back: agreeing on two consecutive steps forces agreement one step earlier. -/
theorem agree_back (μ ν : R) (h : ν * μ = 1) (F : (ι → R) → ι → R) (L M : Nat → ι → R)
    (hL : Run μ F L) (hM : Run μ F M) (t : Nat)
    (h1 : L (t + 1) = M (t + 1)) (h2 : L (t + 2) = M (t + 2)) : L t = M t := by
  have a := readBack_write μ ν h F (L t) (L (t + 1))
  have b := readBack_write μ ν h F (M t) (M (t + 1))
  rw [← hL t] at a
  rw [← hM t] at b
  rw [← a, ← b, h1, h2]

/-- 2. The last two entries hold the whole history, past and future. -/
theorem history_from_two (μ ν : R) (h : ν * μ = 1) (F : (ι → R) → ι → R) (L M : Nat → ι → R)
    (hL : Run μ F L) (hM : Run μ F M) (n : Nat)
    (h0 : L n = M n) (h1 : L (n + 1) = M (n + 1)) : ∀ m, L m = M m := by
  -- the past, walking down
  have past : ∀ d t, t + d = n → L t = M t ∧ L (t + 1) = M (t + 1) := by
    intro d
    induction d with
    | zero => intro t ht; simp at ht; subst ht; exact ⟨h0, h1⟩
    | succ d ih =>
      intro t ht
      have ⟨a, b⟩ := ih (t + 1) (by constructive_arith)
      exact ⟨agree_back μ ν h F L M hL hM t a b, a⟩
  -- the future, walking up
  have fut : ∀ d, L (n + d) = M (n + d) ∧ L (n + d + 1) = M (n + d + 1) := by
    intro d
    induction d with
    | zero => exact ⟨h0, h1⟩
    | succ d ih =>
      refine ⟨by simpa [Nat.add_assoc] using ih.2, ?_⟩
      have e : n + (d + 1) + 1 = (n + d) + 2 := by constructive_arith
      rw [e, hL, hM, ih.1, ih.2]
  intro m
  by_cases hm : m ≤ n
  · exact (past (n - m) m (by constructive_arith)).1
  · have ⟨d, hd⟩ : ∃ d, m = n + d := ⟨m - n, by constructive_arith⟩
    rw [hd]; exact (fut d).1

end Writes

section Volume
variable {R : Type} [CommRing R]

/-- A 2×2 matrix [[a, b], [c, d]]. -/
structure M2 (R : Type) where
  a : R
  b : R
  c : R
  d : R

def M2.mul (X Y : M2 R) : M2 R :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d, X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def M2.det (X : M2 R) : R := X.a * X.d - X.b * X.c

def M2.one : M2 R := ⟨1, 0, 0, 1⟩

theorem M2.det_mul (X Y : M2 R) : (X.mul Y).det = X.det * Y.det := by
  unfold M2.mul M2.det; constructive_arith

/-- One cell's step with straight-line pull s·cur: (prev, cur) ↦ (cur, −μ·prev + (1 + μ + s)·cur). -/
def stepMat (μ s : R) : M2 R := ⟨0, 1, -μ, 1 + μ + s⟩

/-- 5. A step squeezes the record by μ, whatever the pull's slope. -/
theorem det_stepMat (μ s : R) : (stepMat μ s).det = μ := by
  unfold stepMat M2.det; constructive_arith

/-- n steps, each with its own pull slope s t. -/
def steps (μ : R) (s : Nat → R) : Nat → M2 R
  | 0 => M2.one
  | n + 1 => (stepMat μ (s n)).mul (steps μ s n)

/-- 5. n steps squeeze by μ^n. -/
theorem det_steps (μ : R) (s : Nat → R) (n : Nat) : (steps μ s n).det = μ ^ n := by
  induction n with
  | zero => unfold steps M2.one M2.det; constructive_arith
  | succ n ih => rw [steps, M2.det_mul, det_stepMat, ih]; constructive_arith

end Volume

end RealityCheck.Reversible
