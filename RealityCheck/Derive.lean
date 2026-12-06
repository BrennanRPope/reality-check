import RealityCheck.Goals

/-!
# Reality Check: a number derived from declared inputs

A number goal asks a theory to predict a measured number. Any theory can write a number down, so writing it into
`predict` never counts (it shows as adapted). This file is how a number can count: the theory

1. **declares its inputs** up front: the measured constants it takes as given, each with a name, the quantity it
   is, its value and where it was measured (`Input`);
2. gives its prediction as a **formula** in those inputs (`Formula`): a small expression tree of sums, products,
   quotients, whole-number powers and square roots, with whole numbers as the only literals, so a reader and the
   runner can both see exactly which inputs the number uses;
3. **proves in Lean** that the formula's value lies inside the measured window, for input values within two
   standard deviations of the declared ones (`Derived`; with no uncertainties declared, at the declared values).

The runner (`RealityCheck/Run.lean`) then checks what Lean can't: that the formula uses at least one declared
input, and that none of the inputs it uses is the target's own measurement (each target lists the quantities that
are its own measurement, `Target.own`). The score page prints the formula and its inputs with their sources.

What this still can't see: a formula can hide a hand-picked number behind its literals (`0·G + 1751200`). The
formula is printed so a reviewer can catch that; the check narrows the hole, it doesn't close it.

Core Lean only. π is not built in (an ordered field needn't have it): declare it as an input with quantity `pi`
and source "mathematics", to as many digits as the range needs.
-/

namespace RealityCheck

/-- Every target id. -/
def TId.all : List TId :=
  [.M1, .M2, .M3, .M4, .M5, .M6, .M7, .M8, .M9, .M10, .M11, .M12, .M14, .F1, .F2, .F3, .F4, .F5, .F6, .G1, .G2, .G3, .G4, .G5, .G6, .G7, .G8, .G9, .G10, .G11, .G13, .G14, .L1, .L2, .L3, .L4, .L5, .L6, .L7, .Q1, .Q2, .Q3, .Q4, .Q5, .Q6, .Q7, .Q8, .Q9, .Q10, .Q11, .Q12, .T1, .T2, .T3, .T4, .T5, .C1, .C2, .C3, .C4, .K1, .K2, .K3, .K4, .K5, .K6, .K7, .N1, .N2, .N3, .N4, .N5, .N6]

/-- A measured constant the theory takes as given. The value is `num / den` in `unit`. -/
structure Input where
  /-- The name formulas use for it. -/
  name : String
  /-- What quantity it is, as a short key shared across sheets (`"c"`, `"G"`, `"GM_sun"`, `"alpha"`, `"pi"`). A
  target lists the keys that are its own measurement; an input with one of those keys can't be used for it. -/
  quantity : String
  num : Int
  den : Nat := 1
  unit : String := ""
  /-- One standard deviation of the value, as `sigmaNum / den` (0 for an exact or defined value). A prediction
  matches if it lands in the window for input values within two standard deviations of the declared ones. -/
  sigmaNum : Nat := 0
  /-- Where the value comes from: the experiment or compilation, and the year. -/
  source : String
  deriving Repr, Inhabited

/-- A prediction written as an expression in the declared inputs. -/
inductive Formula where
  | input (name : String)
  | nat (n : Nat)
  | add (a b : Formula)
  | sub (a b : Formula)
  | mul (a b : Formula)
  | div (a b : Formula)
  | neg (a : Formula)
  | pow (a : Formula) (n : Nat)
  | sqrt (a : Formula)
  | root (a : Formula) (n : Nat)
  deriving Repr, Inhabited

namespace Formula

/-- The names of the inputs a formula uses. -/
def inputs : Formula → List String
  | input n => [n]
  | nat _ => []
  | add a b | sub a b | mul a b | div a b => a.inputs ++ b.inputs
  | neg a | pow a _ | sqrt a | root a _ => a.inputs

/-- The formula as text, for the score page. -/
def text : Formula → String
  | input n => n
  | nat n => toString n
  | add a b => "(" ++ a.text ++ " + " ++ b.text ++ ")"
  | sub a b => "(" ++ a.text ++ " − " ++ b.text ++ ")"
  | mul a b => a.text ++ "·" ++ b.text
  | div a b => "(" ++ a.text ++ " / " ++ b.text ++ ")"
  | neg a => "−" ++ a.text
  | pow a n => a.text ++ "^" ++ toString n
  | sqrt a => "√(" ++ a.text ++ ")"
  | root a n => "root" ++ toString n ++ "(" ++ a.text ++ ")"

variable {sc : Scalars}

/-- `x` raised to a whole-number power. -/
def npow (x : sc.S) : Nat → sc.S
  | 0 => 1
  | n + 1 => npow x n * x

/-- `Eval env f x`: the formula `f` has the value `x` when each input has the value `env` gives it. A quotient
needs a nonzero divisor, and a square root is the value `y ≥ 0` with `y·y = x` (an n-th root, with `yⁿ = x`),
where the theory's numbers have one. An input `env` doesn't know has no value. -/
inductive Eval (env : String → Option sc.S) : Formula → sc.S → Prop
  | input {n x} : env n = some x → Eval env (.input n) x
  | nat {n} : Eval env (.nat n) (ofInt (Int.ofNat n))
  | add {a b x y} : Eval env a x → Eval env b y → Eval env (.add a b) (x + y)
  | sub {a b x y} : Eval env a x → Eval env b y → Eval env (.sub a b) (x - y)
  | mul {a b x y} : Eval env a x → Eval env b y → Eval env (.mul a b) (x * y)
  | div {a b x y} : Eval env a x → Eval env b y → y ≠ 0 → Eval env (.div a b) (x / y)
  | neg {a x} : Eval env a x → Eval env (.neg a) (-x)
  | pow {a x n} : Eval env a x → Eval env (.pow a n) (npow x n)
  | sqrt {a x y} : Eval env a x → 0 ≤ y → y * y = x → Eval env (.sqrt a) y
  | root {a x y n} : Eval env a x → 0 ≤ y → npow y n = x → Eval env (.root a n) y

end Formula

/-- The value of a declared input in the theory's numbers. -/
def Input.value (sc : Scalars) (i : Input) : sc.S := ofInt i.num / ofInt (Int.ofNat i.den)

/-- The values of the declared inputs, by name (the first with that name). -/
def inputEnv (sc : Scalars) (inputs : List Input) (n : String) : Option sc.S :=
  (inputs.find? (fun i => i.name == n)).map (Input.value sc)

/-- One standard deviation of a declared input, in the theory's numbers. -/
def Input.sigma (sc : Scalars) (i : Input) : sc.S := ofInt (Int.ofNat i.sigmaNum) / ofInt (Int.ofNat i.den)

/-- `env` gives every declared input a value within two standard deviations of its declared value (or exactly
it), and knows no other name. -/
def InputsWithin (sc : Scalars) (inputs : List Input) (env : String → Option sc.S) : Prop :=
  ∀ n, match inputs.find? (fun i => i.name == n) with
    | some i => ∃ v, env n = some v ∧ (v = i.value sc ∨ Near v (i.value sc) (2 * i.sigma sc))
    | none => env n = none

theorem within_declared (sc : Scalars) (inputs : List Input) : InputsWithin sc inputs (inputEnv sc inputs) := by
  intro n
  unfold inputEnv
  cases h : inputs.find? (fun i => i.name == n) with
  | none => simp
  | some i => exact ⟨i.value sc, by simp, Or.inl rfl⟩

/-- Values for the inputs that are the declared ones except one, `x`, given a value `v` within two standard
deviations of its declared value. A number that needs an exact root, say, can be worked out at such a value of
an input with an uncertainty: the formula is the same, and the value used is inside what was measured. -/
def overrideEnv (sc : Scalars) (inputs : List Input) (x : String) (v : sc.S) (n : String) : Option sc.S :=
  if n = x then some v else inputEnv sc inputs n

theorem within_override (sc : Scalars) (inputs : List Input) {x : String} {v : sc.S} {i₀ : Input}
    (hfind : inputs.find? (fun i => i.name == x) = some i₀) (hnear : Near v (i₀.value sc) (2 * i₀.sigma sc)) :
    InputsWithin sc inputs (overrideEnv sc inputs x v) := by
  intro n
  unfold overrideEnv
  by_cases h : n = x
  · subst h; rw [hfind]; exact ⟨v, by simp, Or.inr hnear⟩
  · have := within_declared sc inputs n
    simpa [h] using this

/-- The measured window a derived number must land in, by key (a target id). -/
def rangeOfKey (key : String) : Option (Int × Int) :=
  match TId.all.find? (fun i => i.name == key) with
  | some i => if range i = (0, 0) then none else some (range i)
  | none => none

/-- `x` lies in the measured range for `key`. False for a key with no range. -/
def InRange {sc : Scalars} (key : String) (x : sc.S) : Prop :=
  match rangeOfKey key with
  | some r => ofInt r.1 ≤ x ∧ x ≤ ofInt r.2
  | none => False

/-- How to show `InRange`: name the range, then prove the two bounds. -/
theorem InRange.of {sc : Scalars} {key : String} {x : sc.S} (r : Int × Int) (h : rangeOfKey key = some r)
    (lo : ofInt r.1 ≤ x) (hi : x ≤ ofInt r.2) : InRange key x := by
  unfold InRange; rw [h]; exact ⟨lo, hi⟩

/-- For a sheet whose numbers are the rationals: an inequality between two worked-out rationals, checked by
computing it. Use as `ratLe _ _ (by decide +kernel)`. -/
theorem ratLe (a b : Rat) (h : decide (a ≤ b) = true) : @LE.le ratScalars.S _ a b :=
  (of_decide_eq_true h : @LE.le Rat _ a b)

/-- A whole number as a rational: what `ofInt` is on a sheet whose numbers are the rationals. Stating a goal's
large constants with it (`show … ratOfInt (10^8) …`) keeps Lean's arithmetic on `Rat`. -/
def ratOfInt (n : Int) : Rat := @ofInt ratScalars n

/-- The same for "not equal" (a divisor that isn't zero): `ratNe _ _ (by decide +kernel)`. -/
theorem ratNe (a b : Rat) (h : decide (a = b) = false) : @Ne ratScalars.S a b :=
  (of_decide_eq_false h : ¬ @Eq Rat a b)

/-- The same for an equation, such as an exact root `y ^ n = x`: `ratEq _ _ (by decide +kernel)`. -/
theorem ratEq (a b : Rat) (h : decide (a = b) = true) : @Eq ratScalars.S a b :=
  (of_decide_eq_true h : @Eq Rat a b)

/-- A number derived for one target: the formula, and a Lean proof that, for input values within two standard
deviations of the declared ones, it has a value inside the measured window. -/
structure Derived (sc : Scalars) (inputs : List Input) where
  /-- The target id. -/
  key : String
  formula : Formula
  /-- One line on where the formula comes from in the theory. -/
  note : String := ""
  proof : ∃ env, InputsWithin sc inputs env ∧ ∃ x : sc.S, Formula.Eval env formula x ∧ InRange key x

/-- The usual case: the formula lands in the window at the declared values themselves. -/
theorem Derived.atDeclared {sc : Scalars} {inputs : List Input} {key : String} {formula : Formula}
    (h : ∃ x : sc.S, Formula.Eval (inputEnv sc inputs) formula x ∧ InRange key x) :
    ∃ env, InputsWithin sc inputs env ∧ ∃ x : sc.S, Formula.Eval env formula x ∧ InRange key x :=
  ⟨_, within_declared sc inputs, h⟩

end RealityCheck
