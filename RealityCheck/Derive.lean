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

/-- Names are compared by deciding whether they are equal. (Lean would otherwise find `==` on strings through their
alphabetical order, whose facts core Lean proves with the axiom of choice.) -/
instance (priority := high) : BEq String := instBEqOfDecidableEq

/-- Every target id. -/
def TId.all : List TId :=
  [.M1, .M2, .M3, .M4, .M5, .M6, .M7, .M8, .M9, .M10, .M11, .M12, .M13, .M14, .M15, .M16, .M17, .M18, .M19, .M20, .M21, .M22, .M23, .M24, .M25, .M26, .M27, .M28, .M29, .F1, .F2, .F3, .F4, .F5, .F6, .F7, .F8, .F9, .G1, .G2, .G3, .G4, .G5, .G6, .G7, .G8, .G9, .G10, .G11, .G12, .G13, .G14, .G15, .G16, .G17, .G18, .G19, .G20, .G21, .G22, .G23, .G24, .G25, .G26, .G27, .G28, .G29, .G30, .G31, .G32, .L1, .L2, .L3, .L4, .L5, .L6, .L7, .L8, .Q1, .Q2, .Q3, .Q4, .Q5, .Q6, .Q7, .Q8, .Q9, .Q10, .Q11, .Q12, .Q13, .Q14, .Q15, .Q16, .Q17, .Q18, .Q19, .Q20, .Q21, .Q22, .T1, .T2, .T3, .T4, .T5, .T6, .C1, .C2, .C3, .C4, .K1, .K2, .K3, .K4, .K5, .K6, .K7, .K8, .K9, .K10, .N1, .N2, .N3, .N4, .N5, .N6]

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
  deriving Repr, Inhabited, DecidableEq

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

/-- `Eval env f x`: the formula `f` has the value `x` when each input has the value `env` gives it. A quotient is the
value `z` with `z·y = x`, for a divisor `y` apart from zero (`Eval.over` gives it as `x / y` where the numbers can
divide), and a square root is the value `y ≥ 0` with `y·y = x` (an n-th root, with `yⁿ = x`),
where the theory's numbers have one. An input `env` doesn't know has no value. -/
inductive Eval (env : String → Option sc.S) : Formula → sc.S → Prop
  | input {n x} : env n = some x → Eval env (.input n) x
  | nat {n} : Eval env (.nat n) (ofInt (Int.ofNat n))
  | add {a b x y} : Eval env a x → Eval env b y → Eval env (.add a b) (x + y)
  | sub {a b x y} : Eval env a x → Eval env b y → Eval env (.sub a b) (x - y)
  | mul {a b x y} : Eval env a x → Eval env b y → Eval env (.mul a b) (x * y)
  | div {a b x y z} : Eval env a x → Eval env b y → Apart y 0 → z * y = x → Eval env (.div a b) z
  | neg {a x} : Eval env a x → Eval env (.neg a) (-x)
  | pow {a x n} : Eval env a x → Eval env (.pow a n) (npow x n)
  | sqrt {a x y} : Eval env a x → 0 ≤ y → y * y = x → Eval env (.sqrt a) y
  | root {a x y n} : Eval env a x → 0 ≤ y → npow y n = x → Eval env (.root a n) y

open Constructive in
/-- A quotient where the numbers can divide: over an ordered field with a decided order, `x / y` for `y ≠ 0`. -/
theorem Eval.over {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [Lean.Grind.OrderedRing α] [DecidableLE α] {env : String → Option ({ S := α } : Scalars).S} {a b : Formula} {x y : α}
    (ha : Eval env a x) (hb : Eval env b y) (h : y ≠ 0) : Eval (sc := { S := α }) env (.div a b) (x / y) :=
  .div ha hb (apart_iff_ne.mpr h) (OrderedFieldFacts.div_mul_cancel h)

end Formula

/-- A whole number divided by a counting number, in the theory's numbers (0 if the counting number is 0). -/
def ofRatio (sc : Scalars) (n : Int) : Nat → sc.S
  | 0 => 0
  | d + 1 => ofInt n * ConstructiveOrderedField.recip _ (ConstructiveOrderedField.natCast_pos d)

/-- The value of a declared input in the theory's numbers. -/
def Input.value (sc : Scalars) (i : Input) : sc.S := ofRatio sc i.num i.den

/-- The values of the declared inputs, by name (the first with that name). -/
def inputEnv (sc : Scalars) (inputs : List Input) (n : String) : Option sc.S :=
  (inputs.find? (fun i => i.name == n)).map (Input.value sc)

/-- One standard deviation of a declared input, in the theory's numbers. -/
def Input.sigma (sc : Scalars) (i : Input) : sc.S := ofRatio sc (Int.ofNat i.sigmaNum) i.den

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

/-! ### Facts about particular fractions, checked by computing them

For a sheet whose numbers are the fractions (`fractionScalars`): `fracLe _ _ (by decide +kernel)`, and the same for
<, ≠ and =. The kernel computes both sides, and no choice is used. The `rat` versions are for a sheet on core Lean's
`Rat` (`ratScalars`), where choice comes in with `Rat` itself. -/

instance : DecidableLE fractionScalars.S := inferInstanceAs (DecidableLE Fraction)
instance : DecidableLE ratScalars.S := inferInstanceAs (DecidableLE Rat)

/-- A whole number as a fraction: what `ofInt` is on a sheet whose numbers are the fractions. Stating a goal's large
constants with it (`show … fracOfInt (10^8) …`) keeps Lean's arithmetic on `Fraction`. -/
def fracOfInt (n : Int) : Fraction := @ofInt fractionScalars n

theorem fracLe (a b : Fraction) (h : decide (a ≤ b) = true) : @LE.le fractionScalars.S _ a b :=
  (of_decide_eq_true h : @LE.le Fraction _ a b)

theorem fracLt (a b : Fraction) (h : decide (a < b) = true) : @LT.lt fractionScalars.S _ a b :=
  (of_decide_eq_true h : @LT.lt Fraction _ a b)

theorem fracNe (a b : Fraction) (h : decide (a = b) = false) : @Ne fractionScalars.S a b :=
  (of_decide_eq_false h : ¬ @Eq Fraction a b)

theorem fracEq (a b : Fraction) (h : decide (a = b) = true) : @Eq fractionScalars.S a b :=
  (of_decide_eq_true h : @Eq Fraction a b)

theorem ratLe (a b : Rat) (h : decide (a ≤ b) = true) : @LE.le ratScalars.S _ a b :=
  (of_decide_eq_true h : @LE.le Rat _ a b)

/-- A whole number as a core rational: what `ofInt` is on a sheet whose numbers are `Rat`. -/
def ratOfInt (n : Int) : Rat := @ofInt ratScalars n

theorem ratNe (a b : Rat) (h : decide (a = b) = false) : @Ne ratScalars.S a b :=
  (of_decide_eq_false h : ¬ @Eq Rat a b)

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

/-! ### Putting sheets together

A sheet built from two others (a theory and the theory it builds on, or two theories side by side) declares both
lists of inputs. A number one of them derived carries over unchanged, as long as every input it declared means
the same in the longer list. -/

/-- A formula's value doesn't change when the environment gives the same values to more names. -/
theorem Formula.Eval.mono {sc : Scalars} {env env' : String → Option sc.S}
    (h : ∀ n v, env n = some v → env' n = some v) {f : Formula} {x : sc.S} (e : Formula.Eval env f x) :
    Formula.Eval env' f x := by
  induction e with
  | input hn => exact .input (h _ _ hn)
  | nat => exact .nat
  | add _ _ ha hb => exact .add ha hb
  | sub _ _ ha hb => exact .sub ha hb
  | mul _ _ ha hb => exact .mul ha hb
  | div _ _ hy hz ha hb => exact .div ha hb hy hz
  | neg _ ha => exact .neg ha
  | pow _ ha => exact .pow ha
  | sqrt _ hy hyy ha => exact .sqrt ha hy hyy
  | root _ hy hyy ha => exact .root ha hy hyy

/-- Every input of `small` is found in `big` as itself: the check that lets a derived number carry over. -/
def Agrees (small big : List Input) : Bool :=
  small.all fun i => big.find? (fun j => j.name == i.name) == small.find? (fun j => j.name == i.name)

/-- A number derived from `small`'s inputs is derived from `big`'s, when `big` finds every input of `small` as
itself (check with `by decide`). The values used for `small`'s names stay; every other name of `big` takes its
declared value. -/
theorem Derived.widen {sc : Scalars} {small big : List Input} {key : String} {f : Formula}
    (hag : Agrees small big = true)
    (d : ∃ env, InputsWithin sc small env ∧ ∃ x : sc.S, Formula.Eval env f x ∧ InRange key x) :
    ∃ env, InputsWithin sc big env ∧ ∃ x : sc.S, Formula.Eval env f x ∧ InRange key x := by
  obtain ⟨env, hw, x, he, hr⟩ := d
  have key_eq : ∀ n i, small.find? (fun j => j.name == n) = some i →
      big.find? (fun j => j.name == n) = some i := by
    intro n i hi
    have hp := List.find?_some hi
    have hmem := List.mem_of_find?_eq_some hi
    have hn : i.name = n := of_decide_eq_true hp
    have := (List.all_eq_true.mp hag) i hmem
    subst hn
    simpa [hi] using this
  let env' : String → Option sc.S := fun n =>
    match small.find? (fun j => j.name == n) with
    | some _ => env n
    | none => inputEnv sc big n
  refine ⟨env', ?_, x, he.mono ?_, hr⟩
  · intro n
    cases hs : small.find? (fun j => j.name == n) with
    | some i =>
      have hb := key_eq n i hs
      have hwn := hw n
      rw [hs] at hwn
      rw [hb]
      simp only [env', hs]
      exact hwn
    | none =>
      have := within_declared sc big n
      simp only [env', hs]
      exact this
  · intro n v hv
    have hwn := hw n
    cases hs : small.find? (fun j => j.name == n) with
    | some i => simp only [env', hs]; exact hv
    | none => rw [hs] at hwn; rw [hwn] at hv; exact absurd hv (by simp)

end RealityCheck
