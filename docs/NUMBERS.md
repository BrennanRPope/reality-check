# The numbers a theory may use

One interface covers every number system a theory may bring: the library's fractions, Mathlib's reals, and real numbers
built without the axiom of choice (constructive reals). This page says what it asks for, why its goals are worded the way
they are, and what each reworded goal said before.

## Why the interface is shaped this way

A constructive real is a recipe: a run of fractions that settles down, so that any wanted number of decimals can be worked
out. From a recipe you can always learn that a number is *above* zero, by working out enough decimals. You can't always
learn that it *is* zero: 0.000… may go on, or a digit may turn up later. So three habits that are harmless on fractions ask
for something no recipe can give:

1. **"Is it zero, or not?"** A goal that asks for *x ≠ 0* as a bare denial gives nothing to work with. The constructive
   form is *apart*: x < 0 or 0 < x, with the gap in hand.
2. **Dividing by a number that hasn't been shown to be apart from zero.** The library's fractions read 1/0 as 0; no recipe
   can do that, because it would have to decide first.
3. **A piece that blows up somewhere, asked for everywhere.** Newton's pull 1/r² had to be handed over for every r,
   zero included. A function on constructive reals can't be completed at the one point where it blows up.

## What the interface asks for

`ConstructiveOrderedField` ([RealityCheck/Numbers.lean](../RealityCheck/Numbers.lean)): a commutative ring with an order in which

- if a < b, then every c is above a or below b;
- a ≤ b means "not b < a", and a ≤ b with b ≤ a makes them equal;
- sums and products of positive numbers behave as usual;
- every number **shown to be above zero** has a reciprocal.

Any ordered field whose order can be decided is one automatically (`ConstructiveOrderedField.ofOrderedField`), so fractions
and Mathlib's reals need nothing new. [RealityCheck/ConstructiveReal.lean](../RealityCheck/ConstructiveReal.lean) is a
second instance, built without choice: `constructiveRealScalars`. There is one set of goals, not one for each kind of number.

The goals use two words for it: `Apart a b` (a < b or b < a) and `NearPart n x y tol` (n times the difference is at most
tol: a window of tol/n, without dividing). A piece that blows up takes the proof that its argument is above zero: `pull`,
`coulomb`, `ampere`, `strongCoupling`, `stretch`, `occupancyT`, and `after`, the state after an outcome that can occur.

"Not equal" stays where a goal tells a theory's own things apart (bodies, particle kinds, states, histories). Those have no
order to be apart in.

## The same physics

**Each reworded goal says what it said before**, for every number system that could meet it before.
[RealityCheck/Agreement.lean](../RealityCheck/Agreement.lean) proves it goal by goal (`Agreement.M1_iff` and so on), without
choice, over any ordered field whose order can be decided: the new wording holds exactly when the old one does. (F3 has no
line there: its only change is that the coupling is handed the proofs that its arguments are above zero.) No window moved.

| Goal | What changed |
|---|---|
| M1 | the survival bound is multiplied through by the lifetime instead of dividing the time by it |
| M2 | "within a twentieth of the chance" is said as "twenty times the difference is at most the chance" |
| M4 | "within a part in 10²¹ of e" is said multiplied out; "is charged" is "charge apart from zero" |
| M7 | some observable reads two states *apart*, instead of *not equal* |
| M8 | the two mass windows are said multiplied out; "charged" is "charge apart from zero" |
| M9 | the coupling windows are said multiplied out; the three masses are pairwise apart |
| M10 | "charged" is "charge apart from zero" |
| F1 | the two forces are asked only at distances above zero; the three windows are said multiplied out |
| F2 | the left and right couplings are apart |
| F3 | the strong coupling is asked only at energies above zero |
| F4 | "charged" is "charge apart from zero" |
| F5 | the 16% window is said multiplied out; "charged" is "charge apart from zero" |
| G1 | something falls: an acceleration apart from zero (bodies are still told apart by "not the same body") |
| G2 | the pull is asked only at distances above zero; the 1% window is said multiplied out |
| G5 | the window is multiplied through by 10⁶·c²; instead of "d is one difference or the other", d is any size at least as big as both |
| L5 | the window is said multiplied out |
| Q1 | the state after an outcome is asked for only when the outcome can occur |
| Q3 | the window is said multiplied out |
| Q6 | the state after an outcome is asked for only when the outcome can occur |
| Q7 | the window is said multiplied out |
| C1 | energies are apart, instead of not equal |
| C2 | momenta are apart, instead of not equal |
| C3 | angular momenta are apart, instead of not equal |
| C4 | "charged" is "charge apart from zero" |
| K1 | the slowing of a past event is asked only when the universe had a size above zero; 22/10 and 2/100 are multiplied out |
| K3 | photons per mode are asked only at temperatures and frequencies above zero; the rule for 1 + 1/n is multiplied out; temperatures are apart |
| K5 | the 10% window is said multiplied out |
| K6 | the window is multiplied through by 10⁴·c² |

## Changing a sheet

- **`Scalars` is built from `ring`, `le`, `lt` and `order`.** `{ S := MyNumbers }` works as before when `MyNumbers` is an
  ordered field with `[DecidableLE MyNumbers]`; without that instance, add it.
- **Pieces that blow up take one more argument**, the proof: `pull := fun m₁ m₂ r _ => …`, `coulomb` and `ampere` likewise,
  `strongCoupling := fun μ _ => …`, `stretch := fun t _ => …`, `occupancyT := fun T ν _ _ => …`,
  `after := fun o r s _ => …`.
- **To keep a proof of the old wording**, start it with `refine (Agreement.G2_iff (α := Fraction) kit).mpr ?_`.
- **In a derived number**, a quotient's step is `.over ha hb h` for x / y with y ≠ 0; `.div` now asks for the quotient's
  value and the proof that the bottom is apart from zero.

## Before and after, word for word

**M1**

```diff
-    ∀ t, 0 ≤ t → 1 - t / (ofInt (9 * 10^29) * cs.year) ≤ q.survival p t
+    ∀ t, 0 ≤ t → ofInt (9 * 10^29) * cs.year * (1 - q.survival p t) ≤ t
```

**M2**

```diff
-    ∀ n : Nat, n ≤ 40 → Near (q.survival k (ofInt (n + 1) * τ)) (q.survival k τ * q.survival k (ofInt n * τ))
-      (q.survival k τ * q.survival k (ofInt n * τ) / 20)
+    ∀ n : Nat, n ≤ 40 → NearPart 20 (q.survival k (ofInt (n + 1) * τ)) (q.survival k τ * q.survival k (ofInt n * τ))
+      (q.survival k τ * q.survival k (ofInt n * τ))
```

**M4**

```diff
-  ∃ e : sc.S, 0 < e ∧ (∀ k, q.free k → ∃ n : Int, Near (q.charge k) (ofInt n * e) (e / ofInt (10^21))) ∧
-    ∃ k, q.free k ∧ q.charge k ≠ 0
+  ∃ e : sc.S, 0 < e ∧ (∀ k, q.free k → ∃ n : Int, NearPart (10^21) (q.charge k) (ofInt n * e) e) ∧
+    ∃ k, q.free k ∧ Apart (q.charge k) 0
```

**M7**

```diff
-  ∃ o p p', q.expect o p ≠ q.expect o p'
+  ∃ o p p', Apart (q.expect o p) (q.expect o p')
```

**M8**

```diff
-  (∀ k, q.free k → Near (q.mass (q.anti k)) (q.mass k) (q.mass k / ofInt (10^8))) ∧
-  (∀ k, q.free k → q.baryon k ≠ 0 → q.charge k ≠ 0 →
-    Near (q.mass (q.anti k)) (q.mass k) (32 * q.mass k / ofInt (10^12))) ∧
+  (∀ k, q.free k → NearPart (10^8) (q.mass (q.anti k)) (q.mass k) (q.mass k)) ∧
+  (∀ k, q.free k → q.baryon k ≠ 0 → Apart (q.charge k) 0 →
+    NearPart (10^12) (q.mass (q.anti k)) (q.mass k) (32 * q.mass k)) ∧
-  ∃ k, q.charge k ≠ 0 ∧ 0 < q.mass k ∧ q.becomes [k, q.anti k] [q.photon, q.photon]
+  ∃ k, Apart (q.charge k) 0 ∧ 0 < q.mass k ∧ q.becomes [k, q.anti k] [q.photon, q.photon]
```

**M9**

```diff
-    q.charge e ≠ 0 ∧ q.charge μ = q.charge e ∧ q.charge τ = q.charge e ∧
+    Apart (q.charge e) 0 ∧ q.charge μ = q.charge e ∧ q.charge τ = q.charge e ∧
-    Near (q.weakL μ) (q.weakL e) (13 * q.weakL e / 1000) ∧ Near (q.weakL τ) (q.weakL e) (13 * q.weakL e / 1000) ∧
-    q.mass e ≠ q.mass μ ∧ q.mass μ ≠ q.mass τ ∧ q.mass e ≠ q.mass τ ∧
+    NearPart 1000 (q.weakL μ) (q.weakL e) (13 * q.weakL e) ∧ NearPart 1000 (q.weakL τ) (q.weakL e) (13 * q.weakL e) ∧
+    Apart (q.mass e) (q.mass μ) ∧ Apart (q.mass μ) (q.mass τ) ∧ Apart (q.mass e) (q.mass τ) ∧
```

**M10**

```diff
-  ∃ e, q.free e ∧ q.charge e ≠ 0 ∧ ∀ k, q.free k → ∃ n : Int, q.charge k = ofInt n * q.charge e
+  ∃ e, q.free e ∧ Apart (q.charge e) 0 ∧ ∀ k, q.free k → ∃ n : Int, q.charge k = ofInt n * q.charge e
```

**F1**

```diff
-    (∀ q₁ q₂ r, q₁ * q₁ ≤ Q * Q → q₂ * q₂ ≤ Q * Q → R₁ ≤ r → r ≤ R₂ →
-      Near (q.coulomb q₁ q₂ r * (r * r)) (ke * q₁ * q₂) (3 * ke * (q₁ * q₁ + q₂ * q₂) / ofInt (10^15))) ∧
-    (∀ i₁ i₂ r, R₁ ≤ r → r ≤ R₂ → q.ampere i₁ i₂ r * r = 2 * km * i₁ * i₂) ∧
+    (∀ q₁ q₂ r hr, q₁ * q₁ ≤ Q * Q → q₂ * q₂ ≤ Q * Q → R₁ ≤ r → r ≤ R₂ →
+      NearPart (10^15) (q.coulomb q₁ q₂ r hr * (r * r)) (ke * q₁ * q₂) (3 * ke * (q₁ * q₁ + q₂ * q₂))) ∧
+    (∀ i₁ i₂ r hr, R₁ ≤ r → r ≤ R₂ → q.ampere i₁ i₂ r hr * r = 2 * km * i₁ * i₂) ∧
-    ∀ w, Near (q.waveSpeed w * q.waveSpeed w * km) ke (ke / ofInt (10^4)) ∧
-      Near (q.waveSpeed w) cs.c (cs.c / ofInt (10^8))
+    ∀ w, NearPart (10^4) (q.waveSpeed w * q.waveSpeed w * km) ke ke ∧ NearPart (10^8) (q.waveSpeed w) cs.c cs.c
```

**F2**

```diff
-  ∃ k, 0 < q.mass k ∧ q.weakL k ≠ q.weakR k
+  ∃ k, 0 < q.mass k ∧ Apart (q.weakL k) (q.weakR k)
```

**F3**

```diff
-  ∃ μ₀ : sc.S, 0 < μ₀ ∧ (∀ μ, μ₀ ≤ μ → μ ≤ 1000 * μ₀ → 0 < q.strongCoupling μ) ∧
-    (∀ μ ν, μ₀ ≤ μ → μ < ν → ν ≤ 1000 * μ₀ → q.strongCoupling ν < q.strongCoupling μ) ∧
-    2 * q.strongCoupling (51 * μ₀) ≤ q.strongCoupling μ₀
+  ∃ (μ₀ : sc.S) (h₀ : 0 < μ₀) (h₁ : 0 < 51 * μ₀),
+    (∀ μ hμ, μ₀ ≤ μ → μ ≤ 1000 * μ₀ → 0 < q.strongCoupling μ hμ) ∧
+    (∀ μ ν hμ hν, μ₀ ≤ μ → μ < ν → ν ≤ 1000 * μ₀ → q.strongCoupling ν hν < q.strongCoupling μ hμ) ∧
+    2 * q.strongCoupling (51 * μ₀) h₁ ≤ q.strongCoupling μ₀ h₀
```

**F4**

```diff
-  ∃ w z, q.spin2 w = 2 ∧ q.spin2 z = 2 ∧ q.charge w ≠ 0 ∧ q.charge z = 0 ∧ 0 < q.mass w ∧ q.mass w < q.mass z
+  ∃ w z, q.spin2 w = 2 ∧ q.spin2 z = 2 ∧ Apart (q.charge w) 0 ∧ q.charge z = 0 ∧ 0 < q.mass w ∧ q.mass w < q.mass z
```

**F5**

```diff
-    (∀ k, ¬ q.composite k → q.charge k ≠ 0 → q.spin2 k = 1 →
-      Near (q.yukawa k * v) (q.mass k) (16 * q.mass k / 100)) ∧
-    ∃ w, q.carrier w ∧ q.charge w ≠ 0 ∧ 2 * q.mass w = q.weakStrength * v
+    (∀ k, ¬ q.composite k → Apart (q.charge k) 0 → q.spin2 k = 1 →
+      NearPart 100 (q.yukawa k * v) (q.mass k) (16 * q.mass k)) ∧
+    ∃ w, q.carrier w ∧ Apart (q.charge w) 0 ∧ 2 * q.mass w = q.weakStrength * v
```

**G1**

```diff
-  (∃ b₁ b₂ : g.Body, b₁ ≠ b₂) ∧ (∃ b s, g.accel b s ≠ 0) ∧
+  (∃ b₁ b₂ : g.Body, b₁ ≠ b₂) ∧ (∃ b s, Apart (g.accel b s) 0) ∧
```

**G2**

```diff
-    ∀ m₁ m₂ r, R₁ ≤ r → r ≤ R₂ → A₁ * r * r ≤ m₁ → m₁ ≤ A₂ * r * r → A₁ * r * r ≤ m₂ → m₂ ≤ A₂ * r * r →
-      Near (g.pull m₁ m₂ r * (r * r)) (G * m₁ * m₂) (G * m₁ * m₂ / 100)
+    ∀ m₁ m₂ r hr, R₁ ≤ r → r ≤ R₂ → A₁ * r * r ≤ m₁ → m₁ ≤ A₂ * r * r → A₁ * r * r ≤ m₂ → m₂ ≤ A₂ * r * r →
+      NearPart 100 (g.pull m₁ m₂ r hr * (r * r)) (G * m₁ * m₂) (G * m₁ * m₂)
```

**G5**

```diff
-  (∀ ε, 0 < ε → ∃ p, g.potential p ≠ 0 ∧ -ε ≤ g.potential p ∧ g.potential p ≤ ε) ∧
-  ∃ K : sc.S, ∀ p p' d, (d = g.potential p - g.potential p' ∨ d = g.potential p' - g.potential p) → 0 ≤ d →
-    Near (g.clockRate p - g.clockRate p') ((g.potential p - g.potential p') / (cs.c * cs.c))
-      (52 * d / (ofInt (10^6) * (cs.c * cs.c)) +
-        K * (g.potential p * g.potential p + g.potential p' * g.potential p') / (cs.c * cs.c * cs.c * cs.c))
+  (∀ ε, 0 < ε → ∃ p, Apart (g.potential p) 0 ∧ -ε ≤ g.potential p ∧ g.potential p ≤ ε) ∧
+  ∃ K : sc.S, ∀ p p' d, g.potential p - g.potential p' ≤ d → g.potential p' - g.potential p ≤ d →
+    NearPart (10^6) ((g.clockRate p - g.clockRate p') * (cs.c * cs.c)) (g.potential p - g.potential p')
+      (52 * d + K * (g.potential p * g.potential p + g.potential p' * g.potential p'))
```

**L5**

```diff
-    Near (k.clockRate v * k.clockRate v * (cs.c * cs.c)) (cs.c * cs.c - k.speedSq v)
-      (5 * (cs.c * cs.c) / ofInt (10^9))) ∧
+    NearPart (10^9) (k.clockRate v * k.clockRate v * (cs.c * cs.c)) (cs.c * cs.c - k.speedSq v)
+      (5 * (cs.c * cs.c))) ∧
```

**Q1**

```diff
-  ∃ o o' r r' s, 0 < q.prob o r s ∧ q.prob o r (q.after o r s) = 1 ∧
-    0 < q.prob o' r' (q.after o r s) ∧ q.prob o r (q.after o' r' (q.after o r s)) < 1
+  ∃ o o' r r' s h h', 0 < q.prob o r s ∧ q.prob o r (q.after o r s h) = 1 ∧
+    0 < q.prob o' r' (q.after o r s h) ∧ q.prob o r (q.after o' r' (q.after o r s h) h') < 1
```

**Q3**

```diff
-    Near (q.third o r a b c) 0 (36 * (x + y + z) / 10000)) ∧
+    NearPart 10000 (q.third o r a b c) 0 (36 * (x + y + z))) ∧
```

**Q6**

```diff
-  (∃ o r s, 0 < q.prob o r s ∧ q.prob o r s < 1) ∧ ∀ o r s, q.prob o r s ≠ 0 → q.prob o r (q.after o r s) = 1
+  (∃ o r s, 0 < q.prob o r s ∧ q.prob o r s < 1) ∧
+  ∀ o r s h, q.prob o r (q.after o r s h) = 1
```

**Q7**

```diff
-    Near ((q.hydrogenLevel n - q.hydrogenLevel 0) * ofInt (3 * ((n + 1) * (n + 1))))
+    NearPart 500000 ((q.hydrogenLevel n - q.hydrogenLevel 0) * ofInt (3 * ((n + 1) * (n + 1))))
-      ((q.hydrogenLevel 1 - q.hydrogenLevel 0) * ofInt (4 * ((n + 1) * (n + 1) - 1)) / 500000)
+      ((q.hydrogenLevel 1 - q.hydrogenLevel 0) * ofInt (4 * ((n + 1) * (n + 1) - 1)))
```

**C1**

```diff
-  (∀ t x, k.energy (k.evolve t x) = k.energy x) ∧ (∃ x y, k.energy x ≠ k.energy y) ∧
+  (∀ t x, k.energy (k.evolve t x) = k.energy x) ∧ (∃ x y, Apart (k.energy x) (k.energy y)) ∧
-    k.energyOf (k.part 0 (k.evolve t x)) ≠ k.energyOf (k.part 0 x)
+    Apart (k.energyOf (k.part 0 (k.evolve t x))) (k.energyOf (k.part 0 x))
```

**C2**

```diff
-  (∀ t x i, k.momentum (k.evolve t x) i = k.momentum x i) ∧ (∃ x y i, k.momentum x i ≠ k.momentum y i) ∧
-  ∃ t x i, k.momentumOf (k.part 0 (k.evolve t x)) i ≠ k.momentumOf (k.part 0 x) i
+  (∀ t x i, k.momentum (k.evolve t x) i = k.momentum x i) ∧ (∃ x y i, Apart (k.momentum x i) (k.momentum y i)) ∧
+  ∃ t x i, Apart (k.momentumOf (k.part 0 (k.evolve t x)) i) (k.momentumOf (k.part 0 x) i)
```

**C3**

```diff
-  (∀ t x i, k.angMom (k.evolve t x) i = k.angMom x i) ∧ (∃ x y i, k.angMom x i ≠ k.angMom y i) ∧
-  ∃ t x i, k.angMomOf (k.part 0 (k.evolve t x)) i ≠ k.angMomOf (k.part 0 x) i
+  (∀ t x i, k.angMom (k.evolve t x) i = k.angMom x i) ∧ (∃ x y i, Apart (k.angMom x i) (k.angMom y i)) ∧
+  ∃ t x i, Apart (k.angMomOf (k.part 0 (k.evolve t x)) i) (k.angMomOf (k.part 0 x) i)
```

**C4**

```diff
-  (∃ a b, q.becomes a b ∧ a ≠ b ∧ ∃ k, k ∈ a ∧ q.charge k ≠ 0) ∧
-  ∃ k, q.free k ∧ q.charge k ≠ 0 ∧ q.decays k = []
+  (∃ a b, q.becomes a b ∧ a ≠ b ∧ ∃ k, k ∈ a ∧ Apart (q.charge k) 0) ∧
+  ∃ k, q.free k ∧ Apart (q.charge k) 0 ∧ q.decays k = []
```

**K1**

```diff
-  ∀ t, t ≤ u.now → 0 < u.scale t → u.scale u.now ≤ 22 * u.scale t / 10 →
-    Near (u.stretch t * u.scale t) (u.scale u.now) (2 * u.scale u.now / 100)
+  ∀ t h, t ≤ u.now → 10 * u.scale u.now ≤ 22 * u.scale t →
+    NearPart 100 (u.stretch t h * u.scale t) (u.scale u.now) (2 * u.scale u.now)
```

**K3**

```diff
-  (∀ T ν, 0 < T → 0 < ν → 0 < u.occupancyT T ν) ∧
-  (∀ T ν ν', 0 < T → 0 < ν → ν ≤ ν' → u.occupancyT T ν' ≤ u.occupancyT T ν) ∧
-  (∀ T, 0 < T → ∃ ν₀, 0 < ν₀ ∧ ∀ ν, 0 < ν →
-    1 + 1 / u.occupancyT T (ν + ν₀) = (1 + 1 / u.occupancyT T ν₀) * (1 + 1 / u.occupancyT T ν)) ∧
-  (∀ l T ν, 0 < l → 0 < T → 0 < ν → u.occupancyT (l * T) (l * ν) = u.occupancyT T ν) ∧
-  (∀ d d', 0 < u.afterglowTemp d ∧ Near (u.afterglowTemp d) (u.afterglowTemp d') (u.afterglowTemp d / 1000)) ∧
-  ∃ d d', u.afterglowTemp d ≠ u.afterglowTemp d'
+  (∀ T ν hT hν, 0 < u.occupancyT T ν hT hν) ∧
+  (∀ T ν ν' hT hν hν', ν ≤ ν' → u.occupancyT T ν' hT hν' ≤ u.occupancyT T ν hT hν) ∧
+  (∀ T hT, ∃ ν₀ h₀, ∀ ν hν h,
+    u.occupancyT T ν₀ hT h₀ * u.occupancyT T ν hT hν * (u.occupancyT T (ν + ν₀) hT h + 1) =
+      u.occupancyT T (ν + ν₀) hT h * (u.occupancyT T ν₀ hT h₀ + 1) * (u.occupancyT T ν hT hν + 1)) ∧
+  (∀ l T ν hT hν hT' hν', 0 < l → u.occupancyT (l * T) (l * ν) hT' hν' = u.occupancyT T ν hT hν) ∧
+  (∀ d d', 0 < u.afterglowTemp d ∧ NearPart 1000 (u.afterglowTemp d) (u.afterglowTemp d') (u.afterglowTemp d)) ∧
+  ∃ d d', Apart (u.afterglowTemp d) (u.afterglowTemp d')
```

**K5**

```diff
-    Near (u.contrast t * u.scale u.matterStart) (u.contrast u.matterStart * u.scale t)
-      (u.contrast u.matterStart * u.scale t / 10)
+    NearPart 10 (u.contrast t * u.scale u.matterStart) (u.contrast u.matterStart * u.scale t)
+      (u.contrast u.matterStart * u.scale t)
```

**K6**

```diff
-    Near (u.angleExcess L) 0 (44 * (H * L) * (H * L) / (10000 * cs.c * cs.c))
+    NearPart 10000 (u.angleExcess L * (cs.c * cs.c)) 0 (44 * (H * L) * (H * L))
```
