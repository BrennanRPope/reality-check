# The target audit (December 2026)

Every one of the 60 targets was investigated: five reviewers took one family each, and a sixth cross-checked them
and re-opened the sources. This page is the summary. The full notes are in [docs/audit/](audit/README.md), and
[CHANGELOG.md](../CHANGELOG.md) says what happened to each target.

## The three questions

1. **Is it a real, settled observation?** Who measured it, what the number is, and whether it was read off the
   experiment or passed through another theory's model on the way.
2. **Does the Lean goal say what was observed, no more and no less?** An exact statement where only a tolerance
   was measured is too strong. A statement a model with nothing in it can pass is too weak.
3. **Could the established theory that explains it meet the goal once formalized?** If the theory that is known
   to explain a result could not pass the goal, the goal is wrong, not the theory.

## What came of it

| | Count | Which |
|---|---|---|
| Kept (statement unchanged, or only a tolerance, tie, window or source updated) | 17 | M5, M6, M12, G4, G5, G8, Q5, Q8, Q9, C1, C2, C3, K4, N1, N2, N3, N4 |
| Restated | 39 | every other live target |
| Merged (the id stays listed and no longer counts) | 4 | M3 into M7, L6 into L3, Q4 into Q5, T1 into T2 |
| Retired outright | 0 | |
| **Targets that count after the audit** | **56** | |
| Added on the owner's word, Dec 5, 2026 ("Add all six") | 6 | G10 (split from G6), N6 (split from F5), L7, G11, Q10, Q11 |
| **Targets that count now** | **62** | |

The main findings:

- **Three targets asked for something the explaining theory denies**: exact exponential decay (M2), an unbounded
  energy to separate quarks (M10), and entropy that never falls at any step (T2). Each now asks for what was
  measured.
- **Several asked for more than the data give**: all charges (F1), all energies (F3), every mass (G2). Each is now
  a band or a window.
- **Two could not both be met by one honest Standard Model** (M9 and F2). A kind is now a whole particle, with its
  left-handed and right-handed weak strengths handed over.
- **Numbers could never be scored**: a predicted number was capped at "Adapted", because the check could not tell
  a derived number from one written in. A number is now met by a formula in declared measured inputs, proved in
  Lean to land in the measured window, with the target's own measurement barred as an input.
- **The pieces of a kit were not tied to each other.** The goals now tie them (the clock rate to the boosts, the
  Hubble law to the scale factor, coarse entropy to the same evolution T4 asks to be undoable, and so on), so a
  piece written to pass one goal has to agree with the others.

## How a goal is written now

Three forms, one per target: a **structure** goal (an exact statement about the theory's pieces), a **window**
goal (a measured tolerance or bound inside the statement) and a **derived number**. Windows are the published
value ± 2 standard deviations, rounded outward; a published bound for one-sided results; and the hull of both
where two routes disagree. A disputed value (the Hubble constant) gets no window.

## What a score says now

A sheet's headline is `Met m of 62 · true but not yet in Lean t · inputs needed k · ruled out r`. (Since Dec 5,
2026 a sheet is graded on the domains it declares, so the headline reads `Met m of N in its own domains`, with the
whole-list figure beside it: [DOMAINS.md](DOMAINS.md).) Only **m** is the
score. "True but not yet in Lean" is for a result the theory is known to give, derived in the literature the answer
names, and not formalized here: it is kept apart from "Ruled out", where the theory gets it wrong. "Input" is a
measured constant a theory takes as given. "Does not apply (refit)" is allowed only where the target's number is
inferred through another theory's model.

## A sanity check on the list

Each established theory should be able to meet the targets in its own domain once formalized. Where a sample
sheet doesn't yet, its page says which case it is.

| Theory | Should meet, in its domain | Meets in Lean today | The gap is |
|---|---|---|---|
| Newton | C1, C2, C3, G1, G2, T4 | C1, C2 | not yet in Lean (C3, G1, G2, T4) |
| Special relativity | L1 to L5; C1, C2 for collisions | L1, L2, L4, L5 | L3 assumes its count of directions; the rest not yet in Lean |
| Quantum mechanics | M2, M5, M7, Q1, Q2, Q3, Q5, Q6, Q7, Q9, T4 | M5, Q2, Q3, Q5, Q6, T4 | not yet in Lean (Q1 needs a second measurement on the sheet's model; Q7 and Q9 need the calculus layer) |
| General relativity | G1 to G6, G8; K1 | G3 | not yet in Lean (differential geometry). G7 can't be met by anyone yet |
| Standard Model | M1, M2, M4, M7, M8, M10, F1 to F5, C4, Q8 given α | none | not yet in Lean (quantum field theory). M12 is a real failure: too little matter excess |
| ΛCDM | K1, K3, K4, K5 | none | not yet in Lean. K2, N5, M12 are inputs; K6 is assumed; G9 is a fitted halo |

No established theory fails a target in its own domain because of how the target is worded. Targets nobody
explains are kept on purpose as open: why three generations (M9), the matter excess (M12), flat rotation curves
(G9), the cosmological constant (K2, N5), why space is flat (K6) and the numbers N1 to N5.

## Still provisional, and still weak

- **Provisional.** M2, F1, G2, G4, G7, L1, Q7, K3 and K5 carry a note saying which tolerance or source has not
  been re-opened. No unconfirmed number sets a window that scores a target. **G7 has no window yet and can't be
  met by anyone**, until the mass and distance of the black hole at our galaxy's centre are confirmed.
- **Weak.** F3, T3, F5, L7, Q5, Q9 and Q10 can be passed with thin pieces, and a derived number's formula is the theory's
  word. The README's "What it can't do yet" says how.

## Proposed, awaiting approval

The owner approved six of the audit's eight proposals on Dec 5, 2026 ("Add all six"), and they are counted
targets now: the two splits (G10 out of G6, N6 out of F5) and four new targets (L7, G11, Q10, Q11).
[CHANGELOG.md](../CHANGELOG.md) says how each is stated.

Two are still proposed, on the audit's advice to hold: M13 and G12. Neither is a target, and no id is taken, until
the owner says yes. They are listed at the end of [TARGETS.md](../TARGETS.md).
