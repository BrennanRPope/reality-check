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
| **Targets that count after those six** | **62** | |
| Added on the owner's word, Dec 6, 2026 ("Add the gaps first") | 7 | M14, F6, G13, G14, Q12, T5, K7: measured results for the gaps the regime grid showed ([REGIMES.md](REGIMES.md)) |
| **Targets that count after those seven** | **69** | |

More were added on Dec 17 and 18, 2026, listed at the end of this page; [TARGETS.md](../TARGETS.md) opens with how many
count now.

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

A sheet's headline is `Met m of 69 · true but not yet in Lean t · inputs needed k · ruled out r`. (Since Dec 5,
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
| Newton | C1, C2, C3, G1, G2, T4 | all six | none |
| Special relativity | L1 to L5; C1, C2 for collisions | L1, L2, L4, L5, C1, C2 | L3 assumes its count of directions |
| Quantum mechanics | M2, M5, M7, Q1, Q2, Q3, Q5, Q6, Q7, Q9, T4; G13, G14, Q12, T5 | M2, M5, M7, Q1, Q2, Q3, Q5, Q6, Q7, Q9, T4; G13, G14, Q12 | T5 needs an integral. Q9 is proved on states that are spin and wave together, with both spreads worked out from the sheet's position and momentum (the goal now requires this). Its rule, in Weyl's form, is proved as the limit of a clock and a shift on a ring of N points, and the bound as the limit of an exact bound on a segment of N points (the plain bound fails at every finite N; spreads may be taken about the segment's own averages, which tend to the wave's). M2 is thin: the constant rate is written in, not derived from a coupled continuum. Outside its domain it also meets C1 to C3, with the forces written in. The model is on the reals, built on an exact rational core, with decay and the spins' evolution proved as limits of finite steps |
| General relativity | G1 to G6, G8; K1 | G3 | not yet in Lean (differential geometry). G7, a derived number since Dec 7, 2026 (the shadow of Sgr A*), is not yet worked out in Lean either |
| Standard Model | M1, M2, M4, M7, M8, M10, F1 to F5, C4, Q8 given α | none | not yet in Lean (quantum field theory). M12 is a real failure: too little matter excess. M14 and F6 are inputs: it holds neutrino mixing and the matter-antimatter difference and predicts the size of neither |
| ΛCDM | K1, K3, K4, K5, K7 | K1, K3, K5, K7 | K4 is not yet in Lean (a nuclear network). K1 and K3 are proved on the reals but thin in places (recession and slowing hold in any expanding universe; the afterglow's unevenness is handed over, not worked out); K5 leaves out the cosmological constant's small correction to the ripple; K7 is a one-step derived number. K2, N5, M12 are inputs; K6 is assumed; G9 is a fitted halo |

No established theory fails a target in its own domain because of how the target is worded. Targets nobody
explains are kept on purpose as open: why three generations (M9), the matter excess (M12), flat rotation curves
(G9), the cosmological constant (K2, N5), why space is flat (K6) and the numbers N1 to N5.

## Still provisional, and still weak

- **Provisional,** among the first 69 (the Dec 17 and 18 additions have their own, marked in
  [TARGETS.md](../TARGETS.md)). M2, F1, G2, L1, K3 and K5, and of the Dec 6 additions T5, carry a note saying which
  tolerance or source has not been re-opened, or what was found when it was. No unconfirmed number sets a window
  that scores a target. On Dec 7, 2026 the sources were re-opened target by target ([CHANGELOG.md](../CHANGELOG.md)):
  G7, G4 and Q12 were confirmed and are no longer provisional. G7 now has a goal (the shadow of the black hole at
  our galaxy's centre, 34 to 63 µas, from its mass and distance given by stellar orbits) and G4's window narrowed to
  the MESSENGER fit's figure. Q7's 1S–3S figure was confirmed, and on the owner's word its tolerance was tightened to 2 parts in 10⁶.
- **Weak.** F3, T3, F5, L7, Q5 and Q10 can be passed with thin pieces (Q9 left this list on Dec 7, 2026, when its
  spreads came to be worked out from the theory's own position and momentum), and a derived number's formula is the theory's
  word (K7 and Q12 are one line of arithmetic each). The README's "What it can't do yet" says how. On Dec 8, 2026,
  after an outside review, the list grew to 19 targets marked **weak** in [TARGETS.md](../TARGETS.md) (M1, M2, M5,
  F1, F3, F5, G1, G2, G5, L7, Q5, Q7, Q10, T3, K1, K2, K3, K5, K6), each with the reason. A proof of a weak goal, or of
  a derived number, now counts only when the answer says where its pieces are built; the lookup table in
  [examples/Cheater.lean](../examples/Cheater.lean) checks in CI that every goal it can pass is marked.

## Proposed, awaiting approval

The owner approved six of the audit's eight proposals on Dec 5, 2026 ("Add all six"), and they are counted
targets now: the two splits (G10 out of G6, N6 out of F5) and four new targets (L7, G11, Q10, Q11).
[CHANGELOG.md](../CHANGELOG.md) says how each is stated.

The audit advised holding the last two, M13 and G12. Both were added on Dec 17, 2026, with the other new observations
below: M13 read through the Standard Model's Z line shape, as the audit's own row suggested, and G12 because a theory
other than general relativity can pass G3 and G11 and still fail Gravity Probe B's geodetic turn.

## Added after the audit, Dec 6, 2026

Seven targets were added on the owner's word "Add the gaps first": M14, F6, G13, G14, Q12, T5 and K7. They were not
part of the audit above. Each was checked the same three ways by one reader: the number was read in a source
that is named on the target, the goal is a derived number in the measured window, and where a theory gives the
number its value was compared with the window (G13, G14, Q12, T5, K7 all land inside). M14 and F6 are numbers the
Standard Model takes in through measured inputs and does not predict. [CHANGELOG.md](../CHANGELOG.md) has the sources and windows, and
[REGIMES.md](REGIMES.md) lists the results that were looked at and not added, each with its reason.

## Added Dec 17, 2026

The owner asked for "anything ... that is a strong observation that physicists actually use. To check their
theories", and approved the list on a call ("I approve all of those"). Thirty-nine targets were added, M13 and G12
among them. They were not checked by the three-reader audit above; each was read in the source named on it, and the
ones whose source wasn't re-opened for the window are marked provisional. [CURATION.md](CURATION.md) gives the reason
for each, and the observations looked at and left out.

## Added Dec 18, 2026

After a review of the Dec 17 list, the owner asked for as much coverage of the natural world as possible, with no
hidden assumptions ("err on the side of having too much data"; "the hidden assumptions, I want to avoid those"), and
left inclusion to judgment. Fourteen targets were added (M28, M29, Q20 to Q22, G26 to G32, K9, K10), each read in the
source named on it, with every theory or model it was read through named in its `via` line; eight are provisional,
each with its reason. Like the Dec 17 targets, they were not checked by the three-reader audit above.
[CURATION.md](CURATION.md) has the rule and what still stays out.
