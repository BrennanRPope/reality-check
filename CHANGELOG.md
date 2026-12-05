# Changes to the targets

Target ids are permanent. When a goal's statement changes, it is recorded here with the reason, newest first.
A goal is only ever reworked, never deleted.


## Dec 5, 2026: answer sheets for more leading theories

Four sheets added under [Theories/](Theories), each with a page under [theory-pages/](theory-pages/README.md), a
note and a source on every answer, and the same rule as any theory (met only with a typed Lean proof):

- **Quantum mechanics (1925–1932)**: 6 of 60 (M5, Q2, Q3, Q5, Q6, T4), proved for one spin ½ and a pair of them
  built on the sheet from the Complex and Bell kits. Each proof rests on one of the theory's starting rules, named
  in the answer's note. Q1 and Q9 need infinite-dimensional states and Q7 differential equations, which core Lean
  doesn't have.
- **General relativity (1915)**: 0 of 60. Its results need differential geometry; the flat-spacetime proofs on
  the special relativity sheet hold only locally and are not claimed.
- **The Standard Model (quantum field theory)**: 0 of 60. Derived and computed in the literature, not in Lean.
- **ΛCDM, the standard model of cosmology**: 0 of 60. Built on the two above, with six fitted numbers.

No target or rule changed, and no other sheet's score changed.

## December 5, 2026: a review of all 60 targets

Each goal was tried against models that hand over nothing real: empty or one-point types, every number zero, a
boost that does nothing, c ≤ 0, a piece written to pass. Where such a model passed, the goal was tightened. Each
was also checked the other way: could a correct theory fail it only because the goal asked for an exact continuum
statement that observation shows only roughly? Where it could, the goal was loosened to what is observed.
[examples/Degenerate.lean](examples/Degenerate.lean) now proves that an empty-handed model meets none of the 43
statement goals, and CI compiles it on every push.

No sample theory's score changed: special relativity still meets L1, L2, L4 and L5 and Newton still meets C1 and
C2, each with a longer proof of the tighter goal.

### A scoring hole closed

- **M11** (sizes of the electron and proton) is two predicted numbers, but the target list had it as a statement
  goal, so writing the two numbers into `predict` met it. It is now marked as a number goal and caps at adapted
  like the others. The toy theory carries it as a trap.

### Goals that asked for something no rational-number or grainy theory can give

- **M2** (exponential decay) asked for S(t + s) = S(t)·S(s) for all times. With rational numbers the only
  functions that do that are the constant 1 and a drop straight to 0, so the only way to pass was the degenerate
  one. Now: S(0) = 1, S never zero and never rising, and memoryless over some step τ > 0.
- **K3** (the afterglow is a blackbody) had the same problem with 1 + 1/n multiplying for all frequencies. Now it
  asks for that over some frequency step, with n positive and never rising with frequency, and a positive
  temperature in every direction.
- **Q5** (Bell) asked the CHSH sum to reach 2√2 exactly, which no rational number does, and which no experiment
  shows either. Now: every correlation within ±1, the sum never past 2√2, and some settings reaching at least 2.8
  (measured: 2.8276 ± 0.0005), with Alice's odds being odds and not depending on Bob's setting.

### Goals a model with nothing in it could pass

- **M1**: passed with no decays at all. Now some charged kind and some baryon-carrying kind must decay, and decays
  go downhill in mass.
- **M3**: now ties a state's rest mass to its kind's mass and asks for two different states of one kind.
- **M4**: passed if nothing could exist alone. Now some charged kind can.
- **M5**: adds that a full turn leaves whole-spin states alone, so the turn isn't just "times −1".
- **M6**: passed with a one-point pair space. Now two different states of one half-odd-spin kind coexist, and two
  whole-spin particles can share a state.
- **M7**: passed with a swap that does nothing. Now some swap changes the pair state, and swapping twice undoes it.
- **M8**: passed with "anything turns into anything". Now whatever turns into whatever keeps the total charge, and
  the annihilating kind has mass.
- **M10**: passed if nothing could exist alone. Now some kind can.
- **F2**: now right-handed kinds exist and no kind is both.
- **F4**: passed with the photon as the only kind. Now a massive carrier exists and not every kind is a carrier.
- **G1**: passed with a one-point path space. Now the path depends on the start.
- **G5**: the second-order allowance had a free constant K, so on any finite set of places with nonzero potentials
  a large K let every clock rate pass. Now some place has potential 0 and potentials come as weak as you like, so
  the first-order effect can't be swallowed. Also c > 0 (with c = 0 the potential term divided out to nothing).
- **F1, G6**: c > 0.
- **L1**: passed with three speeds (rest, one slower speed, light) where composing did nothing. Now some two
  slower velocities compose to one faster than either.
- **L2**: passed when every history was allowed. Now some history is ruled out and every boost below light is
  undone by another.
- **L4**: passed with every distance zero. Now c > 0 and some influence covers distance.
- **L5**: passed for any model at all once c ≤ 0, since no speed is then below c. Now c > 0 and some velocity is
  moving and below c.
- **L6**: the "rotation" only had to keep time and interval, so with a zero interval any map was a rotation. Now
  the interval is distance² − c²·time², boosts keep it, some boost changes a time, and the rotation keeps time and
  distance.
- **Q1**: ħ > 0, and anything minus itself is zero (so "minus" isn't a constant).
- **Q2**: "the squared size of a sum isn't the sum of squared sizes" is true of any real numbers. Now amplitudes
  add and some detector sees a dark fringe: each path alone gives clicks, both together none.
- **Q3**: passed with no measurements at all. Now some outcome of a unit state is a real chance.
- **Q6**: passed when every probability was 1. Now some outcome is a real chance before the first measurement.
- **Q7**: passed with levels 0, 1, 2, …. Now the levels are below zero and crowd up to it (the series limit).
- **Q9**: passed with two fixed spreads. Now position can be made as sharp as you like.
- **T4**: passed with a step that does nothing (or no states). Now some state changes in a step.
- **C1 to C4**: evolving for no time changes nothing.
- **K1**: the scale factor is positive.

### Texts

- TARGETS.md's "To pass" texts were rewritten to say what the Lean says, for every goal above.
- T2's note says what its entropy has to be for a theory whose small-scale steps can be undone.

### Left as they are, with the reason

- **T1** (records) is still a piece the theory declares; the README says why a neutral definition is open.
- **T3** asks for ln 2 to four figures, which a theory can write into its erasing heat as easily as into a number.
  It stays a statement goal for now; readers judge the piece.
- **F3, G2, G7, K2, K5, L3, M9** were tried against the same degenerate models and reject them as they stand.
