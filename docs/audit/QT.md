# Reality Check audit: Q1 to Q9 and T1 to T4

Reviewer pass, Dec 5, 2026. Read: README.md, TARGETS.md, CHANGELOG.md, RealityCheck/Goals.lean, Model.lean,
Targets.lean, Run.lean, and every sheet in Theories/. Nothing in the repo was changed.

Each section has eight points: (1) backing, (2) settled?, (3) statement check, (4) overlap, (5) verdict,
(6) which established theory explains it, (7) the measured result it should rest on, (8) proposed experimental
restatement.

Numbers marked **fetched** were read from the paper or its arXiv page today. Numbers marked **memory** are from my
recall and should be checked against the paper before they go into Targets.lean.

## What I checked in Lean

`/tmp/claude-0/s/556641431427/scratchpad/audit/lean/Degen.lean` compiles (Lean 4.36.0, against copies of
Model.lean and Goals.lean). It proves, for pieces with no physics in them:

- **T1** with `record h a b := b < a` (a record is defined as "earlier").
- **T2** with `entropy h n := n` (entropy is defined as the step count).
- **T4** with `Micro := Bool`, `step := not`.
- **Q5** with `corr` a four-entry table (0.7, 0.7, 0.7, −0.7) and `aliceProb := 1/2`: no states, no measurement.

Q9 passes the same way by inspection (`spreadX w := w`, `spreadP w := 1/(2w)`, every state "unit"); I did not finish
that proof. Q1 passes with `Op := Amp`, `ofAmp := id`, `osub := (−)`, `position := 1`, `momentum := 0`,
`omul a b := a · iħ` (by inspection, not compiled). T3's weakness is already in the README.

The common cause: the kit's pieces are **declared side by side and not tied to each other**. `spreadX` is not the
spread of `prob`; `entropy` and `record` are not functions of `Micro` and `step`; `Thermo.Micro` is not
`Quanta.State`; `Op` has no action on `State`; a number goal's `predict` is not tied to the structural piece next to
it (Q7's `predict "Q7"` is not `hydrogenLevel 0`). README says "every goal is about one model", but inside the model
the fields don't constrain each other, so that safeguard is weaker than it reads.

One more structural fact: `Goal.isNumber` caps any target with a number at Adapted (Run.lean). So Q4, Q7 and Q8 can
never count toward a score as things stand. If the list moves toward measured numbers, as Brennan now wants, that
cap has to be solved first or the score goes to zero for every theory.

---

## Q1. Order matters (position then momentum)

1. **Backing.** The Lean goal is the canonical commutation relation xp − px = iħ. That is a postulate of one
   formalism (Born and Jordan 1925), not an observation. The observation behind the words is that sequential
   measurements of incompatible quantities disturb each other: sequential Stern–Gerlach, three polarizers, and
   neutron-spin error–disturbance tests (Erhart et al., Nature Physics 8, 185, 2012,
   https://www.nature.com/articles/nphys2194). The bosonic commutator has been probed directly with photon addition
   and subtraction (Parigi et al., Science 317, 1890, 2007; Zavatta et al., PRL 103, 140406, 2009).
2. **Settled?** Order dependence of sequential measurements: settled fact. The exact operator identity: a theory
   statement, exact only in an infinite-dimensional Hilbert space.
3. **Statement check.** Three problems.
   - Words and Lean differ: the words are about measuring, the Lean is about an abstract `Op` type with no link to
     `prob`, `after` or `State`.
   - Representation-dependent: a theory with the same predictions but no operator algebra (Bohmian mechanics, a
     path-integral or stochastic formulation) has to invent one. And no finite or discrete theory can meet it at
     all: the trace of a commutator of finite matrices is zero. Observation is only approximate here.
   - Too weak: passes with a made-up product on plain numbers (see above), because `omul`, `osub`, `ofAmp` carry no
     laws.
   The `i² = −1` clause repeats Q4's.
4. **Overlap.** Q9 (the uncertainty product is the measurable consequence of the commutator, Kennard/Robertson).
   Q4 (the `i` clause). Q6 (uses `after`).
5. **Verdict: RESTATE** as sequential-measurement order dependence, stated through `prob` and `after`. Move the
   commutator to Q9's notes as the premise quantum mechanics derives Q9 from.
   - Words: "Some measurements disturb each other: measure A, then B, then A again, and the second A result need not
     repeat the first, although A straight after A always does."
   - Lean:
     ```lean
     def Q1 (q : Quanta sc) : Prop :=
       ∃ o o' r r' s, 0 < q.prob o r s ∧ q.prob o r (q.after o r s) = 1 ∧
         0 < q.prob o' r' (q.after o r s) ∧ q.prob o r (q.after o' r' (q.after o r s)) < 1
     ```
     Quantum mechanics meets this with one spin ½ and two axes (the sheet needs `Obs := Bool` instead of `Unit`).
   - Honest limit: a classical model with clumsy measurements also passes. Order dependence alone is not uniquely
     quantum; Q5 carries that. If the list wants a "no pre-existing values" target without space separation, the
     measured result is Kirchmair et al., Nature 460, 494 (2009), a state-independent contextuality test with
     trapped ions (bound 4, measured 5.46(4), **memory**). That would be a new id, not Q1.
6. **Explained by** quantum mechanics. Current goal: true of QM, not in Lean (needs unbounded operators; Mathlib
   territory). Restated goal: QM would meet it in core Lean today.
7. **Measured result.** No single headline number. The cleanest quantitative form is Malus-type: a spin or
   polarization prepared along z, measured at angle θ, then z again, returns the first result with odds
   cos⁴(θ/2) + sin⁴(θ/2) (one half at 90°). Raw counts. A citable precision figure needs pulling from a specific
   paper (Erhart 2012 reports error and disturbance, not this odds directly).
8. **Experimental restatement.** Keep it structural: the structural fact (incompatible measurements exist) is what
   the experiments settle, and the quantitative part is Q9. Optional number: the return odds at 90° in [0.49, 0.51]
   once a source with an uncertainty is chosen.

## Q2. Single particles interfere

1. **Backing.** Tonomura et al., Am. J. Phys. 57, 117 (1989): electron biprism pattern built one dot at a time.
   Earlier: Merli, Missiroli and Pozzi (1976). Neutrons with slits, compared quantitatively with the wave
   calculation: Zeilinger et al., Rev. Mod. Phys. 60, 1067 (1988). C60: Arndt et al., Nature 401, 680 (1999).
   Controlled single-slit versus double-slit with electrons: Bach et al., New J. Phys. 15, 033018 (2013).
2. **Settled?** Settled fact.
3. **Statement check.** The idea is right, and one clause is too weak. The sample sheet proves the dark fringe with
   paths `up` and `−up`, whose sum is the **zero state**. In any vector space s + (−s) = 0 gives zero amplitude
   everywhere, so that is not a fringe; it is no particle. A real dark fringe needs the combined state to give
   clicks somewhere else. Also, the clause uses `normSq (inner d s)`, not `prob`, so the goal never says these are
   detection odds (that link lives only in Q3). The single-particle part of the words is therefore not in the goal,
   and Maxwell's waves would pass (its sheet says "partly" for that reason, correctly).
   Exact zero at the dark fringe is fine for a discrete theory (existence of one exact cancellation is easy).
4. **Overlap.** Q3 (second-order interference versus none at third order). No duplicate.
5. **Verdict: RESTATE (small).**
   - Words: unchanged, plus "and the rest of the pattern still gets clicks".
   - Lean:
     ```lean
     def Q2 (q : Quanta sc) : Prop :=
       ∃ o r r' s t, 0 < q.prob o r s ∧ 0 < q.prob o r t ∧
         q.prob o r (q.sadd s t) = 0 ∧ 0 < q.prob o r' (q.sadd s t)
     ```
     (keep the "amplitudes add" clause if wanted, but it is formalism; the clause above is the observation.)
6. **Explained by** quantum mechanics; meets it in Lean today after the fix (use `up + down` against a detector
   along x, or `tilted`-style rational states).
7. **Measured result.** Single-electron pattern with dark fringes, each slit alone giving counts at the same place
   (Bach 2013, raw counts). The quantitative content is the de Broglie relation: fringe period = (h/p)·L/d.
   Zeilinger 1988 found the neutron pattern agrees with the calculation in full detail; I did not pull a number with
   an uncertainty.
8. **Experimental restatement.** Structural clause above (the fact itself is what experiments settle), plus a
   number once sourced: predicted fringe period for a stated momentum and geometry, within the paper's uncertainty.
   This is also the natural home for "set by Planck's constant", which Q7's words claim and Q7's Lean never checks.

## Q3. The Born rule

1. **Backing.** Sinha et al., Science 329, 418 (2010): three-slit test, third-order term consistent with zero at
   about 10⁻². Tighter since: Kauten et al., New J. Phys. 19, 033017 (2017),
   https://arxiv.org/abs/1508.03253: κ = (0.0 ± 3.1)×10⁻⁵ with classical light, (0.0 ± 1.8)×10⁻³ with single
   photons (**fetched**). TARGETS.md quotes only the 2010 figure.
2. **Settled?** Settled as a bound. What is measured is "no third-order interference" (Sorkin), a consequence of
   probabilities being quadratic in amplitudes; it is not the full Born rule. Caveat for slit experiments: real
   slits have small non-classical-path corrections even with the Born rule exact (Sinha et al., PRL 113, 120406,
   2014), so the clean test is an interferometer with separated paths (Kauten).
3. **Statement check.** The goal says `prob = normSq (inner (eigen o r) s)` for unit states. The sample sheet proves
   it by `rfl`: the theory defines `prob` that way. So it is passable by definition, and it asks for a
   representation (amplitudes) where the observation is about odds only. A theory with correct odds and no
   amplitude ring cannot state it. Nothing requires the odds over outcomes to add to 1.
   The second clause (some real chance) is the same clause as Q6's.
4. **Overlap.** Q2 (second order), Q6 (shared clause).
5. **Verdict: RESTATE** to the measured statement, in odds only.
   - Words: "Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by
     the one-path and two-path patterns."
   - Lean sketch (exact form; with rates for unnormalized combined states):
     ```lean
     def third (q : Quanta sc) (o r) (a b c : q.State) : sc.S :=
       q.prob o r (q.sadd (q.sadd a b) c) - q.prob o r (q.sadd a b) - q.prob o r (q.sadd a c)
         - q.prob o r (q.sadd b c) + q.prob o r a + q.prob o r b + q.prob o r c
     def Q3 (q : Quanta sc) : Prop := (∀ o r a b c, third q o r a b c = 0) ∧ <Q2's clause, so pairs do interfere>
     ```
     `prob` here has to be defined on unnormalized states as a rate, which the kit should say. To leave room for a
     theory with a tiny third-order term, replace `= 0` with `Near … 0 (κmax · pairwise)`, κmax from point 8.
6. **Explained by** quantum mechanics (Born 1926 as postulate; Gleason 1957 from the Hilbert-space structure).
   Meets the restated goal in Lean today: `normSq` of a sum is quadratic, which the Complex kit already has.
7. **Measured result.** κ (third-order term over expected pairwise term) = (0.0 ± 1.8)×10⁻³ single photons,
   (0.0 ± 3.1)×10⁻⁵ classical light, Kauten et al. 2017. Raw intensities and counts, corrected for detector
   nonlinearity.
8. **Experimental restatement.** Predict κ for separated paths; match if |κ| ≤ 3.6×10⁻³ (2σ, single-photon regime).

## Q4. Complex numbers are needed

1. **Backing.** Proposal: Renou et al., Nature 600, 625 (2021), https://arxiv.org/abs/2101.10873. Experiments:
   Chen et al., PRL 128, 040403 (2022), https://arxiv.org/abs/2103.08123: score 8.09(1), 43σ over 7.66, detection
   loophole closed, locality and free choice open (**fetched**). Wu et al., PRL 129, 140401 (2022),
   https://arxiv.org/abs/2201.04177: 7.83(3), 5.3σ, locality closed, detection open (**fetched**). Li et al.,
   PRL 128, 040402 (2022), photons, a different inequality.
2. **Settled?** The scores are settled measurements (no experiment closes all loopholes at once yet). The headline
   "amplitudes need complex numbers" is **disputed and representation-dependent**. The 7.66 bound holds for real
   Hilbert spaces with the usual tensor-product rule and independent sources. Real-number formulations that change
   the composition rule reproduce every quantum prediction: Hoffreumon and Woods, "The Locality of Quantum Theory
   Does Not Require Complex Numbers", https://arxiv.org/abs/2504.02808 (**fetched**; TARGETS.md cites it as 2026);
   also Stueckelberg's 1960 real formulation. So the experiments rule out one family of real theories, not real
   numbers.
3. **Statement check.** `q.i * q.i = -1 ∧ predict "Q4" ∈ [7661, 8486]`.
   - The `i` clause demands a representation, exactly the quirk the audit brief warns about. A correct theory
     written in real numbers with a different composition rule matches the data and fails the goal.
   - The range is not a measured range (the file says so). Its floor, 7.661, lets a theory predicting 7.7 pass,
     which Chen's 8.09 ± 0.01 contradicts. Its ceiling, 6√2, is quantum theory's own prediction; no experiment
     shows higher scores are impossible.
   - The number is written into `predict` with no model of the game behind it, and number goals cap at Adapted.
4. **Overlap.** Q5: both are Bell-type tests on entangled pairs; Q4 adds entanglement swapping. Q1 shares the `i`
   clause. It is not a duplicate: a real-Hilbert-space theory with the usual composition passes Q5 and fails Q4.
5. **Verdict: RESTATE.** Drop "need complex numbers" from the words and the `i` clause from the Lean; make it the
   measured score.
   - Words: "In the three-party entanglement-swapping game of Renou et al. (two independent sources), the score
     reaches at least 8.07. Real-amplitude quantum theory with the usual rule for combining systems tops out at
     7.66."
   - Lean: `NumGoal .Q4 m` with the range from point 8, no `i` clause.
   If the list has to shrink, this is the first of mine I would merge (into Q5 as a second measured number).
6. **Explained by** quantum mechanics (predicts 6√2 ≈ 8.485 for the ideal game). True of QM, not in Lean; the game
   needs three two-level systems, which core Lean could do.
7. **Measured result.** Score 8.09 ± 0.01 (superconducting qubits, Chen 2022); 7.83 ± 0.03 under strict locality
   (photons, Wu 2022). Raw: computed directly from outcome counts. Real hardware only lowers the score, so each is a
   lower bound on what nature allows.
8. **Experimental restatement.** Predict the best score in the ideal game; match if it is at least 8.07 (Chen minus
   2σ). No upper limit comes from data. If the list wants one, label 8.486 as quantum theory's ceiling, not a
   measurement.

## Q5. Bell violation and no signalling

1. **Backing.** Loophole-free: Hensen et al., Nature 526, 682 (2015), S = 2.42 ± 0.20 (**memory**); Giustina et
   al., PRL 115, 250401 (2015); Shalm et al., PRL 115, 250402 (2015); Rosenfeld et al., PRL 119, 010402 (2017).
   Sharpest value: Poh et al., PRL 115, 180408 (2015), https://arxiv.org/abs/1506.01865, S = 2.82759 ± 0.00051.
   Note the sharpest test is **not** loophole-free (fair sampling assumed); TARGETS.md runs the two together.
2. **Settled?** Violation of 2: settled fact. No signalling: settled (checked in the same data, and required by
   L4). "Never passes 2√2": a bound that quantum theory predicts; observation supports it at the tested state and
   settings (2.8276 ± 0.0005 against 2.8284) and says nothing about all states and settings.
3. **Statement check.** Good design: the 2.8 threshold avoids needing √2, and the goal is device-independent, which
   is what a Bell test is. A four-number table passes (compiled, see top), and I think that is acceptable here: a
   table of correlations is exactly what the experiment reports. Two things to tighten:
   - `corr` and `aliceProb` are declared separately and need not agree. Hand over the joint odds
     `joint : SetA → SetB → Bool → Bool → S` and derive both, so no-signalling is checked both ways on the same
     numbers the correlations come from.
   - The threshold 2.8 is looser than the measurement. Rational settings from the 20-21-29 triangle give
     S = 82/29 = 2.82759, so the goal can ask for the measured value without √2.
4. **Overlap.** Q4 (see there). L4 (no faster-than-light influence) overlaps the no-signalling clause. No duplicate.
5. **Verdict: KEEP**, with the two tightenings and the wording fix on which test is loophole-free. Keep it
   structural plus a number: the violation of a local bound is the structural fact the experiments settle.
   - Lean change: `∃ a c b d, 28266 ≤ 10000 * q.chsh a c b d` in place of `14 ≤ 5 * …`; `S² ≤ 8` stays, described
     as "never seen exceeded".
6. **Explained by** quantum mechanics. Meets it in Lean today (sample sheet). Local classical theories fail it, as
   the Bell kit proves.
7. **Measured result.** S = 2.82759 ± 0.00051 (Poh 2015, photons, raw coincidence counts, fair sampling assumed).
   Loophole-free violation: S = 2.42 ± 0.20 (Hensen 2015) and the 2015 photon tests' p-values.
8. **Experimental restatement.** Predict the largest CHSH value for a maximally entangled pair; match if it lies in
   [2.8266, 2.8286] (2σ). Plus the structural clauses: correlations within ±1, one side's odds independent of the
   other side's setting.

## Q6. One definite result

1. **Backing.** "Every detector click" has no source and is not a testable statement: any theory with a `prob`
   function already assumes single outcomes. What the Lean goal states is **repeatability**, which is measured:
   Guerlin et al., Nature 448, 889 (2007), repeated non-demolition photon counting; Hume, Rosenband and Wineland,
   PRL 99, 120502 (2007), https://arxiv.org/abs/0705.1870, repeated readout of one ion (99.94% fidelity,
   **memory**); Neumann et al., Science 329, 542 (2010).
2. **Settled?** Repeatability of ideal (non-demolition) measurements: settled fact. "Collapse" as a physical
   process: interpretation, open. The goal avoids it if `after` is read as "the state to use for later odds, given
   the result", which Everett, Bohm and collapse theories all supply.
3. **Statement check.** Lean matches the "To pass" text, not the "What is observed" title. Meetable by quantum
   mechanics (sample sheet). It quantifies over every `Obs`; real measurements are often destructive and continuous
   quantities like position are never exactly repeatable, so the theory must hand over only ideal discrete
   measurements. Say so in the kit comment. A classical coin passes too; fine, the fact is not uniquely quantum.
4. **Overlap.** Q3 (same "real chance" clause). My restated Q1 uses the same repeatability clause for one
   observable. T4: `after` is not invertible while T4 asks for invertible evolution; the two are consistent only
   because T4 says "closed". No duplicate.
5. **Verdict: RESTATE the words, keep the Lean.**
   - Words: "An ideal measurement, repeated at once, gives the same result; before the first measurement the result
     was a matter of chance." Measured column: the QND references above.
6. **Explained by** quantum mechanics with the projection (Lüders) rule as a postulate. Meets it in Lean today. How
   a single result comes about is not explained by any established theory; the target should not claim to test it.
7. **Measured result.** Repeat agreement in non-demolition readout, 99.94% for one ion (Hume 2007; check the figure).
   Raw counts.
8. **Experimental restatement.** Structural (the fact is "same again", and the shortfall from 100% is apparatus).
   Optional criterion: predicted repeat odds ≥ 0.999 for an ideal measurement.

## Q7. Quanta and discrete levels (hydrogen)

1. **Backing.** Hydrogen 1S–2S: 2 466 061 413 187 035 (10) Hz, Parthey et al., PRL 107, 203001 (2011),
   https://arxiv.org/abs/1107.3101. The ionization energy 13.598434 eV (NIST) is not read off one experiment: it
   comes from measured line frequencies plus a fit of the level formula. At 1 meV it is safe either way.
2. **Settled?** Settled fact.
3. **Statement check.**
   - Words claim two things ("energy comes in quanta set by Planck's constant" and "bound systems have discrete
     levels"); the Lean checks only hydrogen's level list. ħ does not appear. Planck's radiation law is K3's.
   - The structural clauses are sound and robust: fine structure and the Lamb shift don't break "an increasing list
     below zero that crowds up to zero and is all there is". "Crowds up to zero" is an idealization (Rydberg states
     are seen up to n of several hundred), harmless.
   - `predict "Q7"` is not tied to `hydrogenLevel 0`, and theory units are not tied to meV. A sheet can hand over
     levels −1/n² and write 13598 beside them.
   - Trivially passable (`hydrogenLevel n := −1/(n+1)²`). The Bohr model passes honestly, which is right.
   - Capped at Adapted because of the number.
4. **Overlap.** K3 (Planck's curve) covers the "quanta" half of the words. N1 and N2 (α, mass ratio) feed the
   number. No duplicate.
5. **Verdict: RESTATE.** Fix the words to what is checked, and rest the number on a raw frequency.
   - Words: "Atoms have sharp spectral lines: hydrogen's bound levels form a discrete series that converges on the
     ionization limit."
   - Lean: keep the three structural clauses; add that the predicted number is the gap between two handed-over
     levels in stated units (ties `predict` to the levels); number from point 8.
6. **Explained by** quantum mechanics (Schrödinger 1926: 13.5983 eV with reduced mass, inside the current range);
   QED for the finer digits. True of QM, not in Lean (needs the Coulomb eigenvalue problem; Mathlib could carry it).
7. **Measured result.** 1S–2S two-photon frequency, 2 466 061 413 187 035 ± 10 Hz, measured against a caesium
   clock. Raw. The ionization energy is inferred.
8. **Experimental restatement.** Predict the 1S–2S frequency. Two honest choices of window:
   (a) the full measurement, ±20 Hz (2σ); note that the Standard Model's own inputs here (Rydberg constant, proton
   radius) are fitted to hydrogen lines including this one, so for it the match is Adapted;
   (b) a coarse window, say 1 part in 10⁶, which the Schrödinger equation with reduced mass and fine structure can
   reach. I would list (a) and say in the note what precision each established theory reaches.

## Q8. The electron's magnetic moment

1. **Backing.** Fan, Myers, Sukra and Gabrielse, PRL 130, 071801 (2023), https://arxiv.org/abs/2209.13084:
   g/2 = 1.001 159 652 180 59 (13) (**fetched**). One electron in a Penning trap; ratio of two frequencies.
2. **Settled?** Settled measurement.
3. **Statement check.** Pure number; the range is ±2σ, correct. Two notes.
   - The Standard Model does not predict this number on its own: it needs α. The two best independent α
     measurements (caesium 2018, rubidium 2020) disagree by more than 5σ, and the paper says the prediction agrees
     with the measurement to 1 part in 10¹² (**fetched**). The target window is ±2.6 parts in 10¹³. So with either
     independent α the Standard Model lands **outside** the window (my recall of the two predictions:
     …180 25 (10) and …181 61 (23), **memory**); it lands inside only if α is taken from g itself. The window is
     right as a measurement; the note should say the Standard Model's answer is limited by α, not that it fails.
   - Capped at Adapted like every number goal.
4. **Overlap.** N1 (α). In QED, Q8 and N1 are one number seen twice, and Q8 is the tighter of the two (N1's window
   is about 2 parts in 10⁹ wide; Q8 fixes α to 1 part in 10¹⁰). Keep both, but say so: a theory that derives α
   passes or fails both together.
5. **Verdict: KEEP.** This is the model of what Brennan asked for: a raw measurement with its uncertainty.
6. **Explained by** QED (Schwinger 1948 through tenth order, Aoyama, Kinoshita, Nio). True of the theory given α;
   not in Lean.
7. **Measured result.** g/2 = 1.001 159 652 180 59 ± 0.000 000 000 000 13. Raw (frequency ratio, with a small
   cavity-shift correction from a classical model of the trap).
8. **Experimental restatement.** As it stands: predict g/2 within ±2σ.

## Q9. The uncertainty relation

1. **Backing.** Single-slit diffraction: Shull, Phys. Rev. 179, 752 (1969), neutrons; Nairz, Arndt and Zeilinger,
   Phys. Rev. A 65, 032109 (2002), C70 molecules, momentum spread against slit width. Squeezed light: one
   quadrature's noise goes below the vacuum level while the other rises (Vahlbruch et al., PRL 117, 110801, 2016).
   "Every test of the uncertainty relation" in TARGETS.md is not a source.
2. **Settled?** Settled bound.
3. **Statement check.**
   - Words and Lean agree.
   - Too weak: `spreadX` and `spreadP` are declared numbers per state, tied to no measurement (passes with w and
     1/(2w), see top). The bound should be about the spreads of the outcome odds.
   - Exactness: on a finite lattice with periodic momentum the product can drop below ħ/2, so an exactly discrete
     theory fails although no experiment could tell. If the list wants to leave room, state it for the regime
     tested.
   - "Position can be made as sharp as you like" is fine (CHANGELOG added it to stop two fixed spreads passing).
4. **Overlap.** Q1 (premise). No duplicate.
5. **Verdict: KEEP**, and tie the spreads to the odds when the kit can carry it (needs outcome values and sums:
   `value : Obs → Outcome → S`, variance of `prob`). With Mathlib allowed this is statable properly.
6. **Explained by** quantum mechanics (Kennard 1927, Robertson 1929). True of QM, not in Lean here.
7. **Measured result.** Nairz 2002: the measured momentum width behind a slit of known width agrees with the
   quantum prediction as the slit narrows. Raw (detector positions). I did not pull a number with an uncertainty.
8. **Experimental restatement.** Keep the bound structural: the inequality is what the experiments settle, and ħ in
   it is fixed by other targets. Optional number: the product at the diffraction minimum for a stated slit, within
   the paper's uncertainty.

---

## T1. Time has a direction (records)

1. **Backing.** "Everyday experience; every record." No experiment measures this as such.
2. **Settled?** The fact is not in doubt. Its standard explanation is the same as T2's: a low-entropy start plus
   statistical mechanics (Reichenbach 1956; Albert, Time and Chance, 2000; Mlodinow and Brun, Phys. Rev. E 89,
   052102, 2014, https://arxiv.org/abs/1310.1095).
3. **Statement check.** No teeth: `record h a b := b < a` proves it (compiled). README already says a neutral
   definition of a record is an open problem. So today the target checks that a theory typed the word "earlier".
4. **Overlap.** T2, fully: same explanation, same ingredients (`fromStart`).
5. **Verdict: MERGE into T2** (id kept, stops counting). Under "checks should be experimental results" it has no
   measured result to rest on. To bring it back later it needs a definition with content, for example: a memory
   subsystem whose coarse state at step a fixes the system's coarse state at an earlier step b for histories from
   the starting condition, and at no later step. That needs `record` built from `Micro` and `step`, not declared.
6. **Explained by** statistical mechanics with a low-entropy starting condition. Not a failure of any theory; no
   time-symmetric theory "has an arrow" without the starting condition, and the goal rightly routes through
   `fromStart`.
7. **Measured result.** None.
8. **Experimental restatement.** None; see T2.

## T2. The second law

1. **Backing.** Macroscopic: no violation seen. Small systems: entropy **does** fall for short times, at the rate
   the fluctuation theorem predicts: Wang, Sevick, Mittag, Searles and Evans, PRL 89, 050601 (2002),
   https://link.aps.org/abstract/PRL/v89/e050601 (bead in an optical trap, entropy-consuming paths seen for up to
   about 2 s). Work relations: Liphardt et al., Science 296, 1832 (2002); Collin et al., Nature 437, 231 (2005).
2. **Settled?** Settled as a statistical law. "Never falls" is false as an exact statement, so TARGETS.md's
   "No exception ever seen" needs "in a large system" or "on average".
3. **Statement check.** This is the target with the deepest problem, in both directions.
   - Too weak: `entropy h n := n` passes (compiled). `entropy` is not tied to `Micro` or `step`.
   - Too strong if tied honestly: the goal asks that entropy never falls at any step of any history from the start.
     For a theory whose steps can be undone on a finite state space, any function of the state that never falls
     along an orbit is constant (orbits are cycles), so "never falls and rises somewhere" is **unprovable** for
     exactly the theories T4 asks for. Boltzmann entropy of a single history fluctuates; Gibbs entropy is constant.
     What statistical mechanics does prove from reversible dynamics is weaker and true: coarse-grained entropy at
     any later time is at least its starting value when the start is spread evenly over one macrostate; and the
     odds of a fall by σ are e^(−σ/k) times the odds of a rise by σ (Evans–Searles, Crooks).
   - So as written the goal can only be met honestly by a theory with built-in irreversible steps (the Mixing kit's
     doubly stochastic mixing), which is not how the established theory explains the fact.
4. **Overlap.** T1 (absorbs it). T3 (Landauer is the second law applied to one bit). G7 (horizon area never
   shrinks is the black-hole second law; cross-family).
5. **Verdict: RESTATE.**
   - Words: "From a low-entropy start, the coarse-grained entropy of an isolated system is never below its starting
     value and rises; falls happen only as fluctuations, exponentially rarer the larger they are."
   - Lean, minimal change (start-anchored instead of step-monotone):
     ```lean
     def T2 (t : Thermo sc) : Prop :=
       (∀ h, t.fromStart h → ∀ n, t.entropy h 0 ≤ t.entropy h n) ∧
       ∃ h n, t.fromStart h ∧ t.entropy h 0 < t.entropy h n
     ```
   - Lean, with teeth (kit change): add `cell : Micro → Cell` (the coarse description) to `Thermo`, start from the
     even distribution on one cell, and state it with the Mixing kit's spread (sum of squared cell odds, so no
     logarithm is needed): the spread-entropy of the coarse distribution after n steps is at least its starting
     value, and greater for some n. This is a real theorem for any undoable step on a finite set (fine-grained
     purity is kept by a bijection; coarse-graining can only lower it; at the start the two agree), so reversible
     theories can meet it, and a step that does nothing cannot.
6. **Explained by** statistical mechanics (Boltzmann; Evans and Searles 1994; Jarzynski 1997; Crooks 1999) plus a
   low-entropy start. As written, the established theory **cannot prove the goal** (it is false of it for single
   histories); restated, it is true of the theory and within reach of core Lean on finite state spaces.
7. **Measured result.** Wang 2002: the ratio of entropy-consuming to entropy-producing paths follows the
   fluctuation theorem; raw bead positions, entropy production computed from the known trap force. I did not pull a
   fitted number with an uncertainty.
8. **Experimental restatement.** Predict (a) mean entropy production ≥ 0 and (b) the odds ratio of a fall to a rise
   of size σ, e^(−σ/k); match against Wang 2002 or Collin 2005 within their uncertainties. This form is the one a
   time-symmetric theory can actually derive.

## T3. Landauer's bound

1. **Backing.** Bérut et al., Nature 483, 187 (2012), https://www.nature.com/articles/nature10872: mean heat
   approaches kT ln 2 for slow erasure. Jun, Gavrilov and Bechhoefer, PRL 113, 190601 (2014),
   https://arxiv.org/abs/1408.5089: 0.71 ± 0.03 kT against ln 2 = 0.693, with a no-erasure control at
   0.05 ± 0.03 kT (**fetched**). Single cycles can fall below the bound; it is a bound on the mean.
2. **Settled?** Settled bound (a corollary of the second law with Boltzmann counting; a minority, e.g. Norton,
   disputes its independent status, not the measurements).
3. **Statement check.**
   - The window [0.6931, 0.6932] is about 300 times tighter than the best measurement (±0.03). The four figures
     are there to pin ln 2, which is mathematics, not observation.
   - `eraseHeat` is a declared function; README already says a theory can write ln 2 in.
   - Should say "mean heat" (the kit comment says "least heat").
4. **Overlap.** T2 (corollary). Not a duplicate as an experiment: it is the one measured link between information
   and heat.
5. **Verdict: RESTATE** the window to the measurement and the words to "on average". If the list shrinks, merge
   into T2 as a corollary.
   - Lean: `0 < cs.kB ∧ ∀ T, 0 < T → 65/100 * (cs.kB*T) ≤ t.eraseHeat T ∧ t.eraseHeat T ≤ 77/100 * (cs.kB*T)`.
     If the exact lower bound is wanted as well, keep `6931/10000 * kT ≤ eraseHeat T` and label it as the
     theoretical bound.
6. **Explained by** statistical mechanics (Landauer 1961; Bennett 1982). True of the theory, not in Lean; no sample
   sheet derives it.
7. **Measured result.** Least mean work to erase one bit: 0.71 ± 0.03 kT (Jun 2014). Partly inferred: work is
   computed from the bead's path and the imposed potential, and kT from calibration; no rival theory is involved.
8. **Experimental restatement.** Predict the least mean heat to erase one bit, in units of kT; match if in
   [0.65, 0.77] (2σ).

## T4. No information is lost

1. **Backing.** Spin echo (Hahn, Phys. Rev. 80, 580, 1950) and many-body reversal (Rhim, Pines and Waugh,
   Phys. Rev. B 3, 684, 1971) show evolutions being run back, never perfectly. The quantitative support is bounds on
   intrinsic loss: KLOE-2, JHEP 04 (2022) 059, https://arxiv.org/abs/2111.04328, entangled kaons, decoherence
   parameter γ = (0.13 ± 0.94 stat ± 0.42 syst)×10⁻²¹ GeV, consistent with zero (**fetched**); interference of
   molecules above 25,000 Da (Fein et al., Nature Physics 15, 1242, 2019); bounds on collapse models (Donadi et
   al., Nature Physics 17, 74, 2021; Carlesso et al., Nature Physics 18, 243, 2022).
2. **Settled?** A **bound**, not a fact. Exact reversibility is a principle of quantum mechanics. Collapse models
   (GRW, CSL) deny it and survive below the bounds; whether black-hole evaporation keeps information is open
   (the sample LQG and GR sheets say so). The words "lose no information" state the principle as if observed.
3. **Statement check.**
   - Says less than the words: nothing quantum, nothing about information. `Micro := Bool`, `step := not` passes
     (compiled; README's ToyTheory does the same). `Thermo.Micro` is not `Quanta.State`, so the evolution proved
     reversible need not be the evolution of the states in Q2 to Q6.
   - Asks for exact invertibility, which no experiment shows; a stochastic-collapse theory inside every bound is
     locked out. That is taking a side in an open question.
   - Classical mechanics passes (correctly: it is reversible), so "quantum" in the words is doing no work.
4. **Overlap.** C1 to C4 kits (`flow_keeps`), L4's Reversible kit. Tension with T2 as written (see T2) and with
   Q6's `after`. No duplicate.
5. **Verdict: RESTATE as a bound.**
   - Words: "No loss of information has been seen in an isolated system: evolutions that have been reversed come
     back, and any built-in loss rate is below the measured limits."
   - Lean: either the present clause on the theory's own states (exactly undoable **and** it keeps inner products,
     `inner (step s) (step t) = inner s t`, on `Quanta.State`), or a predicted loss rate inside the measured bound:
     ```lean
     def T4 (m : Model) (q : Quanta sc) (step : q.State → q.State) : Prop :=
       ((∃ x, step x ≠ x) ∧ (∀ s t, q.inner (step s) (step t) = q.inner s t) ∧
         ∃ back, ∀ x, back (step x) = x ∧ step (back x) = x) ∨ NumGoal .T4 m
     ```
     Moving `step` into `Quanta` (or `Micro := State`) is the kit change.
6. **Explained by** quantum mechanics (unitary evolution, a postulate) and classical mechanics (Liouville). QM meets
   the present goal in Lean today. No established theory fails it; collapse models would, by design.
7. **Measured result.** γ = (0.13 ± 1.03)×10⁻²¹ GeV (KLOE-2 2022, stat and syst in quadrature), from the decay-time
   distribution of entangled kaon pairs. Inferred through a decoherence model (Ellis–Hagelin–Nanopoulos–Srednicki
   parametrization); the raw data are the pair decay-time differences, which another model could refit.
8. **Experimental restatement.** Predict the intrinsic decoherence rate for the neutral-kaon pair; match if
   |γ| ≤ 2.2×10⁻²¹ GeV (2σ). Exact reversibility predicts 0 and passes.

---

## Summary

| Id | Verdict | One-line reason | Proposed measured result and match |
|---|---|---|---|
| Q1 | RESTATE | Lean states the commutator, a formalism's postulate; unmeetable by any finite theory and passable with a made-up product. Restate as order dependence of sequential measurements via `prob`/`after`. | Structural (incompatible measurements exist). Anchor: sequential spin measurements (Erhart 2012). Quantity lives in Q9. |
| Q2 | RESTATE (small) | Sample proof's "dark fringe" is s + (−s) = 0, the empty state; goal never mentions odds. Require clicks elsewhere and use `prob`. | One-at-a-time pattern with dark fringes (Tonomura 1989, Bach 2013); optional fringe period = (h/p)L/d within the paper's error. |
| Q3 | RESTATE | Passable by definition (`rfl`) and needs amplitudes. Measured fact is "no third-order interference". | κ = (0.0 ± 1.8)×10⁻³, Kauten 2017; match \|κ\| ≤ 3.6×10⁻³. |
| Q4 | RESTATE | "Need complex numbers" is representation-dependent and disputed (Hoffreumon and Woods 2025); `i² = −1` clause locks out equivalent real formulations; range floor 7.66 admits predictions the data exclude. | Network-game score 8.09 ± 0.01 (Chen 2022), 7.83 ± 0.03 under locality (Wu 2022); match: predicted best score ≥ 8.07. |
| Q5 | KEEP (tighten) | Sound and device-independent. Derive correlations and marginals from one joint table; raise 2.8 to the measured value; fix which test is loophole-free. | S = 2.82759 ± 0.00051 (Poh 2015); match [2.8266, 2.8286]; plus no signalling. |
| Q6 | RESTATE words | Title says "definite result" (untestable, interpretation-adjacent); Lean says repeatability, which is measured. Lean stays. | Repeated non-demolition readout agrees (Guerlin 2007; Hume 2007, about 99.94%); structural, optional ≥ 0.999. |
| Q7 | RESTATE | Words claim "quanta set by Planck's constant", Lean checks only hydrogen's level list; number is inferred and not tied to the levels. | 1S–2S = 2 466 061 413 187 035 ± 10 Hz (Parthey 2011), raw; match ±20 Hz (note what precision each theory reaches). |
| Q8 | KEEP | Raw measurement with uncertainty. Note that the Standard Model's own answer is limited by α and that Q8 and N1 are one number in QED. | g/2 = 1.001 159 652 180 59 (13), Fan 2023; match ±2σ. |
| Q9 | KEEP (tie spreads) | Settled bound, words match Lean; spreads are declared, not the spreads of the odds. | Slit diffraction of C70 (Nairz 2002); structural bound, optional number. |
| T1 | MERGE into T2 | No measurement, no neutral definition, passes with `record := earlier`; same explanation as T2. | None. |
| T2 | RESTATE | "Never falls" is false for small systems and unprovable for reversible theories if entropy is tied to the states; trivially passable while it isn't. Restate from the start value, tied to a coarse description. | Fluctuation theorem: falls of size σ are e^(−σ/k) rarer than rises (Wang 2002); mean production ≥ 0. |
| T3 | RESTATE | Window is 300 times tighter than any measurement; bound is on the mean. Corollary of T2. | 0.71 ± 0.03 kT (Jun 2014); match [0.65, 0.77] kT. |
| T4 | RESTATE as bound | Exact reversibility is a principle, not an observation; collapse models and black-hole evaporation leave it open; Lean passes with a bit flip and isn't about the quantum states. | Kaon decoherence γ = (0.13 ± 1.03)×10⁻²¹ GeV (KLOE-2 2022), inferred through a decoherence model; match \|γ\| ≤ 2.2×10⁻²¹ GeV. |

Count: 2 keep (Q8, Q5 with tightening), 1 keep with a kit tie (Q9), 9 restate, 1 merge (T1), 0 retire.

## Cross-family notes

1. **Unconnected pieces** (top of this file) is a list-wide weakness, not a Q or T one. Fixing it is a kit change
   (derive `corr` from joint odds, spreads from `prob`, entropy and records from `Micro` and `step`, one state type
   for Quanta and Thermo).
2. **Number goals never count** (`Goal.isNumber` caps at Adapted). A move toward measured numbers makes most targets
   number goals, so the score would be zero for every theory until a derived number can be told from a written-in
   one. Tying each number to a handed-over piece (as proposed for Q7) is a partial answer.
3. **T2 and T4 pull against each other** as written: T4 wants undoable steps, T2 wants a quantity that never falls
   at any step. Both can be met today only because `entropy` is unrelated to `step`.
4. **Q8 and N1** are one number in QED; **Q7's** number depends on N1 and N2.
5. **Q7's "quanta" wording and K3** (Planck's curve) cover the same ground.
6. **T2 and G7** (horizon area never shrinks) are the same law in two settings; the GR sheet already answers T2 with
   the area theorem.
7. **Q5's no-signalling clause and L4** (no influence outside the light cone) overlap.
8. **Exact universal clauses** (Q5's S² ≤ 8, T4's exact undoing, and I expect C1 to C4's exact conservation) state
   principles beyond what any measurement shows. Each should carry "never seen exceeded, tested to X" in its
   Measured column, or become a bound.
9. **Mathlib.** Q1 (old form), Q7 and Q9 are out of reach of core Lean for quantum mechanics itself; that is why the
   QM sheet scores 6. If Mathlib is allowed, these can be stated on real Hilbert-space objects and the
   "declared piece" problem largely goes away for them.
10. **A candidate new target**, if wanted: contextuality without space separation (Kirchmair et al. 2009).
11. The clone has uncommitted changes that are not mine (`lakefile.toml`, `lake-manifest.json`, a new
    `RealityCheck/Derive.lean`); I read the committed files and touched nothing.

## Sources

- Fan et al. 2023, electron g/2: https://arxiv.org/abs/2209.13084
- Renou et al. 2021: https://arxiv.org/abs/2101.10873
- Chen et al. 2022: https://arxiv.org/abs/2103.08123
- Wu et al. 2022: https://arxiv.org/abs/2201.04177
- Hoffreumon and Woods 2025: https://arxiv.org/abs/2504.02808
- Poh et al. 2015: https://arxiv.org/abs/1506.01865
- Kauten et al. 2017: https://arxiv.org/abs/1508.03253
- Jun, Gavrilov and Bechhoefer 2014: https://arxiv.org/abs/1408.5089
- KLOE-2 2022: https://arxiv.org/abs/2111.04328
- Parthey et al. 2011: https://arxiv.org/abs/1107.3101
- Hume, Rosenband and Wineland 2007: https://arxiv.org/abs/0705.1870
- Wang et al. 2002: https://link.aps.org/abstract/PRL/v89/e050601
- Cited from memory, not opened today: Hensen 2015, Giustina 2015, Shalm 2015, Rosenfeld 2017, Tonomura 1989,
  Zeilinger 1988, Arndt 1999, Bach 2013, Sinha 2010 and 2014, Erhart 2012, Parigi 2007, Zavatta 2009, Kirchmair
  2009, Guerlin 2007, Neumann 2010, Shull 1969, Nairz 2002, Vahlbruch 2016, Bérut 2012, Liphardt 2002, Collin 2005,
  Hahn 1950, Rhim–Pines–Waugh 1971, Fein 2019, Donadi 2021, Carlesso 2022, Mlodinow and Brun 2014.
