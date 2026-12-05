# Reality Check audit: M1 to M12 (matter and particles)

Reviewer pass of Dec 5, 2026, against the clone at /home/claude/reality-check (read only; nothing changed there).
Read: README.md, TARGETS.md, CHANGELOG.md, RealityCheck/Goals.lean, Model.lean, Targets.lean, the sheets in
Theories/, examples/Degenerate.lean.

Each section has eight points: (1) backing, (2) settled?, (3) statement check, (4) overlap, (5) verdict,
(6) which established theory explains it, (7) the experimental result it should rest on, (8) a proposed
experimental restatement.

Numbers marked **(from memory)** were not re-read from the source in this pass and should be checked before
they go into a range. Everything else was read from the linked page today.

Three findings matter more than the rest, so they come first:

- **M2 asks for something quantum theory itself denies.** The goal wants exact memoryless decay for every
  decaying kind. Quantum mechanics predicts departures from the exponential at very short and very long times,
  and the long-time departure has been seen. The Standard Model sheet's own note calls exponential decay "the
  standard approximation". So the established theory fails M2 as written.
- **M10's last clause is not an observation, and full QCD contradicts it.** "The energy to pull a quark pair
  apart passes any bound" is true only when no new quark pairs can form. In the real world the string breaks
  near 1.2 fm and the energy levels off, which is exactly what the target's own words say ("pulling them apart
  makes new particles").
- **M9 and F2 can't both be met by one honest Standard Model.** F2 needs right-handed kinds with no weak charge
  (the right-handed electron). M9 says a kind is "the whole particle, both handednesses together" and that every
  charged, spin-½, colourless, baryon-0 kind is one of exactly three. Hand over the right-handed electron as a
  kind for F2 and M9's "only three" clause is false. M9's closure also fails on real composite particles (the
  positronium ion, e⁻e⁺e⁻, has that charge, spin ½, no colour, baryon number 0).

---

## M1. Some particles last indefinitely (electron, proton)

**1. Backing.** Electron: τ(e → νγ) > 6.6 × 10²⁸ yr, 90% CL, Borexino, PRL 115, 231802 (2015) **(from memory;
matches the repo)**. Proton: τ/B(p → e⁺π⁰) > 2.4 × 10³⁴ yr and τ/B(p → μ⁺π⁰) > 1.6 × 10³⁴ yr, 90% CL,
Super-Kamiokande I to IV ([arXiv:2010.16098](https://arxiv.org/abs/2010.16098), PRD 102, 112011). Both real and
raw (counting experiments).

**2. Settled?** Settled **bounds**, not a settled fact. Two cautions: the proton bound is per decay channel
(a bound that assumes nothing about the channel is several orders weaker, around 10²⁹ to 10³⁰ yr, see PDG), and
"last indefinitely" is not what was measured.

**3. Statement check.**
- The Lean says: every decay conserves charge and baryon number and lowers total mass; some charged kind decays;
  some baryon kind decays. It never says any kind is stable. A model with infinitely many charged kinds of mass
  1/(n+1), each decaying to the next, passes. So the headline ("some particles last indefinitely") is not in the
  goal. The doc-comment's "the lightest charged kind has nothing to decay into" needs a lightest charged kind to
  exist and masses to be non-negative; neither is asked.
- It demands **exact** baryon-number conservation in every decay. Observation gives only a lifetime bound. A
  theory with a proton lifetime of 10³⁶ yr agrees with every experiment and fails M1. That locks out theories on
  a point observation hasn't settled. (The Standard Model does pass: its only baryon-number violation changes B
  by 3, so no single-particle decay breaks it.)
- Charge conservation is asked exactly too; that is on firmer ground (gauge symmetry, and the bound is extreme),
  but it is still a bound.
- A neutral kind may decay to the empty list. Harmless but odd; energy conservation would forbid it.

**4. Overlap.** Charge conservation appears three times: M1, M8 ("whatever turns into whatever keeps the total
charge") and C4, whose "Measured" column literally cites M1. Baryon conservation sits in tension with M12 (a
matter excess is usually explained by baryon number *not* being conserved; not a contradiction, since the
violation need not be a decay, but worth a note on both).

**5. Verdict: RESTATE.** Ask for what was measured: lifetime bounds, plus a stable or long-lived particle
actually existing.

**6. Established theory.** Standard Model: electron stable by charge conservation, proton stable by accidental
baryon symmetry. True of the theory, not in Lean. Not failed.

**7. Experimental result to rest on.** (a) Borexino: no e → νγ, τ > 6.6 × 10²⁸ yr (90% CL). Raw. (b)
Super-Kamiokande: no p → e⁺π⁰, τ/B > 2.4 × 10³⁴ yr (90% CL). Raw.

**8. Proposed experimental restatement.** "The theory's electron either has no decay or a predicted lifetime
above 6.6 × 10²⁸ yr; its proton either has no decay to e⁺π⁰ or a partial lifetime above 2.4 × 10³⁴ yr." Match
criterion: a bound, so any prediction above it (including "never") passes. Sketch:

```lean
-- words: masses are not negative; decays lower total mass and keep charge; some charged kind does decay;
-- some charged kind that can exist alone has no decay (the electron); some baryon-carrying kind that can
-- exist alone has no decay, or the theory predicts log10 of its lifetime in years at 34 or more.
def M1 (m : Model) (q : Quanta sc) : Prop :=
  (∀ k, 0 ≤ q.mass k) ∧
  (∀ k ch, ch ∈ q.decays k → (ch.map q.charge).sum = q.charge k ∧ (ch.map q.mass).sum < q.mass k) ∧
  (∃ k ch, ch ∈ q.decays k ∧ q.charge k ≠ 0) ∧
  (∃ k, q.free k ∧ q.charge k ≠ 0 ∧ q.decays k = []) ∧
  (∃ p, q.free p ∧ q.baryon p ≠ 0 ∧ (q.decays p = [] ∨ Predicts m "M1.proton" (34, 1000)))
```

(The electron clause could take the same "or a lifetime above 10²⁸ yr" form.)

---

## M2. Unstable particles decay exponentially

**1. Backing.** The exponential law has been tested directly: Norman et al., PRL 60, 2246 (1988), found decay
"consistent with purely exponential behavior" over all times examined and set limits on deviations
([abstract](https://scilit.com/publications/b787c5a5c4103135cbc6faef2b04b421)); their ranges were about 10⁻⁴
half-lives (⁶⁰Co) up to 45 half-lives (⁵⁶Mn) **(from memory)**. The repo's "Measured" column instead cites the
neutron lifetime, which is the wrong backing: the target is about the *shape* of decay, not one lifetime.

**2. Settled?** Settled as an excellent approximation over the tested window. **Not** settled as exact, and in
fact known to fail outside it:
- Short times: non-exponential decay observed in tunnelling of cold atoms (Wilkinson et al., Nature 387, 575,
  1997) **(from memory)**.
- Long times: turnover to a power law observed after more than 20 lifetimes in luminescence of dissolved
  organic molecules (Rothe, Hintschich, Monkman, [PRL 96, 163601](https://link.aps.org/doi/10.1103/PhysRevLett.96.163601), 2006).
- Theory: with energy bounded below, no quantum state decays exactly exponentially (Khalfin 1958).
The neutron lifetime dispute named in the row is still open and can't be demanded: bottle 877.75 ± 0.28 s
(UCNτ 2021) against beam about 888 ± 2 s **(both from memory)**; the newest beam-type result, J-PARC, is
877.2 ± 1.7 (stat) +4.0/−3.6 (sys) s, consistent with the bottles and 2.3σ from the older beam average
([arXiv:2412.19519](https://arxiv.org/abs/2412.19519)).

**3. Statement check.**
- The Lean asks, for **every** kind with a decay, S(t + τ) = S(τ)·S(t) for all t ≥ 0 at some step τ. That is
  exact exponential decay read every τ, forever. Quantum mechanics and the Standard Model do not satisfy it
  (power-law tail). The Dec 5 review loosened "all steps" to "one step" for rational-number theories, but did
  not loosen exactness. **The established theory fails this goal as written.**
- "Every kind that can decay" is also a representation trap: a neutral kaon produced as K⁰ does not decay
  exponentially (it oscillates); only the K-short and K-long mixtures do. A theory that lists K⁰ as a kind fails.
- "At random" is not tested (fine; hard to state).
- Not too weak: the staircase r^⌊t⌋ in the Decay kit passes, which is thin but not degenerate.

**4. Overlap.** None as a statement. The Decay kit is shared with K3.

**5. Verdict: RESTATE** (to exponential within a tolerance over the tested window, for some kind), and fix the
"Measured" column.

**6. Established theory.** Quantum mechanics (Gamow 1928; Weisskopf and Wigner 1930): exponential to a very
good approximation. As written, the theory **fails** the goal; under the restatement it is "true of the theory,
not yet in Lean".

**7. Experimental result to rest on.** Norman et al. 1988: decay curve of ⁵⁶Mn exponential from about 0.3 to
45 half-lives, with stated limits on any deviation. Raw (counting against time). Optional second result, as a
number: a lifetime that *is* settled, e.g. the muon's, 2.1969811(22) μs, MuLan, PRD 87, 052003 (2013) **(from
memory)**, raw.

**8. Proposed experimental restatement.** "Some kind decays with a survival chance that starts at 1, never
rises, and over N half-lives matches an exponential to within the tested tolerance." Take N and the tolerance
from Norman's limits (the numbers below are placeholders).

```lean
def M2 (q : Quanta sc) : Prop :=
  ∃ k τ, q.decays k ≠ [] ∧ 0 < τ ∧ q.survival k 0 = 1 ∧
    (∀ t s, 0 ≤ t → t ≤ s → q.survival k s ≤ q.survival k t) ∧
    q.survival k τ < 1 ∧
    ∀ n : Nat, n ≤ 40 →
      Near (q.survival k (ofInt (n + 1) * τ)) (q.survival k τ * q.survival k (ofInt n * τ))
           (q.survival k (ofInt n * τ) * tol)      -- tol from the source, e.g. 1/100
```

If a neutron-lifetime number is wanted, it can only be the bracket both methods agree on: 876 to 890 s. That is
honest about the dispute but wide.

---

## M3. Discrete kinds, each with one mass

**1. Backing.** The PDG tables; electron mass 0.51099895 MeV (CODATA). Real, but a table is a summary, not one
experiment.

**2. Settled?** Yes for stable particles. For unstable ones "the same mass" is only true up to the width (every
Z boson does not have the same measured mass; the Z is 2.5 GeV wide).

**3. Statement check.**
- The Lean says restMass s = mass (kindOf s), two different states share a kind, and two states differ in mass.
  The first clause is true by definition for any theory that writes `restMass := mass ∘ kindOf`. Nothing is
  tested. Any model with two kinds and three states passes.
- "A few discrete kinds" is not in the Lean at all (no finiteness, no gap between masses).
- The real experimental content is one of two things: (a) particles of a kind are indistinguishable, which is
  M7; (b) the actual mass values, which are N2 (proton to electron) and N3 (muon to electron).

**4. Overlap.** M7 (identical particles implies equal masses), N2 and N3 (the measured masses).

**5. Verdict: MERGE into M7.** The one clause worth keeping, restMass s = mass (kindOf s), can ride along in M7
as part of "identical". Id M3 stays and stops counting. If you would rather keep it, the only version with
content is "below any mass there are finitely many kinds" (a discrete spectrum), and that is hard to state
fairly for composites and resonances.

**6. Established theory.** Quantum field theory: every particle is a quantum of one field, so one mass per
kind. True of the theory; nothing to fail.

**7. Experimental result to rest on.** None of its own. The measurements are the mass ratios (N2, N3) and the
identical-particle experiments (M7).

**8. Proposed experimental restatement.** None separate. Fold into M7; let N2 and N3 carry the numbers.

---

## M4. Charge comes in whole steps of e; quarks carry thirds

**1. Backing.** Free charges: matter is neutral, |q_p + q_e| < 10⁻²¹ e (Bressi et al., PRA 83, 052101, 2011)
and neutron charge (−0.2 ± 0.8) × 10⁻²¹ e (PDG) **(both from memory)**. No free fractional charge: fewer than
1.17 × 10⁻²² particles per nucleon, 95% CL, in silicone oil, for residual charge between 0.18 e and 0.82 e
([Lee et al., arXiv:hep-ex/0204003](https://arxiv.org/abs/hep-ex/0204003)); review Perl, Lee, Loomba, Annu.
Rev. Nucl. Part. Sci. 59, 47 (2009). Thirds: not from those experiments; from the hadron production ratio R in
e⁺e⁻ collisions and deep inelastic scattering, read through the quark model.

**2. Settled?** Free part: settled bound, extremely tight. Thirds: settled, but inferred through a model. The
row labels the whole thing "raw: Millikan; Perl", which is right only for the free part.

**3. Statement check.** The Lean matches the words. Exact multiples are fine here: the established theory has
them exactly and a theory predicting exactly 0 for q_p + q_e sits inside any bound. Two weaknesses:
- The last clause (some kind has a charge that is not a whole multiple of e) forces the theory to hand over
  quark-like kinds. A theory that only lists particles that can be seen alone fails, though it disagrees with
  no measurement of free charge. That clause is the quark model's reading, and belongs with M10.
- The pieces are a declared list of charges; passable with a three-row table. Same limit as every kit goal.

**4. Overlap.** M10 (quarks never alone: the same null searches back both), F3.

**5. Verdict: RESTATE (light).** Keep the free-charge part here as a measured bound. Move "some kind carries
thirds" to M10 and label it fitted (through the quark model).

**6. Established theory.** Standard Model: charges fixed up to anomaly cancellation (hypercharges chosen,
"forced fit" on the sheet, which is fair). True of the theory, not in Lean.

**7. Experimental result to rest on.** (a) |q_p + q_e| < 1 × 10⁻²¹ e. Raw. (b) Fractional-charge abundance
< 1.17 × 10⁻²² per nucleon (95% CL). Raw.

**8. Proposed experimental restatement.** "Every kind that can exist alone has a charge that is a whole
multiple of e to within 10⁻²¹ e; some charged kind exists alone." Match: inside the bound. In Lean, replace the
exact free clause by `∃ n : Int, Near (q.charge k) (ofInt n * e) (e * tiny)` with tiny = 10⁻²¹, or keep it exact
(an exact theory passes either way). Drop the final "not a whole multiple" clause from M4.

---

## M5. Spin one half: a full turn flips the sign

**1. Backing.** Neutron interferometry. Werner, Colella, Overhauser, Eagen, PRL 35, 1053 (1975): the
interference pattern repeats with a field period of 62 ± 2 G, the value for a 4π turn, not 2π
([paper](https://faculty.cst.temple.edu/~tuf43817/PHYS5701/PhysRevLett.35.1053.pdf)). Rauch et al., Phys.
Lett. A 54, 425 (1975): period 704 ± 38° **(from memory)**. Real, raw.

**2. Settled?** Settled fact.

**3. Statement check.** Lean matches the words. Meetable: the quantum mechanics sheet proves it (the only M
target any sheet meets). Notes:
- `fullTurn` is a declared map, not tied to a family of turns. A theory can write "times −1 if the spin is
  half-odd" and pass. The QM sheet is honest about this ("built into the turn used here").
- It needs states to be vectors (−s ≠ s). A theory that hands over rays or density matrices can't state it.
  What the experiment sees is a relative sign between a turned and an unturned beam, which Q2's pieces could
  express: the two beams interfere destructively after one full turn.
- The second half of clause two (two turns restore) follows from the first in any module. Harmless.

**4. Overlap.** M6 uses the same spin parity; no duplication.

**5. Verdict: KEEP.** Structural, and rightly so: the 4π period is itself what the experiment settles.

**6. Established theory.** Quantum mechanics (Pauli 1927; spinor representation of rotations). **Met in Lean**
on the QM sheet.

**7. Experimental result to rest on.** Werner et al. 1975: period of the neutron interference pattern
corresponds to a 4π rotation (62 ± 2 G measured). Raw.

**8. Proposed experimental restatement.** Keep structural. If a number is wanted: "the turn angle that restores
the interference pattern is 720° within the measured uncertainty" (about ±3% from Werner's 62 ± 2 G). A
stronger structural form would tie the sign to interference: a half-odd-spin state added to its full-turned
copy gives the zero state (a dark fringe).

---

## M6. Exclusion for spin ½, bunching for whole spin

**1. Backing.** The cited sources (Pauli 1925; Hanbury Brown and Twiss 1956) are fine but there is a single
experiment that shows both halves side by side: Jeltes et al., Nature 445, 402 (2007), bunching for ⁴He atoms
(bosons) and antibunching for ³He atoms (fermions) in the same apparatus
([arXiv:cond-mat/0612278](https://arxiv.org/abs/cond-mat/0612278)). Exclusion itself is bounded by the VIP and
VIP-2 experiments at Gran Sasso: probability of a Pauli-forbidden transition in copper below about 10⁻²⁹
**(order of magnitude from memory; take the current figure from the VIP-2 papers)**.

**2. Settled?** Settled fact, with a very tight bound on violation.

**3. Statement check.** Lean matches the words closely. Notes:
- "Bunch" in the headline is stronger than the Lean ("can share a state"). HBT measured an *enhanced* rate.
- The whole-spin clause needs `both s t` to be already symmetric. A theory that builds pairs as plain products
  and then restricts to symmetric ones has to redefine `both`. Representation choice, not a barrier.
- Declared pieces again: `both` can be written to vanish on equal half-odd states.

**4. Overlap.** M7 (both are about swapping; M7's cited evidence, Bose condensates and Fermi gases, is really
M6's). They are still two facts: M7 says particles are identical, M6 says which sign goes with which spin.

**5. Verdict: KEEP.** Change the sources to Jeltes 2007 and VIP-2.

**6. Established theory.** Relativistic quantum field theory (spin and statistics theorem, Pauli 1940). In
plain quantum mechanics it is an added rule (the QM sheet says "forced fit", correctly). True of the theory,
not in Lean.

**7. Experimental result to rest on.** Jeltes et al. 2007: pair correlation at zero separation above 1 for
⁴He, below 1 for ³He. Raw. Plus the VIP-2 bound on exclusion violation. Raw.

**8. Proposed experimental restatement.** Structural is right here (the sign of the effect is what is
settled). Wording: "for two identical particles from a thermal source, the chance of finding them together is
above the uncorrelated value for whole spin and below it for half-odd spin, and zero for the same state."

---

## M7. Particles of one kind are identical

**1. Backing.** Bose–Einstein condensation (Anderson et al., Science 269, 198, 1995) and the degenerate Fermi
gas (DeMarco and Jin, Science 285, 1703, 1999): both need counting for indistinguishable particles. A cleaner
direct test: the Hong–Ou–Mandel dip (PRL 59, 2044, 1987), two identical photons at a beam splitter never leave
by different ports. All raw. **(Citations from memory.)**

**2. Settled?** Settled fact.

**3. Statement check.** Three problems.
- `swap` is not tied to `both`. The goal asks for an involution on pairs that no observable sees and that moves
  some pair. Nothing says it exchanges the two particles. A pair space of two points with "flip" as the swap
  passes.
- The clause "some swap changes the pair state" asks the theory to exhibit a change that, by the target's own
  words, nothing can measure. In the Standard Model's native language (occupation numbers) there is no
  first-particle and second-particle to swap; a pair is unordered and swap is the identity. Such a theory is
  *more* faithful to the observation and fails the clause unless it carries a fermion sign.
- The first clause runs over all pairs, including an electron and a proton, where swapping is not a symmetry.
  It passes only because the theory chooses which pair observables to hand over. So "every observable is
  blind to the swap" is true by choice of `PairObs`.

**4. Overlap.** M6 (shared evidence), M3 (equal masses are part of being identical).

**5. Verdict: RESTATE**, and take M3's one clause.

**6. Established theory.** Quantum mechanics (symmetrization postulate) and field theory (quanta of one field).
True of the theory, not in Lean.

**7. Experimental result to rest on.** Hong, Ou, Mandel 1987: coincidence rate for two identical photons at a
50/50 beam splitter drops to (near) zero at zero delay. Raw. Or the condensation experiments above.

**8. Proposed experimental restatement.** "Swapping two particles of one kind gives the pair with the two
states exchanged, and no observable tells the two orders apart; particles of one kind have one mass."

```lean
def M7 (q : Quanta sc) : Prop :=
  (∀ s t, q.swap (q.both s t) = q.both t s) ∧
  (∀ o s t, q.kindOf s = q.kindOf t → q.expect o (q.both t s) = q.expect o (q.both s t)) ∧
  (∀ s, q.restMass s = q.mass (q.kindOf s)) ∧                       -- from M3
  (∃ s t, s ≠ t ∧ q.kindOf s = q.kindOf t ∧ q.both s t ≠ q.pzero) ∧
  ∃ o p p', q.expect o p ≠ q.expect o p'
```

This closes the old loophole a different way: a do-nothing swap now passes only if `both s t = both t s`, which
is real indistinguishability, not a cheat.

---

## M8. Every particle has an antiparticle; pairs annihilate into light

**1. Backing.** BASE, Borchert et al., Nature 601, 53 (2022): antiproton-to-proton charge-to-mass ratio
−1.000000000003(16), i.e. equal to 16 parts per trillion **(value from memory; matches the repo)**. Antihydrogen
1S–2S agrees with hydrogen to 2 parts in 10¹² (ALPHA, Nature 557, 71, 2018) **(from memory)**. Annihilation:
positron discovery (Anderson 1933) and the two 511 keV photons. Real, raw.

**2. Settled?** Existence of antiparticles and annihilation: settled fact. Equal mass and opposite charge:
settled bound, extremely tight.

**3. Statement check.** Lean matches the words. Exact equality of masses is asked where the measurement is a
bound; acceptable, since the established theory has it exactly (CPT), but say so. Two trims:
- "The photon is massless" is not part of the observation named and is an exact claim where experiment gives a
  bound (below about 10⁻¹⁸ eV, PDG). F1 already makes light move at c. Drop it here, or keep only "neutral".
- "Whatever turns into whatever keeps the total charge" is charge conservation again (M1, C4).
- Could add baryon (anti k) = −baryon k and equal spin; cheap and observed.

**4. Overlap.** M1 and C4 on charge conservation; F1 and F4 on the photon.

**5. Verdict: KEEP** (with the two trims as optional tidying).

**6. Established theory.** Relativistic quantum field theory: CPT theorem (Lüders 1954, Pauli 1955); QED for
annihilation. True of the theory, not in Lean.

**7. Experimental result to rest on.** BASE 2022: (q/m) of the antiproton over (q/m) of the proton =
−1.000000000003(16). Raw (a ratio of cyclotron frequencies).

**8. Proposed experimental restatement.** "The theory's antiproton-to-proton charge-to-mass ratio is −1 within
3.2 × 10⁻¹¹ (two standard deviations), and a charged particle and its antiparticle can turn into two photons."
The structural half stays because the existence of annihilation is itself the settled fact.

---

## M9. Three generations

**1. Backing.** Three charged leptons with masses 0.51099895, 105.6583755 and 1776.93 MeV (PDG) **(last digits
from memory)**. No fourth sequential charged lepton below 100.8 GeV, 95% CL, L3
([PDG listing](https://pdglive.lbl.gov/view/S025MS)). Light neutrino count from the Z: the repo quotes
2.984 ± 0.008 (LEP 2006); that was superseded by 2.9963 ± 0.0074 after a corrected luminosity calculation
([Janot and Jadach, arXiv:1912.02067](https://arxiv.org/abs/1912.02067)), which removed the old 2σ pull from 3.
Equal couplings (universality): e.g. ATLAS, W → τν over W → μν = 0.992 ± 0.013 (Nature Phys. 17, 813, 2021)
**(from memory)**.

**2. Settled?** "Three charged leptons, same couplings, different masses": settled. "No fourth, at any mass":
**not settled**, only bounded (100.8 GeV for a sequential one; heavier or differently coupled ones are open).

**3. Statement check.**
- The closure clause says every kind with that charge, spin ½, baryon number 0 and no colour is e, μ or τ, at
  **any mass**. Observation gives a bound. A theory with a fourth such particle at 10 TeV agrees with all data
  and fails.
- The closure clause is false of the real world if kinds include composites, and the kit's kinds must include
  composites (M1, M4, M10 need the proton as a kind). The positronium negative ion (e⁻e⁺e⁻, seen by Mills, PRL
  46, 717, 1981 **(from memory)**) has charge −e, spin ½, no baryon number, no colour. So does the muonium
  negative ion.
- It clashes with F2 (see top of file): F2 needs a right-handed kind with zero weak charge, which in the
  Standard Model is the right-handed electron, a fourth kind with the electron's charge and spin.
- "Same weak charge" exactly: fine, measured to about 0.1 to 1%.
- The masses overlap N3 (muon to electron ratio).

**4. Overlap.** N3; F2 (conflict, not duplication).

**5. Verdict: RESTATE.** Bound the closure by mass, exclude composites, and settle with the F reviewer what a
"kind" is.

**6. Established theory.** Standard Model: three generations put in by hand (forced fit, as the sheet says).
True of the theory, not derived by it, not in Lean. As written, an honest Standard Model model **can't meet M9
and F2 together**.

**7. Experimental result to rest on.** (a) L3: no further charged lepton below 100.8 GeV (95% CL). Close to raw
(assumes it decays to a neutrino and a W). (b) LEP: N_ν = 2.9963 ± 0.0074, fitted through the Standard Model's
Z line shape; the rawer quantity a theory could refit is the ratio of the Z's invisible width to its width into
one charged-lepton pair, 5.943 ± 0.016 (LEP, Phys. Rept. 427, 257, 2006) **(from memory)**.

**8. Proposed experimental restatement.** Split into two measured results:
- M9 (count): "exactly three elementary charged kinds share the electron's charge, spin ½ and weak charge,
  with three different masses, among kinds lighter than 56 times the heaviest of them" (100.8 GeV over
  1.777 GeV). In Lean: add `q.mass k < 56 * q.mass τ →` and `¬ q.composite k →` (a new piece) to the closure.
- New number (could live under M9 as a second key, like M11 has two): "predict the Z's invisible-to-leptonic
  width ratio in 5.943 ± 0.032", or the neutrino count in 2.9963 ± 0.0148.

---

## M10. Quarks are confined

**1. Backing.** No free fractional charge (same searches as M4: < 1.17 × 10⁻²² per nucleon,
[hep-ex/0204003](https://arxiv.org/abs/hep-ex/0204003)). Jets in e⁺e⁻ collisions (SPEAR 1975; three-jet events
at PETRA 1979) **(from memory)**. Both raw.

**2. Settled?** "No free quarks seen" and "collisions make jets": settled. "The energy grows without bound":
**not an observation**, and false in QCD with light quarks.

**3. Statement check.**
- Clause four, ∀ E, ∃ r, E < separationEnergy r, is the picture from QCD with no light quarks. With them, the
  string breaks into two mesons and the energy stops rising; lattice QCD sees this directly (Bali et al.,
  [arXiv:hep-lat/0505012](https://arxiv.org/abs/hep-lat/0505012), breaking near 1.25 fm **(distance from
  memory)**). The target's own words describe the breaking. So the Lean contradicts the words, and the
  established theory fails the clause unless it hands over an energy that isn't the real one. It is also
  trivially passable (separationEnergy r := r).
- Clause three asks only that **some** quark kind is coloured. A model with one coloured quark and one free,
  colourless "quark" passes. It should be: every quark kind is coloured.
- `free`, `colourless` and `quark` are all declared labels, so the remaining content is a consistency check
  between three labels.

**4. Overlap.** M4 (same null searches), F3 (strong at long range).

**5. Verdict: RESTATE.** Drop the unbounded-energy clause; fix "some" to "every"; take the "thirds" clause from
M4; add a measured number that actually shows quarks inside hadrons.

**6. Established theory.** QCD. Confinement shown numerically on the lattice, unproved (the Yang–Mills
problem). True of the theory (in the corrected form), not in Lean; as written, clause four is **failed** by
full QCD.

**7. Experimental result to rest on.** (a) Free fractional charge < 1.17 × 10⁻²² per nucleon (95% CL). Raw.
(b) The ratio R of hadron to muon-pair production in e⁺e⁻ collisions, flat between thresholds at the value
3 × (sum of squared quark charges), about 3.9 at 30 to 40 GeV against 11/3 plus a small correction **(value from
memory; take it from the PDG's R compilation)**. Raw as a ratio of cross-sections; reading it as "three colours,
charges in thirds" is the model.

**8. Proposed experimental restatement.** "Some kind exists alone; every kind that does is colourless; every
quark kind is coloured (so none exists alone) and some quark kind carries a third-step charge; and the theory
predicts R in the measured range at a named energy."

```lean
def M10 (m : Model) (q : Quanta sc) : Prop :=
  (∃ k, q.free k) ∧ (∀ k, q.free k → q.colourless k) ∧
  (∃ k, q.quark k) ∧ (∀ k, q.quark k → ¬ q.colourless k) ∧
  NumGoal .M10 m        -- R at a named energy, range from the PDG compilation
```

---

## M11. Sizes: electron pointlike, proton about 0.84 fm

**1. Backing.** Proton: PDG now adopts 0.84075 ± 0.00064 fm (CODATA 2022); muonic hydrogen gave
0.84184(67) fm (Pohl 2010) and 0.84087(39) fm (Antognini 2013); electron scattering at PRad gave
0.831 ± 0.007 ± 0.012 fm ([PDG listing](https://pdglive.lbl.gov/view/S016CR)). Electron: size below
2.8 × 10⁻¹⁹ m, 95% CL, from Bhabha scattering at LEP
([Bourilkov, arXiv:hep-ph/0002172](https://arxiv.org/abs/hep-ph/0002172)).

**2. Settled?** Proton: mostly. The "radius puzzle" has largely closed on 0.84, but the PDG page still lists
ordinary-hydrogen results near 0.877 ± 0.013 (Fleurbaey 2018) that it does not average in. Electron: settled
bound.

**3. Statement check.**
- The range 8400 to 8417 is two standard deviations of the 2013 muonic-hydrogen number alone, while the row
  cites the 2010 paper, and the README says ranges are "about two standard deviations". It should be the
  adopted value: 0.84075 ± 2 × 0.00064, i.e. 8395 to 8420.
- A 0.1% window on a "size" is far finer than any first-principles calculation (lattice QCD is at a few per
  cent). That is fine for a target, but it makes this a "number nature picked", like N2, more than a matter fact.
- The electron key is a bound that 0 passes. It is 1000 zm (10⁻¹⁸ m); the measured bound is 280 zm.
- The headline "particles have definite sizes" is not what is tested. What is: one number and one bound.
- Both are fitted: the radius through QED bound-state theory plus proton-structure corrections, the electron
  bound through a form-factor model. The row says so for the proton only.

**4. Overlap.** N2 in character (a QCD number). Not a duplicate.

**5. Verdict: RESTATE (light).** Fix the range and its source; tighten or re-source the electron bound; retitle
to what is measured.

**6. Established theory.** Standard Model (QCD for the proton, lattice value about 0.82 ± 0.014 fm per the
sheet; QED with a pointlike electron). True of the theory to a few per cent, not computed to the measured
precision, not in Lean. Not failed.

**7. Experimental result to rest on.** (a) Muonic hydrogen Lamb shift (CREMA: Pohl 2010, Antognini 2013), giving
0.84087(39) fm; adopted world value 0.84075(64) fm. Inferred through QED. The raw datum a theory could refit is
the measured 2S–2P transition frequency in muonic hydrogen. (b) LEP Bhabha scattering at 183 and 189 GeV:
electron size < 2.8 × 10⁻¹⁹ m (95% CL). Inferred through a form-factor model; the raw data are the angular
distributions.

**8. Proposed experimental restatement.** "Predict the proton's charge radius in 0.84075 ± 0.00128 fm (8395 to
8420 in units of 10⁻⁴ fm), and an electron size no larger than 2.8 × 10⁻¹⁹ m (0 to 280 zm)." Two keys, as now.

---

## M12. More matter than antimatter

**1. Backing.** Baryon-to-photon ratio from the CMB (Planck): η = (6.12 ± 0.04) × 10⁻¹⁰; from light elements
alone: (6.040 ± 0.118) × 10⁻¹⁰, set mostly by primordial deuterium, D/H = (25.08 ± 0.29) × 10⁻⁶
([PDG 2025 nucleosynthesis review](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-bbang-nucleosynthesis.pdf)).
Direct: no antimatter regions (no annihilation glow; Cohen, De Rújula, Glashow, ApJ 495, 539, 1998) and no
antihelium in cosmic rays (BESS, AMS) **(from memory)**.

**2. Settled?** Yes, both the fact and the number; two independent routes agree. Correctly labelled fitted.

**3. Statement check.** A number goal: 604 to 620 per 10¹² photons is two standard deviations of the Planck
value. Fine. It leans on ΛCDM alone; the light-element route (general relativity's expansion plus nuclear
rates, no CMB) gives 580 to 628 at two standard deviations and contains the Planck window. Using the wider
window would make the target less dependent on one model, at the cost of a looser test.

**4. Overlap.** K4 (primordial helium depends on the same η, weakly; they are linked, not duplicates). Tension
with M1's exact baryon conservation (noted there).

**5. Verdict: KEEP.** Optionally widen to 580 to 628 or say in the row that the window is the CMB one.

**6. Established theory.** None. The Standard Model gives far too little (the sheet says "ruled out", the
standard view: Gavela et al. 1994). ΛCDM takes it as one of six fitted inputs (forced fit). So this is a
genuine open target, like the N family.

**7. Experimental result to rest on.** Primordial deuterium abundance D/H = (25.08 ± 0.29) × 10⁻⁶ from quasar
absorption systems (raw), read through nucleosynthesis to η = 6.040 ± 0.118; and the CMB acoustic peaks (raw),
read through ΛCDM to 6.12 ± 0.04. A theory with its own cosmology should refit D/H and the peak heights.

**8. Proposed experimental restatement.** "Predict the number of baryons per 10¹² photons in 604 to 620
(CMB), or, for a theory that does not use ΛCDM, in 580 to 628 (light elements)." Match: inside the window.

---

## Summary

| Id | Verdict | One-line reason | Proposed measured result |
|---|---|---|---|
| M1 | RESTATE | Demands exact baryon conservation where experiment gives a bound; never asks for a stable particle | Borexino τ_e > 6.6 × 10²⁸ yr; Super-K τ/B(p → e⁺π⁰) > 2.4 × 10³⁴ yr (bounds, raw) |
| M2 | RESTATE | Exact exponential for every kind is false in quantum theory and seen to fail at long times; wrong backing (neutron lifetime dispute) | Norman 1988: exponential within limits over about 45 half-lives (raw); optional neutron bracket 876 to 890 s |
| M3 | MERGE into M7 | Main clause true by definition; "discrete kinds" not in the Lean; numbers already in N2, N3 | none of its own |
| M4 | RESTATE (light) | Free-charge part sound; "thirds" clause is the quark model's reading and belongs in M10 | \|q_p + q_e\| < 10⁻²¹ e; free fractional charge < 1.17 × 10⁻²² per nucleon (raw) |
| M5 | KEEP | Settled, structural for good reason, met in Lean by the QM sheet | Werner 1975: 4π period (62 ± 2 G) (raw) |
| M6 | KEEP | Settled; better sources available | Jeltes 2007: ⁴He bunches, ³He antibunches (raw); VIP-2 bound |
| M7 | RESTATE | Swap not tied to exchanging particles; asks for an unobservable change; true by choice of observables | Hong–Ou–Mandel 1987 coincidence dip, or BEC and Fermi gas (raw) |
| M8 | KEEP | Settled, statement matches; optional trims (photon mass, repeated charge conservation) | BASE 2022: (q/m) ratio −1 within 16 ppt (raw) |
| M9 | RESTATE | "Only three at any mass" is a bound not a fact; false with composites (Ps⁻); clashes with F2 | L3: none below 100.8 GeV; Z invisible/leptonic width 5.943 ± 0.016 or N_ν = 2.9963 ± 0.0074 |
| M10 | RESTATE | Unbounded separation energy is not observed and fails in full QCD (string breaking); "some quark" should be "every quark" | free fractional charge bound (raw); R ratio in e⁺e⁻ (raw ratio) |
| M11 | RESTATE (light) | Range is one experiment's, not the adopted value; electron bound out of date | r_p = 0.84075 ± 0.00064 fm (fitted via QED); electron < 2.8 × 10⁻¹⁹ m (fitted) |
| M12 | KEEP | Settled number, honestly labelled; no established theory explains it | η = 6.12 ± 0.04 (CMB, via ΛCDM) and 6.040 ± 0.118 (D/H, via nucleosynthesis), × 10⁻¹⁰ |

Count if all taken: 11 M targets counting (M3 merged into M7), 4 kept as they are (M5, M6, M8, M12), 2 light
restatements (M4, M11), 5 real restatements (M1, M2, M7, M9, M10).

## Cross-family notes

- **M9 against F2.** One model can't honestly meet both (see top). The kit needs to say whether a kind is a
  whole particle or one handedness.
- **Charge conservation is counted three times**: M1, M8, C4. C4's "Measured" column cites M1. Suggest it live
  in C4 only, with M1 and M8 using it.
- **M1 against M12.** M1 asks for exact baryon conservation in decays; M12 asks for a matter excess that the
  usual explanations get by breaking it. Not a logical clash, but M1 should be a bound.
- **M2's flaw may recur in K3** (same Decay kit, same "exact over one step" form). Worth the K reviewer checking
  whether an exact Planck law over a step is asked where the measurement is a fit within error bars.
- **What a "kind" is.** M1, M4 and M10 need composites (the proton) as kinds; M9 needs kinds to be elementary;
  F2 needs them split by handedness; M2 needs them to be the decaying mixtures (K-short, not K⁰). A `composite`
  flag, and a stated rule on handedness, would fix four targets at once.
- **Declared labels.** `free`, `colourless`, `quark`, `spin2`, `fullTurn`, `both`, `swap` are all declared by
  the theory, so M4 to M10 mostly check that a theory's labels agree with each other. Moving to measured numbers
  (the direction asked for) helps most here: M4, M8, M9, M10, M11, M12 each have a clean number or bound.
- **M11 and M12 are "numbers nature picked"** in character and would sit as naturally in the N family; ids are
  permanent, so this is a note on grouping only.
- **Ranges.** The README says "about two standard deviations"; M11's range isn't the adopted value's. Worth the
  other reviewers checking each range against its named source the same way.
