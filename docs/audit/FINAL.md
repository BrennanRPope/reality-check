# Reality Check audit: the settled plan (FINAL)

Cross-check of the five family audits (M.md, QT.md, LC.md, GF.md, KN.md) against the clone at
/home/claude/reality-check (commit d8c5559 plus another agent's uncommitted Derive.lean work, read only).
Dec 5, 2026. This file is what the applying agent works from. Nothing here has been applied.

Reading marks used throughout:

- **✔** I opened the source today and the number is there.
- **R** a family reviewer opened the source today (their file says so); I did not re-open it.
- **✗** not confirmed by anyone today. A ✗ number may be quoted in a target's "Measured" text with its
  citation, but may **not** set a Lean window until someone opens the source. Section 3 lists them all.

Lean in this file is a sketch unless it says "as now". None of it was compiled.

Contents: 0 what changed and why · 1 scoring design · 2 cross-family conflicts · 3 number verification ·
4 the final target list · 5 sanity table · 6 CHANGELOG text · 7 what needs Brennan's yes.

---

## 0. The short version

- All five reviewers found the same two list-wide faults, and they are right: (a) the pieces inside each kit are
  declared side by side and nothing ties them together, so "one model per theory" protects less than the README
  says; (b) Run.lean caps every number goal at Adapted, so a list of "experimental results mostly" could never
  be scored.
- Three targets ask for something the established theory that explains them denies (M2 exact exponential, M10
  unbounded separation energy, T2 entropy never falling at any step). F3, G2 and F1 ask for more than either the
  theory or the data give. M9 and F2 cannot both be met by one honest Standard Model. These are fixed below.
- Final list: **58 live targets** (60, minus four merges, plus two ids from splits). 17 kept, 37 restated,
  2 split, 4 merged, 0 retired outright. Six candidate additions are recommended or not in section 4.11; none is
  decided.

---

## 1. Scoring design for measured results

### 1.1 What stays

- A target is **met** only by a typed Lean proof of its goal for the theory's one model (`Meets`).
- The audit allows only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no extra axioms.
- A bare number written into `predict` never counts. It shows as Adapted.
- Target ids are permanent. A merged or retired target keeps its id, is listed, and stops counting
  (`Target.retire`, `liveTargets`, already in the uncommitted Basic.lean/Targets.lean).

### 1.2 Is Derive.lean sound? Yes, as one of two forms. It needs three changes.

Derive.lean (inputs declared with source, prediction as a `Formula` in them, Lean proof that the value lands in
the range, runner rejects a formula with no input or with the target's own measurement) is the right design for
a number that is not a function of any kit piece. Keep it. What it can't do, and what to add:

1. **It rejects every parameter-free prediction.** "The formula must use at least one declared input" is needed
   (otherwise a literal passes), but it means a theory can never be credited through Derive for predicting a
   pure number: CHSH 2√2, time-dilation exponent 1, Coulomb exponent 2, hydrogen's 32/27. Those are the
   strongest predictions a theory makes. They have to be scored another way: as a statement about the theory's
   own function pieces (form W below). So the list needs both forms, and each target is assigned one.
2. **It has no room for an input's own uncertainty.** Q8 shows why: the Standard Model's g/2 computed from the
   rubidium α sits about 2σ of α away from the measured window, so with α entered as a point value the sheet
   fails a target the theory is consistent with. Add `sigma` to `Input` (default 0) and change `Derived.proof`
   to: *there are values of the used inputs, each within 2σ of its declared value, at which the formula lands in
   the window.* With every sigma 0 this is today's rule. The score page prints each sigma and source.
3. **`Formula` needs n-th roots**, not just square roots (the binary pulsar's decay has 5/3 powers):
   `| root (a : Formula) (n : Nat)` with `Eval`: `0 ≤ y → npow y n = x → Eval env (.root a n) y`.

Known hole, unchanged and to be stated in the README: a formula can still hide a chosen number in its literals
(`0·G + 1751200`). The formula is printed; a reviewer has to read it.

### 1.3 The three goal forms

Every target has exactly one form. **No goal mixes a form-D number with anything else** (today G6, F5, Q7, Q4
do, which is why their structural halves can never count).

| Form | What the goal is | Counts as met when | Used for |
|---|---|---|---|
| **S** structural | A statement about kit pieces with no measured number in it | typed proof | yes-or-no facts and null results: M5, M6, M7, Q1, Q2, Q6, C1 to C4, L2 to L4 |
| **W** windowed | A statement about a **function piece** of the kit, evaluated at the experiment's setting, lying inside the measured window | typed proof. No inputs needed; the tolerance is inside the statement | L1, L5, G1, G2, G5, G6, F1, F3, Q3, Q5, Q7, T3, K1, K3, K5, K6, M1, M2, M4, M8 |
| **D** derived number | The theory's formula in declared inputs lands in the measured window (Derive.lean) | typed proof of the range **and** the runner's checks: at least one declared input used, every used input declared, none is in `Target.own` | G3, G4, G7, G8, G10, G9, M11, M12, K4, Q8, N1 to N6 |

Rules that go with the forms:

- **W is only for functions, never for a kit constant.** A window on a declared constant (a mass, a ratio of two
  masses) is a written-in number under another name. Such a number is form D. A window on `clockRate v`,
  `pull m₁ m₂ r`, `add u v`, `prob o r s`, `coulomb q₁ q₂ r` is form W: it is the theory's own law, the same
  function every other goal of that kit uses, and section 2.11 ties those functions to each other.
- **An exact proof always meets a windowed goal.** Every window is written with `Near` or `≤`, so a theory for
  which the quantity is exact proves it with tolerance to spare, and a theory with a real deviation below the
  measured bound is no longer locked out.
- **Window rule.** A window is the published value ± 2σ, with statistical and systematic errors added in
  quadrature, rounded **outward** to the unit the target names. A one-sided result uses the published bound at
  its stated confidence. Where two independent routes disagree or go through different theories (N1, M12), the
  window is the hull of their 2σ windows and the target says so. Where the value itself is disputed (H0), no
  window is set and the target stays structural.
- **Form D targets are stated in physical units with their "givens" named** (the Sun's GM and nominal radius for
  G3, the pulsar's timing parameters for G10), so a derived formula has inputs to use. `Target.own` lists the
  quantity keys that are the target's own measurement or are fitted from it (section 4 gives `own` for each).
- **A measured value may not be its own input**, directly or after passing through another theory. Examples:
  α extracted from g − 2 can't be an input for Q8; η from deuterium through nucleosynthesis can't be an input
  for K4; the Rydberg constant can't be an input for hydrogen lines; a halo fitted to NGC 3198 can't be an input
  for G9.

### 1.4 Labels (what the score page shows)

Already drafted in the uncommitted Basic.lean and sound: `Evidence.established` → fit **Not yet in Lean**
(needs `origin`, the literature source), and `Evidence.input` → fit **Input**. Keep both. Add one more and fix
the reading of two:

| Fit label | Meaning | Counts | New? |
|---|---|---|---|
| Derived | met: typed proof (and, for form D, the runner's input checks) | yes | as now |
| **Not yet in Lean** | **true of the theory**, derived in the published literature (`origin` says where), not formalized here | no | drafted; keep |
| Partly derived | some steps in Lean or checked by script | no | as now |
| **Input** | a measured constant the theory takes as given and does not claim to predict. Neutral colour, not the yellow of a fit. Value and source shown | no | drafted; keep |
| Adapted | made to fit: a parameter or form chosen to match **this target's own measurement**, or a number written in | no | as now; no longer used for honest inputs |
| Unproven | leaned on without proof here | no | as now |
| **Does not apply (refit)** | the theory has no such quantity because the target's number is inferred through another theory's model. The answer must name the raw data it would refit and may give its own number for it | no | **new**: `Evidence.notApplicable` → `Fit.doesNotApply` |
| Not yet | nothing | no | as now |
| **Ruled out** | **the theory gets it wrong**: it predicts something outside the window | no | as now |

- **Input versus forced fit.** Input: the constant is measured independently of the target and declared up front
  (α for the Standard Model's N1). Adapted/forced fit: the number was chosen to make this target pass (a halo
  fitted to the one rotation curve G9 asks about). The runner can tell part of this itself: an input whose
  `quantity` is in the target's `own` list makes the target Adapted, not Input.
- **Does not apply** is allowed only on targets whose `via` says *inferred through …* (the list is in section 4:
  G4, G7, K2, K5, K6, N5, M12, T4's rate). It is never allowed on a raw target.
- **How scores show "inputs needed".** The headline becomes four figures, in this order:
  `Met m of 58 · true but not yet in Lean t · inputs needed k · ruled out r`. Under it, the declared inputs as a
  table (name, value ± sigma, source, which targets use it), and the N family under the heading "Numbers no
  theory yet predicts; taking one as an input is not a failure". Only **m** is the score. **k** is the count of
  distinct declared `Input`s, plus targets answered `input`.
- A W page in the tree stays draft; nothing here changes that convention (it is the other repo's).

### 1.5 What this does to Run.lean (for the applying agent)

- `Goal.isNumber` stays the test for form D. Targets moved to form W lose their `.interval` and become `.words`
  with the window inside the Lean statement, so they are no longer capped.
- `Target` gains `form : S | W | D` for the page, and `via` uses three fixed openings: `raw:`, `inferred
  through <theory>:`, `bound:`.
- `fitOf`: a `proved` form-D answer whose formula uses an `own` input shows Adapted; `input` shows Input;
  `notApplicable` on a target whose `via` does not start `inferred` shows as Not yet with a flag.
- examples/DerivedNumber.lean stays as the scorer's trap test; its G3 range changes with section 4.

---

## 2. Cross-family conflicts, each with its fix

**2.1 What a "kind" is (M9 against F2; also M1, M4, M10, M2).** Reviewers M and GF agree on the clash; M
proposes a `composite` flag, GF a `mirror` map. Settled:

- A **kind is a whole particle, both handednesses together** (M9's doc-comment already says so). The pieces
  `leftHanded` and `rightHanded` on kinds are removed.
- New piece `composite : Kind → Prop`. Elementary means `¬ composite k`. The proton, the positronium ion and
  every hadron are composite kinds. M9's "only three" and F5's coupling clause quantify over elementary kinds;
  M1, M4, M10 keep composites.
- Handedness lives in two coupling pieces, replacing `weakCharge` for F2: `weakL, weakR : Kind → sc.S`, the
  strength with which the **charged** weak force (the W) acts on the kind's left-handed and right-handed part.
  GF's `mirror` is not needed.
- For decays (M2), a kind that decays must be one with a single lifetime (K-short, not K⁰): said in the kit
  comment; M2 now asks only for *some* kind, so a sheet that lists K⁰ is no longer failed by it.

**2.2 F2 against M8 (handedness against antiparticles).** With 2.1, antiparticles swap hands:
`weakL (anti k) = weakR k ∧ weakR (anti k) = weakL k`. F2 asks that no kind couples through both hands and
some kind couples through one. A right-handed positron coupling is then consistent, and M8's "every kind has an
antikind" no longer collides with F2. F2's words change to "the **charged** weak force" (the Z does act on
right-handed electrons: GF is right).

**2.3 F4 against G6 (spin-1-only carriers against spin-2 waves, and the Higgs).** F4's "every carrier has spin
1" becomes "every carrier has whole spin" (`spin2 k % 2 = 0`), with spin 1 asserted only for the carriers
actually seen: the photon, a charged massive one and a neutral massive one. A graviton or the Higgs may be a
carrier without breaking F4.

**2.4 F3 and M10 (string breaking).** M and GF agree: M10's "the energy to pull a quark pair apart passes any
bound" is not observed and is false in QCD with light quarks. The clause is deleted and the piece
`separationEnergy` leaves the kit. F3 is restricted to a window of scales (a factor 1000) where the fall is
measured. "Strengthens at long range" leaves F3's words; confinement is M10's, stated as what is seen: nothing
coloured exists alone.

**2.5 F5 against M1/M10 (protons are spin-½ kinds whose mass is not a Higgs coupling).** F5's coupling clause
quantifies over `¬ composite k ∧ charge k ≠ 0 ∧ spin2 k = 1` only (neutrino masses are left out: their origin
is open). The Higgs mass number moves to the N family as N6 (section 4.9), because every established theory
takes it as an input.

**2.6 T2 against T4.** As written they are jointly provable only because `entropy` is unrelated to `step`
(QT's finding, compiled in audit/lean/Degen.lean). Settled: both are about the **same** `Micro` and `step`.
T4 asks that `step` can be undone. T2 is about a coarse description `cell : Micro → Cell` of that same
evolution and is start-anchored (the coarse entropy is never below its starting value and rises), which is a
theorem for any undoable step on a finite state space, so a reversible theory can prove both. `entropy` as a
free function leaves the kit. T1 merges into T2.

**2.7 G2 against G9, K2 and N5.** G2's limit r → ∞, uniform in the masses, is unmeasured, false of general
relativity (for any R some mass has a horizon bigger than R), false with a cosmological constant, and false of
any modified-gravity answer to G9. G2 becomes a **band** statement over the tested regime, with the theory
choosing the band and an acceleration range inside it (section 4.3). Then G9 may be met by unseen matter or by a
changed law, and K2/N5 are untouched.

**2.8 Q8 against N1 (α as data).** In QED the electron's g is computed from α, and the sharpest α comes from g.
Settled: N1's `own` is every measurement of α. Q8's `own` is g, a_e, and "α from g − 2"; α from atom recoil is
an allowed input. The Standard Model's honest sheet reads N1 **Input**, Q8 **derived given α** (true, not yet in
Lean). Q8 needs the input-sigma rule of 1.2, because the rubidium and caesium α values disagree by 5σ.

**2.9 M12 against K4 (circularity).** The baryon-to-photon ratio has two routes: the CMB through ΛCDM
(6.12 ± 0.04) and deuterium through nucleosynthesis (6.040 ± 0.118), both × 10⁻¹⁰ ✔. K4 is "given η, predict
helium", and nucleosynthesis is K4's own theory. So K4's `own` is `["Y_p", "eta_BBN"]`: its input must be the
CMB value. M12's window becomes the hull of both routes (580 to 628 per 10¹² photons), labelled inferred, with
both raw data sets named.

**2.10 Charge conservation, one owner.** Asked three times (M1, M8, C4) on two unrelated pieces. **C4 owns
it**, restated on the Quanta kit's `becomes`, and every decay is a `becomes` (`ch ∈ decays k → becomes [k] ch`),
so M1 and M8 inherit it without repeating it. M1 drops its charge clause and its electron half (Borexino's
number is C4's). M8 drops its charge-sum clause and keeps annihilation.

**2.11 "Nothing faster than c", said four times (L1, L4, F1, G6).** One owner each for the three different
facts, with cross-references:

- **L1** owns: there is one invariant speed, and speeds compose so as never to pass it.
- **L4** owns: no influence travels faster. It now also asks that light itself is an influence and that boosts
  keep the cone.
- **F1** and **G6** each say only *which waves* travel at that speed, each with its own measured bound
  (light: all frequencies the same; gravitational waves: within −3 × 10⁻¹⁵ and +7 × 10⁻¹⁶ of c ✔). Neither
  restates the limit.

**2.12 Unconnected kit pieces: the one-line ties.** Each tie is added to the goal named in brackets, so no kit
gains a "claim" (kits stay data only).

*Kinematics* (and LC's finding A: replace `speed` and `dist` by `speedSq` and `distSq`, since in 3 + 1
dimensions speeds and distances are square roots and the default numbers are the rationals):

1. interval and frame: `interval d = distSq d − c²·(time d)²` [L2].
2. boosts keep it: `speedSq v < c² → interval (boost v d) = interval d` [L2].
3. clock and boost: `distSq d = 0 → time (boost v d) · clockRate v = time d` [L5].
4. composing and boosts: the w in `boost u ∘ boost v = boost w ∘ R` has `speedSq w = speedSq (add u v)` [L3].
5. influence and boost: `influences d → influences (boost v d)` for v below c [L4].
6. histories and boosts: an allowed history's displacements are boosted by `boost` [L2; one clause linking
   `boostHistory` to `boost` through a new `steps : History → List Disp`].

*Quanta*:

1. pairs: `swap (both s t) = both t s` [M7].
2. mass: `restMass s = mass (kindOf s)` [M7, from M3].
3. decays: `decays k = [] → ∀ t, survival k t = 1` and `ch ∈ decays k → becomes [k] ch` [M1, C4].
4. Bell: `corr` and `aliceProb` are both computed from one `joint : SetA → SetB → Bool → Bool → sc.S` [Q5].
5. spreads: `spreadX`, `spreadP` become the variance of `prob` over a listed set of outcomes with values
   (`outcomes : Obs → List Outcome`, `value : Obs → Outcome → sc.S`) for two named observables [Q9].
6. light: the wave speed is fixed by the two force constants, `waveSpeed w ² · km = ke` with `km` the magnetic
   constant from a new piece `ampere` (force per length between currents) [F1].
7. hydrogen: Q7's window is on `hydrogenLevel` itself, not on `predict` [Q7].
8. evolution: `step : State → State` in Quanta is the same map as Thermo's when a theory fills both
   (`Micro := State`) [T4, kit comment].

*Thermo*: `entropy` and `record` as free functions are removed. `cell : Micro → Cell`, a finite list `micros`,
and the coarse spread computed from them in Goals.lean [T2]. `eraseHeat` stays a declared function (README
already says a theory can write ln 2 in; this weakness is kept and stated).

*Cosmos*:

1. one H: the H of the Hubble law is the growth rate of `scale` at `now` [K1].
2. stretch: the observed slowing of a distant event equals `scale now / scale t` [K1, new piece `stretch`].
3. bend: K2's convexity uses the same H [K2].
4. Wien: the spectrum depends on frequency over temperature only, `occupancyT (λ·T) (λ·ν) = occupancyT T ν`,
   which ties the blackbody shape to `afterglowTemp` [K3].
5. growth: `contrast t / contrast t₀ ≈ scale t / scale t₀` in the matter era [K5].
6. flatness: the triangle excess is bounded in units of `(H·L/c)²`, the same H [K6].

*Gravity*:

1. fall and pull: new `accel : Body → Start → sc.S`, and for a body of mass m at distance r from mass M,
   `accel = pull m M r / m` in the band [G1, G2].
2. potential and pull: a place at distance r from mass M has `potential = −G·M/r` in the band, the same G [G5].
3. waves: `waveSpeed` against `Constants.c` with the measured bound [G6].

*Conserved*: `evolve` is a flow, `evolve (s + t) x = evolve s (evolve t x)` for s, t ≥ 0 [C1 to C3]. Charge
moves to Quanta (2.10), so `chargeOf` leaves this kit.

**2.13 Exact universal clauses where only a bound exists.** Each becomes a windowed clause that an exact
theory still proves. The principle is recorded in each target's "Measured" text as "tested to X; exactness is
sufficient, not required".

| Target | Exact clause today | Becomes |
|---|---|---|
| G1 | all bodies fall along the same path | accelerations agree within 7 × 10⁻¹⁵ ✔ |
| G6 | `waveSpeed = c` | within −3 × 10⁻¹⁵, +7 × 10⁻¹⁶ of c ✔ |
| F1 | every wave moves at c | within 10⁻⁸ of c (conservative; tighter bounds exist, not verified here) |
| L1 | c + slower = c exactly | kept exact as the null result it is, plus a windowed composition clause (Fizeau) |
| L2 | boosts keep the interval exactly | kept exact (sufficient form); the note gives the tested level (10⁻¹⁸, R). A preferred-frame theory inside the bound answers through L2's optional two-way-speed clause when the kit gains that piece |
| L4 | no influence outside the cone | `distSq d ≤ (1 + 10⁻⁸)·c²·time d²` (SN 1987A: 2 × 10⁻⁹ ✔) |
| L5 | r²c² = c² − v² | within 5 × 10⁻⁹ at 0.338c (R) |
| M1 | baryon number exactly conserved in decays | a lifetime bound |
| M2 | exactly memoryless | within tolerance over the tested window |
| M4 | free charges exact multiples of e | within 10⁻²¹ e ✔ |
| M8 | equal masses exactly | within the measured tolerances |
| M9 | no fourth copy at any mass | none below the searched mass |
| Q5 | S² ≤ 8 for all settings | kept, worded "never seen exceeded; tested at 2.82759 ± 0.00051" |
| T3 | ln 2 to four figures | the measured 0.71 ± 0.03 |
| T4 | exactly undoable | kept exact (sufficient form) with "Does not apply (refit)" open to a theory with loss below the bound |
| C1 to C4 | totals exactly constant | kept exact: these are null results over every process measured and the correct theories have them exactly. Bounds recorded |
| K3 | even to 2 parts in 10⁴ for every pair | 1 part in 10³ (the real sky's extremes exceed 2 in 10⁴; KN) |

---

## 3. Number verification

Rule for the "window" column: value ± 2σ (stat and syst in quadrature), rounded outward; a published bound for
one-sided results; the hull for two routes. "Raw / inferred" says whether another theory sits between the data
and the number.

### 3.1 Confirmed today (✔ by me, R by a reviewer)

| # | Quantity | Value and uncertainty | Source | Raw or inferred | Window to use |
|---|---|---|---|---|---|
| 1 | Electron lifetime, e → νγ | > 6.6 × 10²⁸ yr, 90% CL, 408 live days ✔ | Borexino, [arXiv:1509.01223](https://arxiv.org/pdf/1509.01223); PDG 2025 [lepton table](https://pdg.lbl.gov/2025/tables/rpp2025-sum-leptons.pdf) ✔ | raw (one assumed mode) | bound (C4, text only) |
| 2 | Proton partial lifetime | τ/B(e⁺π⁰) > 2.4 × 10³⁴ yr; (μ⁺π⁰) > 1.6 × 10³⁴ yr; p → invisible > 9 × 10²⁹ yr, 90% CL ✔ | PDG [baryon table](https://ccwww.kek.jp/pdg/2024/tables/rpp2024-sum-baryons.pdf); Super-K [arXiv:2010.16098](https://arxiv.org/abs/2010.16098) R | raw | M1 uses 9 × 10²⁹ yr for the total lifetime (the weakest, so no data-consistent theory is failed); the channel bounds are quoted |
| 3 | \|q_p + q_e\|/e; neutron charge | < 1 × 10⁻²¹; (−0.2 ± 0.8) × 10⁻²¹ e ✔ | PDG baryon table (as above) | raw | 10⁻²¹ e (M4) |
| 4 | Free fractional charge | < 1.17 × 10⁻²² per nucleon, 95% CL R | [hep-ex/0204003](https://arxiv.org/abs/hep-ex/0204003) | raw | text (M4, M10) |
| 5 | Neutron 4π period | 62 ± 2 G R | Werner et al. 1975 ([paper](https://faculty.cst.temple.edu/~tuf43817/PHYS5701/PhysRevLett.35.1053.pdf)) | raw | text (M5) |
| 6 | Antiproton/proton charge-to-mass | −(q/m)_p/(q/m)_p̄ = 1.000000000003(16) ✔ | BASE, [Nature 601, 53](https://www.nature.com/articles/s41586-021-04203-w) | raw | ±3.2 × 10⁻¹¹ (M8) |
| 7 | Lepton masses | e 0.51099895000(15), μ 105.6583755(23), τ 1776.93(9) MeV ✔ | PDG 2025 lepton table | raw (trap ratios; τ threshold scans) | text (M9) |
| 8 | Muon mean life | 2.1969811(22) × 10⁻⁶ s ✔ | PDG 2025 lepton table | raw | text (M2) |
| 9 | Fourth charged lepton | m > 100.8 GeV, 95% CL (decaying to νW) ✔ | PDG 2025 lepton table | near raw | M9 closure below 56 × m_τ (100.8/1.77693 = 56.7, rounded down) |
| 10 | Light neutrino kinds | 2.996 ± 0.007 (Standard Model fit to LEP-SLC); 2.92 ± 0.05 direct ✔. 2.9963 ± 0.0074 R | PDG 2025 lepton table; [arXiv:1912.02067](https://arxiv.org/abs/1912.02067) | inferred through the Standard Model's Z line shape | 2.982 to 3.010 (candidate M13 only) |
| 11 | W → τν / W → μν | 0.992 ± 0.013 ✔ | ATLAS, [Nature Phys. 17, 813](https://link.springer.com/article/10.1038/s41567-021-01236-w) | raw (ratio of rates) | M9 universality tolerance: couplings equal within 2.6% in rate (1.3% in coupling) |
| 12 | Proton charge radius | 0.84075 ± 0.00064 fm R (CODATA 2022; PDG 2024 table still prints 0.8409 ± 0.0004 ✔, the muonic value) | [pdgLive](https://pdglive.lbl.gov/view/S016CR) | inferred through QED bound-state theory | 0.83947 to 0.84203, so **8394 to 8421** (10⁻⁴ fm) |
| 13 | Electron size | < 2.8 × 10⁻¹⁹ m, 95% CL R | [hep-ph/0002172](https://arxiv.org/abs/hep-ph/0002172) | inferred through a form-factor model | text (M9: the electron is not composite) |
| 14 | Baryons per photon | CMB 6.12 ± 0.04; light elements 6.040 ± 0.118 (× 10⁻¹⁰) ✔ | PDG 2025 [nucleosynthesis review](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-bbang-nucleosynthesis.pdf) | inferred (ΛCDM; nucleosynthesis) | hull: **580 to 628** per 10¹² photons |
| 15 | Primordial helium | Y_p = 0.245 ± 0.003 ✔ (LBT 2026: 0.2458 ± 0.0013 R) | PDG 2025 review (as above); [arXiv:2601.22238](https://arxiv.org/abs/2601.22238) | inferred through emission-line physics, **not** through nucleosynthesis | **2390 to 2510** (10⁻⁴), unchanged |
| 16 | Primordial deuterium | D/H = (25.08 ± 0.29) × 10⁻⁶ ✔; (2.527 ± 0.030) × 10⁻⁵ ✔ | PDG 2025 review; Cooke et al. [arXiv:1710.11129](https://arxiv.org/abs/1710.11129) | raw (quasar absorption) | text (M12, K4) |
| 17 | Exponential decay tested | ⁵⁶Mn from about 0.3 to about 45 half-lives (the paper's conclusion says 43), "consistent with purely exponential behavior" ✔ | Norman et al. 1988, [eScholarship copy](https://escholarship.org/content/qt5568p03n/qt5568p03n.pdf?t=p0fvvd) | raw | span: **40 half-lives**. Tolerance: see 3.2 |
| 18 | Third-order interference | κ = (0.0 ± 1.8) × 10⁻³ single photons; (0.0 ± 3.1) × 10⁻⁵ classical light R | Kauten et al., [arXiv:1508.03253](https://arxiv.org/abs/1508.03253) | raw | \|κ\| ≤ 3.6 × 10⁻³ (Q3) |
| 19 | Network-game score | 8.09(1) and 7.83(3) R | [arXiv:2103.08123](https://arxiv.org/abs/2103.08123), [arXiv:2201.04177](https://arxiv.org/abs/2201.04177) | raw | text (Q5, after the Q4 merge) |
| 20 | CHSH | 2.82759 ± 0.00051 (fair sampling assumed) R; loophole-free 2.42 ± 0.20, 245 trials ✔ | Poh et al. [arXiv:1506.01865](https://arxiv.org/abs/1506.01865); Hensen et al. [arXiv:1508.05949](https://arxiv.org/abs/1508.05949) | raw | best CHSH value in 2.8266 to 2.8286 (Q5) |
| 21 | Repeated readout | 99.94% fidelity ✔ | Hume et al., [arXiv:0705.1870](https://arxiv.org/abs/0705.1870) | raw | text (Q6) |
| 22 | Hydrogen 1S–2S | 2 466 061 413 187 035 (10) Hz R | Parthey et al., [arXiv:1107.3101](https://arxiv.org/abs/1107.3101) | raw | text (Q7); it is an Input for every established theory, since the Rydberg constant is fitted to it |
| 23 | Electron g/2 | 1.001 159 652 180 59 (13) R; CODATA a_e = 1.159 652 180 46(18) × 10⁻³ ✔ | Fan et al., [arXiv:2209.13084](https://arxiv.org/abs/2209.13084); [NIST 2022 wall chart](https://www.physics.nist.gov/cuu/pdf/wall_2022.pdf) | raw | **100115965218033 to 100115965218085** (10⁻¹⁴), unchanged |
| 24 | Landauer | 0.71 ± 0.03 kT; control 0.05 ± 0.03 R | Jun et al., [arXiv:1408.5089](https://arxiv.org/abs/1408.5089) | partly inferred (work from the bead's path) | 0.65 to 0.77 kT (T3) |
| 25 | Kaon decoherence | γ = (0.13 ± 0.94 ± 0.42) × 10⁻²¹ GeV R | KLOE-2, [arXiv:2111.04328](https://arxiv.org/abs/2111.04328) | inferred through a decoherence model | −1.93 to +2.19 × 10⁻²¹ GeV (T4 refit answers only) |
| 26 | Light from a moving source | k = (−3 ± 13) × 10⁻⁵ at γ > 45, 31.450 m path ✔ | Alväger et al. 1964, [paper](https://docente.unife.it/guido.zavattini/allegati/alvaeger-pl1964.pdf) | raw | text (L1) |
| 27 | Isotropy of light speed | 9.2 ± 10.7 × 10⁻¹⁹ (95%) R | Nagel et al., [Nat. Commun. 2015](https://www.nature.com/articles/ncomms9174) | raw | text (L2) |
| 28 | Neutrinos from SN 1987A | speed equal to light's within about 2 × 10⁻⁹ ✔ | Longo 1987, [OSTI record](https://www.osti.gov/biblio/5599007) | raw | L4 uses 10⁻⁸ in the squared cone |
| 29 | Time dilation, Li⁺ at 0.338c | within ±2.3 × 10⁻⁹ R | Botermann et al., [ADS](https://ui.adsabs.harvard.edu/abs/2014PhRvL.113l0405B) | raw | 5 × 10⁻⁹ (L5) |
| 30 | Muon ring lifetime | 64.378 ± 0.026 µs ✔ (γ itself: see 3.2) | quoted in [arXiv:2406.05150](https://arxiv.org/pdf/2406.05150) | raw | text (L5) |
| 31 | E = mc² | 1 − Δmc²/E = (−1.4 ± 4.4) × 10⁻⁷ ✔ | Rainville et al., Nature 438, 1096 ([PubMed abstract](https://www.pubmed.gov/16371997/)) | raw | −1.02 to +0.74 × 10⁻⁶ (candidate L7) |
| 32 | Eötvös ratio, Ti against Pt | (−1.5 ± 2.3 ± 1.5) × 10⁻¹⁵ R | MICROSCOPE, [arXiv:2209.15487](https://arxiv.org/abs/2209.15487) | raw | −7.0 to +4.0 × 10⁻¹⁵; Lean uses \|η\| ≤ 7 × 10⁻¹⁵ |
| 33 | 1/r² lab range | holds down to 52 µm (title) ✔ | Lee et al., [arXiv:2002.11761](https://arxiv.org/abs/2002.11761) | raw | text (G2) |
| 34 | Light bending γ | 0.99984 ± 0.00015 R, "cannot be estimated at better than 2 × 10⁻⁴" ✔ | Lambert and Le Poncin-Lafitte, [arXiv:0903.1615](https://arxiv.org/abs/0903.1615) | inferred through the PPN delay model | σ = 2 × 10⁻⁴: bending at the IAU nominal limb 1.75075″ to 1.75145″, **1750750 to 1751450** µas |
| 35 | Cassini delay | γ = 1 + (2.1 ± 2.3) × 10⁻⁵ ✔ | Bertotti et al., [Nature 425, 374](https://ui.adsabs.harvard.edu/abs/2003Natur.425..374B/abstract) | inferred through the PPN delay model | γ − 1 in −2.5 to +6.7 × 10⁻⁵ (candidate) |
| 36 | Mercury | 1 − β = (−2.7 ± 3.9) × 10⁻⁵; modelled relativistic part 42.9799 ± 0.0009″/century R | Park et al. 2017 ([MIT DSpace](https://dspace.mit.edu/entities/publication/376acd74-0228-439d-ba96-2fef07d91acf)) | inferred (ephemeris fit in the PPN framework; the 42.98 is a model output) | 4290 to 4306 kept as an **inherited round window**; see 3.2 |
| 37 | Clock redshift | α = (0.19 ± 2.48) × 10⁻⁵ R | Delva et al., [arXiv:1812.03711](https://arxiv.org/abs/1812.03711) | raw | −4.77 to +5.15 × 10⁻⁵; Lean uses 5.2 × 10⁻⁵ |
| 38 | GW against light | +1.74 ± 0.05 s; speed difference between −3 × 10⁻¹⁵ and +7 × 10⁻¹⁶ of c ✔ | Abbott et al., [arXiv:1710.05834](https://arxiv.org/abs/1710.05834v2) | raw apart from an assumed emission delay | as published (G6) |
| 39 | Binary pulsar B1913+16 | intrinsic Ṗ_b = −(2.398 ± 0.004) × 10⁻¹²; observed −2.423(1); GR −2.40263(5); ratio 0.9983 ± 0.0016; P_b = 0.322997448918(3) d; e = 0.6171340(4); ω̇ = 4.226585(4)°/yr; γ = 4.307(4) ms ✔ | Weisberg and Huang, [arXiv:1606.02744](https://arxiv.org/pdf/1606.02744) | timing raw; the Galactic correction and the masses are inferred | **−2406 to −2390** (10⁻¹⁵), unchanged (G10) |
| 40 | Sgr A* shadow | δ = −0.08 ± 0.09 (VLTI prior), −0.04 +0.09/−0.10 (Keck); ring 51.3 ± 2.0 µas ✔ | EHT Sgr A* Paper VI, [arXiv:2311.09484](https://www.arxiv.org/pdf/2311.09484) | inferred (ring-to-shadow calibration uses GR simulations) | hull: δ in −0.26 to +0.14 (G7; µas window waits on 3.2) |
| 41 | Gravity Probe B | frame dragging −37.2 ± 7.2 mas/yr (GR −39.2); geodetic −6601.8 ± 18.3 (GR −6606.1) ✔ | Everitt et al., [arXiv:1105.3456](https://arxiv.org/abs/1105.3456) | raw | **228 to 516** (0.1 mas/yr), unchanged; geodetic 6565.2 to 6638.4 (candidate) |
| 42 | NGC 3198 | D = 13.8 Mpc; curve traced to about 48 kpc; 151.9 ± 7.7 km/s at 48.2 kpc; highest point 161.0 ± 4.3 at 14.1 kpc ✔ (table headers garbled in my read: re-check the two rows) | Karukes et al., [arXiv:1503.04049](https://arxiv.org/pdf/1503.04049.pdf) | raw (21 cm Doppler plus inclination) | last-point speed **137 to 167** km/s |
| 43 | Muon decay shape | ρ = 0.74979 ± 0.00026, δ = 0.75047 ± 0.00034 ✔ (GF's 0.74977 and 0.75049 are TWIST's own; use PDG) | PDG 2025 lepton table | raw (general four-fermion fit) | ρ 0.74927 to 0.75031; δ 0.74979 to 0.75115 (F2 text) |
| 44 | Strong coupling | α_s(M_Z) = 0.1180 ± 0.0009 ✔ | PDG 2025 average ([Dec 2025 slides](https://indico.cern.ch/event/1536930/contributions/6782347/attachments/3195078/5687473/alpha_s-2025_PDG_202512.pdf)) | inferred through QCD | text (F3) |
| 45 | τ hadronic ratio | R_had = 3.6343 ± 0.0082 ✔ (GF's 3.636 corrected) | [HFLAV 2022](https://hflav-eos.web.cern.ch/hflav-eos/tau/winter-2022/Be_univ_and_Rtau.html) | raw (ratio of rates) | 3.618 to 3.651 (F3 text) |
| 46 | Z hadronic ratio | Γ(had) = 1744.4 ± 2.0 MeV, Γ(ℓℓ) = 83.984 ± 0.086 MeV, so 20.77 ± 0.03 ✔ (LEP's own 20.767 ± 0.025: ✗) | PDG 2025 [gauge and Higgs table](https://ccwww.kek.jp/pdg/2025/tables/rpp2025-sum-gauge-higgs-bosons.pdf) | raw (ratio of rates) | 20.71 to 20.83 (F3 text) |
| 47 | W, Z, photon | m_W = 80.3692 ± 0.0133, m_Z = 91.1880 ± 0.0020 GeV; photon mass < 10⁻¹⁸ eV ✔ | PDG 2025 gauge table | raw | m_W/m_Z = 0.88136 ± 0.00015 (my arithmetic): 0.88106 to 0.88166 (F4 text) |
| 48 | Higgs | m_H = 125.20 ± 0.11 GeV, J = 0; κ_F = 0.94 ± 0.05, κ_V = 1.023 ± 0.026; ττ 0.91 ± 0.09, bb 0.99 ± 0.12, μμ 1.21 ± 0.35 ✔ | PDG 2025 gauge table | mass raw; κ inferred through the Standard Model's rate formulas | m_H/m_Z = 1.37299 ± 0.00121: **137057 to 137541** (10⁻⁵) (N6) |
| 49 | Expansion, the fact | time-dilation exponent b = 1.003 ± 0.005 (stat) ± 0.010 (sys), 1504 supernovae, 0.1 ≲ z ≲ 1.2 ✔ (KN quoted the statistical error only) | DES, [arXiv:2406.05050](https://arxiv.org/abs/2406.05050) | raw | b in 0.981 to 1.025 (K1) |
| 50 | H0 | 73.04 ± 1.04 ✔; 73.50 ± 0.81 R; Planck through ΛCDM 67.4 ± 0.5 ✔; TRGB 70.39 ± 1.22 ± 1.33 ± 0.70 ✔ (KN's "69.96 ± 1.05" is not what the abstract gives) | [arXiv:2112.04510](https://arxiv.org/abs/2112.04510), [arXiv:1807.06209](https://arxiv.org/abs/1807.06209), [arXiv:2408.06153](https://arxiv.org/abs/2408.06153) | ladder raw; CMB inferred | **no window**: disputed |
| 51 | Deceleration | q0 = −0.51 ± 0.024 ✔ | Riess et al., arXiv:2112.04510 | inferred (a kinematic fit with the next term fixed) | −0.558 to −0.462; text only (K2) |
| 52 | CMB temperature | 2.72548 ± 0.00057 K ✔ | Fixsen 2009, [arXiv:0911.1955](https://arxiv.org/abs/0911.1955) | raw | Input, not a goal (K3) |
| 53 | Acoustic scale | 100 θ* = 1.0411 ± 0.0003 ✔ | Planck 2018 VI abstract | near raw (peak positions) | 1.0405 to 1.0417 (K6 raw data, named) |
| 54 | α | CODATA 2022 137.035999177(21) ✔; caesium 137.035999046(27) ✔; rubidium 137.035999206, 81 parts per trillion, so ±0.000000011 ✔ | NIST wall chart; [arXiv:1812.04130](https://arxiv.org/abs/1812.04130); [CNRS note on Morel et al. 2020](https://www.cnrs.fr/en/french-team-has-improved-measurement-fundamental-physical-constant) | near raw (recoil plus the Rydberg constant) | hull: **137035998992 to 137035999228** (10⁻⁹) |
| 55 | m_p/m_e | 1836.152673426(32) ✔ | NIST wall chart (CODATA 2022) | lightly inferred (bound-electron QED) | **1836152673362 to 1836152673490** (10⁻⁹) |
| 56 | m_μ/m_e | 206.7682827(46) ✔ | NIST wall chart | inferred through QED (muonium) | **2067682735 to 2067682919** (10⁻⁷) |
| 57 | G | 6.67430(15) × 10⁻¹¹ ✔; N4 at that value = 8.0936 × 10⁻³⁷ (my arithmetic) | NIST wall chart | raw | **8090 to 8096** (10⁻⁴⁰) kept; see 3.2 for the scatter figures |
| 58 | Λ in Planck units | 2.85 × 10⁻¹²² (Planck 67.4, 0.685) to 3.42 × 10⁻¹²² (73, 0.70), my arithmetic from ✔ inputs | Planck 2018 VI; SH0ES | inferred through a Friedmann model with a constant | **200 to 400** (10⁻¹²⁴) kept |
| 59 | Contextuality | 5.46 ± 0.04 against a non-contextual bound of 4 (quantum theory: 6) ✔ | Kirchmair et al., [arXiv:0904.1655](https://ar5iv.labs.arxiv.org/html/0904.1655) | raw | ≥ 5.38 (candidate) |
| 60 | Muon g − 2 | Fermilab, all runs: 1 165 920 705 (148) × 10⁻¹²; world average 1 165 920 715 (145) × 10⁻¹² ✔ | Fermilab final report, [arXiv:2606.17323](https://arxiv.org/pdf/2606.17323) | raw | 1165920425 to 1165921005 (10⁻¹²) (candidate) |

### 3.2 Not confirmed today (✗): these may not set a Lean window yet

| Quantity (claimed value) | Where it would go | What to do until someone opens the source |
|---|---|---|
| Coulomb exponent q = (2.7 ± 3.1) × 10⁻¹⁶ (Williams, Faller and Hill 1971). Three pages I opened did not show the figure; the repo already quotes it | F1 | F1's Lean uses a provisional band tolerance (3 × 10⁻¹⁵ per decade of distance, from q's 2σ). Mark **provisional**; confirm at [doi:10.1103/PhysRevLett.26.721](https://doi.org/10.1103/physrevlett.26.721) |
| Fizeau drag in water 0.434 ± 0.02 (Michelson and Morley 1886) | L1 | L1's composition window (0.41 to 0.46 at u ≈ 0.75c) is **provisional**. Einstein's rule gives 1 − 1/n² = 0.4375 |
| Norman 1988's numerical limits on non-exponential terms (my read: about 0.007 to 0.035, table garbled) | M2 | M2 uses tolerance 1/20 (looser than every limit I could read), **provisional** |
| Muon ring γ = 29.327(4) and the 0.1% agreement (Bailey 1977) | L5 | text only; L5's window is Botermann's |
| Brecher 1977, k < 2 × 10⁻⁹ | L1 | text only, marked unconfirmed |
| Herrmann 2009 (10⁻¹⁷), Sanner 2019 (10⁻²¹), Fermi GRB 090510 | L2 | text only (a general page confirms "10⁻¹⁷ level" for resonators) |
| Hydrogen 2P fine-structure interval ≈ 10,969 MHz | L6 (merged) | not used |
| Hydrogen 1S–3S = 2 922 743 278 665.79(72) kHz (Grinin et al. 2020, my recall) | Q7 | Q7 uses the coarse Rydberg-series tolerance (10⁻⁴). With this figure the ratio to 1S–2S is 1.18518674, 1.3 × 10⁻⁶ above 32/27; a tight window waits on the source |
| Bartlett and Van Buren 1986, 4 × 10⁻¹²; Beth 1936, 10% | C2, C3 | text only |
| Rauch 1975, 704 ± 38° | M5 | text only |
| VIP-2 exclusion bound: the 2022 paper's abstract gives β²/2 ≤ 6.8 × 10⁻⁴² but its body gives 10⁻⁴³ and 10⁻³¹ under different models ([paper](https://www.mdpi.com/2073-8994/14/5/893)) | M6 | cite as "below about 10⁻³¹ to 10⁻⁴², depending on the model"; no number |
| Jeltes 2007; Hong–Ou–Mandel 1987; Anderson 1995; DeMarco and Jin 1999; Tonomura 1989; Bach 2013; Guerlin 2007; Wang 2002; Bérut 2012 | M6, M7, Q2, Q6, T2, T3 | citations only (no number taken from them) |
| R in e⁺e⁻ → hadrons (about 3.9 at 30 to 40 GeV) | M10 | no number; M10 stays structural |
| Z invisible over leptonic width 5.943 ± 0.016 (LEP). PDG 2025's widths give 5.945 ± 0.019 by my division, but after the 2020 luminosity correction N_ν moved to 2.996, which implies about 5.966. The figures conflict | candidate M13 | use N_ν = 2.996 ± 0.007 (✔) if M13 is added; no ratio |
| Shapiro et al. 2004, γ = 0.99983 ± 0.00045 | G3 | G3's window is from Lambert (✔). If Shapiro's error is preferred the window widens to 1750300 to 1751900 µas |
| "42.98 ± 0.04″/century" for Mercury: no traced source (GF); Clemence's 574.10 ± 0.65 total | G4 | window 4290 to 4306 stays as an inherited round figure, labelled so. Tighten only from a traced figure |
| 1/r² band tolerances between 10⁸ and 10¹² m (Adelberger et al. 2003) | G2 | G2 uses 1/100 across the band, **provisional** and deliberately loose |
| Herrmann 2018 redshift (4.5 ± 3.1) × 10⁻⁵ | G5 | not used; Delva's is the window |
| Sgr A* mass 4.3 × 10⁶ M☉ and distance 8.28 kpc (GRAVITY) | G7 | G7's µas window can't be computed yet. **G7 stays a words-only target with its goal marked provisional** until these two givens are confirmed |
| SPARC V_flat = 150.1 ± 3.9 km/s for NGC 3198; 0.13 dex scatter (McGaugh 2016) | G9 | G9 uses Karukes' last point (✔) |
| Rosa and Dorsey 1907, 1 part in 10⁴ | F1 | text only; F1's wave tie is exact (see 4.2) |
| SLD A_LR = 0.1514 ± 0.0022; Goldhaber helicity −1.0 ± 0.3 | F2 | text only |
| α_s(m_τ) ≈ 0.31; lattice string breaking near 1.2 fm | F3, M10 | text only |
| Planck Ω_k = 0.0007 ± 0.0019 (not in the abstract I read); PR4 −0.012 ± 0.010; DESI 0.0023 ± 0.0011 R | K6 | K6 uses the bound \|Ω_k\| ≤ 0.01, which all of them sit inside |
| FIRAS deviations under 50 ppm, \|y\|, \|μ\| limits; dipole 3362.08 ± 0.99 µK; sky rms about 113 µK and extremes near ±550 µK (KN's own sum) | K3 | K3's evenness bound becomes 1 part in 10³ (safe on KN's estimate), **provisional** until checked against the Planck map's minimum and maximum |
| fσ8 ≈ 0.45 ± 0.04; S8 0.74 to 0.86 | K5 | K5's 10% tolerance is **provisional** |
| Pantheon+ H0·d_L/c at z = 0.5 | K2 | not used |
| EMPRESS 0.2370; Izotov 0.2551 | K4 | text only |
| G experiments' extremes 6.67191 and 6.67554 × 10⁻¹¹ | N4 | they give 8.0907 and 8.0951 × 10⁻³⁷ (my arithmetic), inside 8090 to 8096. Window kept; the two figures marked unconfirmed in the text |
| Standard Model g/2 predictions from each α (…180 25(10), …181 61(23)) | Q8 note | say only "limited by α; the two α measurements disagree by 5σ" |
| Proton mode-independent lifetime; electron disappearance bound | M1, C4 | M1 uses the ✔ invisible-mode figure |
| LIGO area-law significance; M87* ring 42 ± 3 µas | G7 | text only |

---

## 4. The final target list

For each id: verdict · new plain words · measured result · who explains it · Lean. `own` is given for form D.

### 4.1 Matter and particles

**M1. RESTATE (form W).** Reviewers: M says restate; LC says C4 should own charge. Both applied.
- Words: "Ordinary matter lasts. The proton has never been seen to decay."
- Measured: no proton decay; partial lifetime to e⁺π⁰ above 2.4 × 10³⁴ yr, to anything invisible above
  9 × 10²⁹ yr (90% CL). raw: Super-Kamiokande 2020; PDG.
- Explained by: the Standard Model (baryon number is conserved in every decay). True, not yet in Lean.
- Lean (needs `Constants.year`, the length of a year in the theory's time unit, and the decay tie of 2.12):
  ```lean
  def M1 (cs : Constants sc) (q : Quanta sc) : Prop :=
    0 < cs.year ∧ (∀ k, 0 ≤ q.mass k) ∧
    (∀ k ch, ch ∈ q.decays k → (ch.map q.mass).sum < q.mass k) ∧      -- decays go downhill
    (∀ k, q.decays k = [] → ∀ t, q.survival k t = 1) ∧                 -- tie
    (∃ k ch, ch ∈ q.decays k ∧ q.baryon k ≠ 0) ∧                       -- some baryon kind does decay
    ∃ p, q.free p ∧ q.baryon p ≠ 0 ∧
      ∀ t, 0 ≤ t → 1 - t / (ofInt (9 * 10^29) * cs.year) ≤ q.survival p t
  ```
  An exponential with lifetime τ satisfies the last line exactly when τ ≥ 9 × 10²⁹ yr, and "never decays"
  satisfies it outright.

**M2. RESTATE (form W).** The established theory fails today's goal (exact memoryless decay for every kind).
- Words: "Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far
  as it has been followed."
- Measured: ⁵⁶Mn decay is exponential from about 0.3 to about 45 half-lives. raw: Norman et al. 1988. The
  neutron-lifetime dispute leaves the row (it was the wrong backing). Departures are known very early and very
  late (Wilkinson 1997; Rothe 2006) and quantum theory predicts them.
- Explained by: quantum mechanics (Gamow 1928; Weisskopf and Wigner 1930). True within the window, not yet in
  Lean.
- Lean: M.md's sketch with n ≤ 40 and `tol = 1/20` (provisional, 3.2):
  ```lean
  def M2 (q : Quanta sc) : Prop :=
    ∃ k τ, q.decays k ≠ [] ∧ 0 < τ ∧ q.survival k 0 = 1 ∧ q.survival k τ < 1 ∧ 0 < q.survival k τ ∧
      (∀ t s, 0 ≤ t → t ≤ s → q.survival k s ≤ q.survival k t) ∧
      ∀ n : Nat, n ≤ 40 → Near (q.survival k (ofInt (n + 1) * τ)) (q.survival k τ * q.survival k (ofInt n * τ))
                                (q.survival k τ * q.survival k (ofInt n * τ) / 20)
  ```

**M3. MERGE into M7.** Its main clause is true by definition and "a few discrete kinds" was never in the Lean.
`restMass s = mass (kindOf s)` rides in M7. The measured masses are N2 and N3.

**M4. RESTATE (form W, light).**
- Words: "Every particle that exists alone carries a whole number of electron charges."
- Measured: \|q_p + q_e\| < 10⁻²¹ e; neutron charge (−0.2 ± 0.8) × 10⁻²¹ e; no free fractional charge above
  1.17 × 10⁻²² per nucleon. raw.
- Explained by: the Standard Model with its hypercharges chosen (the sheet's label stays "adapted").
- Lean: `∃ e, 0 < e ∧ (∀ k, q.free k → ∃ n : Int, Near (q.charge k) (ofInt n * e) (e / ofInt (10^21))) ∧
  ∃ k, q.free k ∧ q.charge k ≠ 0`. The "thirds" clause moves to M10.

**M5. KEEP (form S).** Lean as now. Sources: Werner et al. 1975 (62 ± 2 G, the 4π period), Rauch et al. 1975.
Explained by quantum mechanics; met in Lean on its sheet. Kit comment to add: the turn is declared, not built
from a family of rotations.

**M6. KEEP (form S).** Lean as now. Sources change to Jeltes et al. 2007 (bosons bunch, fermions antibunch, one
apparatus) and VIP-2 (no number, 3.2). Explained by relativistic field theory (spin and statistics); an added
rule in plain quantum mechanics.

**M7. RESTATE (form S), takes M3's clause.**
- Words: "Particles of one kind are identical: swapping two changes nothing measurable, and they share one
  mass."
- Measured: two identical photons at a beam splitter never leave by different ports (Hong, Ou and Mandel 1987);
  Bose–Einstein condensation and Fermi gases. raw.
- Explained by: quantum mechanics and field theory. True, not yet in Lean.
- Lean: M.md's sketch (swap tied to `both`; observables blind to the order for one kind; rest mass is the
  kind's mass; some pair of one kind exists; observables not all constant).

**M8. RESTATE (form W, light).** M says keep with trims; the conflicts in 2.10 and 2.13 make the trims required.
- Words: "Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate
  into light."
- Measured: antiproton and proton charge-to-mass ratios agree to 16 parts per trillion (BASE 2022). raw.
- Explained by: relativistic quantum field theory (CPT theorem); QED for annihilation. True, not yet in Lean.
- Lean: `(∀ k, q.anti (q.anti k) = k ∧ q.charge (q.anti k) = -q.charge k ∧ q.baryon (q.anti k) = -q.baryon k ∧
  q.spin2 (q.anti k) = q.spin2 k) ∧ (∀ k, q.free k → Near (q.mass (q.anti k)) (q.mass k) (q.mass k / ofInt (10^8))) ∧
  (∀ k, q.free k → q.baryon k ≠ 0 → q.charge k ≠ 0 →
     Near (q.mass (q.anti k)) (q.mass k) (32 * q.mass k / ofInt (10^12))) ∧ q.charge q.photon = 0 ∧
  ∃ k, q.charge k ≠ 0 ∧ 0 < q.mass k ∧ q.becomes [k, q.anti k] [q.photon, q.photon]`.
  The photon-mass clause and the charge-sum clause leave (F1 and C4 own them). The 10⁻⁸ for all free kinds is a
  deliberately loose round figure; only the proton-like clause is a measured window.

**M9. RESTATE (form S).**
- Words: "Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV."
- Measured: e, μ, τ at 0.51099895, 105.6583755 and 1776.93 MeV; equal couplings (W → τν over W → μν =
  0.992 ± 0.013); no further charged lepton below 100.8 GeV (95% CL); the electron shows no size down to
  2.8 × 10⁻¹⁹ m. raw, except the last (form-factor model).
- Explained by: nobody. The Standard Model puts three in by hand (its sheet stays "adapted").
- Lean: as now, with `weakL` in place of `weakCharge`, the three kinds `¬ composite`, and the closure
  restricted: `∀ k, ¬ q.composite k → q.charge k = q.charge e → q.spin2 k = 1 → q.baryon k = 0 →
  q.colourless k → q.mass k < 56 * q.mass τ → k = e ∨ k = μ ∨ k = τ`. Universality with tolerance:
  `Near (q.weakL μ) (q.weakL e) (13 * q.weakL e / 1000)` and the same for τ.

**M10. RESTATE (form S).**
- Words: "Quarks are never seen alone: everything that exists alone is colourless, and quarks carry thirds of
  the electron's charge."
- Measured: no free fractional charge (< 1.17 × 10⁻²² per nucleon); collisions make jets. raw. The reading
  "three colours, charges in thirds" is through the quark model and is labelled so.
- Explained by: QCD (confinement shown on the lattice, unproved). True, not yet in Lean.
- Lean: `(∃ k, q.free k) ∧ (∀ k, q.free k → q.colourless k) ∧ (∃ k, q.quark k) ∧ (∀ k, q.quark k →
  ¬ q.colourless k) ∧ ∃ e, 0 < e ∧ (∀ k, q.quark k → ∃ n : Int, 3 * q.charge k = ofInt n * e) ∧
  ∃ k, q.quark k ∧ ∀ n : Int, q.charge k ≠ ofInt n * e`. The separation-energy clause is deleted.

**M11. RESTATE (form D, light).** Now one number.
- Words: "The proton has a size: its charge radius is 0.841 fm."
- Measured: 0.84075 ± 0.00064 fm. inferred through QED bound-state theory: muonic hydrogen Lamb shift
  (CREMA 2010, 2013), CODATA 2022. Raw data to refit: the muonic 2S–2P frequencies.
- Window: **8394 to 8421** (10⁻⁴ fm). `own := ["r_p", "muonic_H_Lamb_shift"]`.
- Explained by: QCD; lattice results are at a few per cent. True to that precision, not to the window.
- The electron's size bound leaves M11 (0 passes it, and a formula with no input can't count). It is cited in
  M9 as the evidence that the electron is not composite.

**M12. KEEP (form D), window widened.**
- Words unchanged. Measured: 6.12 ± 0.04 (CMB through ΛCDM) and 6.040 ± 0.118 (deuterium through
  nucleosynthesis), × 10⁻¹⁰. inferred, both routes named; raw data: D/H = (25.08 ± 0.29) × 10⁻⁶ and the CMB
  peak heights.
- Window: **580 to 628** per 10¹² photons (hull). `own := ["eta", "eta_CMB", "eta_BBN", "Omega_b"]`.
- Explained by: nobody. The Standard Model gives far too little (ruled out as it stands); ΛCDM takes it as an
  Input. "Does not apply (refit)" is allowed.

### 4.2 Forces

**F1. RESTATE (form W).**
- Words: "Charges pull or push as 1/r², and light is the wave of the same field: its speed is fixed by the
  electric and magnetic force constants."
- Measured: exponent 2 to within (2.7 ± 3.1) × 10⁻¹⁶ (Williams, Faller and Hill 1971, ✗ today); photon mass
  below 10⁻¹⁸ eV ✔; the ratio of electric to magnetic units equals light's speed (Weber and Kohlrausch 1856;
  Rosa and Dorsey 1907). raw.
- Explained by: Maxwell's theory; QED at long range for bounded charges. Maxwell's Coulomb half is provable in
  core Lean now.
- Lean (band and bounded charges, so QED is not failed; new pieces `ampere`, the force per length between two
  currents a distance apart, giving `km`):
  ```lean
  def F1 (cs : Constants sc) (q : Quanta sc) : Prop :=
    0 < cs.c ∧
    ∃ ke km Q R₁ R₂ : sc.S, 0 < ke ∧ 0 < km ∧ 0 < Q ∧ 0 < R₁ ∧ 10 * R₁ ≤ R₂ ∧
      (∀ q₁ q₂ r, q₁*q₁ ≤ Q*Q → q₂*q₂ ≤ Q*Q → R₁ ≤ r → r ≤ R₂ →
        Near (q.coulomb q₁ q₂ r * (r*r)) (ke*q₁*q₂) (3 * ke * (q₁*q₁ + q₂*q₂) / ofInt (10^15))) ∧
      (∀ i₁ i₂ r, R₁ ≤ r → r ≤ R₂ → q.ampere i₁ i₂ r * r = 2 * km * i₁ * i₂) ∧
      (∃ w : q.Wave, True) ∧
      ∀ w, Near (q.waveSpeed w * q.waveSpeed w * km) ke (ke / ofInt (10^4)) ∧
           Near (q.waveSpeed w) cs.c (cs.c / ofInt (10^8))
  ```
  The 3 × 10⁻¹⁵ is provisional (3.2). The 10⁻⁴ on the unit ratio is Rosa and Dorsey's level (✗), loose on
  purpose.

**F2. RESTATE (form S).**
- Words: "The charged weak force tells left from right: it acts on left-handed particles and right-handed
  antiparticles only."
- Measured: electrons from polarized cobalt-60 come out against the spin (Wu et al. 1957); muon-decay shape
  ρ = 0.74979 ± 0.00026, δ = 0.75047 ± 0.00034 against 3/4 for pure left-handed coupling. raw.
- Explained by: the Standard Model, put in by hand ("adapted" on its sheet). True, not yet in Lean.
- Lean: `(∀ k, q.weakL (q.anti k) = q.weakR k ∧ q.weakR (q.anti k) = q.weakL k) ∧
  (∀ k, q.weakL k = 0 ∨ q.weakR k = 0) ∧ ∃ k, q.weakL k ≠ 0 ∧ q.weakR k = 0 ∧ 0 < q.mass k`.
  ρ and δ are parameter-free numbers (3/4): they can only count once the kit has a decay-spectrum function, so
  for now they are the Measured text. The exact zero is the sufficient form; the kit comment gives the level.

**F3. RESTATE (form W).**
- Words: "The strong force weakens at short range: its strength falls as the energy rises, over every range
  measured."
- Measured: the hadronic-to-electronic rate of τ decays is 3.6343 ± 0.0082 and of Z decays 20.77 ± 0.03 (raw
  ratios); read through QCD these give a strength of about 0.31 at 1.78 GeV and 0.1180 ± 0.0009 at 91 GeV.
- Explained by: QCD (asymptotic freedom, 1973). True, not yet in Lean.
- Lean: `∃ μ₀, 0 < μ₀ ∧ (∀ μ, μ₀ ≤ μ → μ ≤ 1000 * μ₀ → 0 < q.strongCoupling μ) ∧
  (∀ μ ν, μ₀ ≤ μ → μ < ν → ν ≤ 1000 * μ₀ → q.strongCoupling ν < q.strongCoupling μ) ∧
  2 * q.strongCoupling (51 * μ₀) ≤ q.strongCoupling μ₀` (it at least halves over a factor 51 in energy; measured
  factor about 2.6). Still passable by `1/μ`; stated in the README list of what the check can't see.

**F4. RESTATE (form S).**
- Words: "Forces are carried by whole-spin particles. Seen: the massless photon, the charged W and the heavier
  neutral Z, all with spin 1, and gluons."
- Measured: m_W = 80.3692 ± 0.0133 GeV, m_Z = 91.1880 ± 0.0020 GeV, spin 1 from decay angles; gluon J = 1.
  raw. The ratio m_W/m_Z = 0.88136 ± 0.00015 is quoted; it is a kit constant, so as a number it would be form D
  and is not added here.
- Explained by: the Standard Model (gauge fields). True, not yet in Lean.
- Lean: GF's sketch: `q.carrier q.photon ∧ q.spin2 q.photon = 2 ∧ (∃ w z, q.carrier w ∧ q.carrier z ∧
  q.spin2 w = 2 ∧ q.spin2 z = 2 ∧ q.charge w ≠ 0 ∧ q.charge z = 0 ∧ 0 < q.mass w ∧ q.mass w < q.mass z) ∧
  (∀ k, q.carrier k → q.spin2 k % 2 = 0) ∧ ∃ k, ¬ q.carrier k`.

**F5. SPLIT into F5 (form S) + N6 (form D).**
- F5 words: "There is a spin-0 boson that couples to other particles in proportion to their mass."
- Measured: spin 0; couplings as mass/v to within 5% for fermions together (κ_F = 0.94 ± 0.05) and 2.6% for W
  and Z (κ_V = 1.023 ± 0.026); seen for W, Z, top, bottom, tau and (3σ) the muon. inferred through the Standard
  Model's rate formulas; raw data: event rates per channel.
- Explained by: the Standard Model (predicted the particle and the pattern). True, not yet in Lean.
- Lean: `∃ h v, q.spin2 h = 0 ∧ q.charge h = 0 ∧ ¬ q.composite h ∧ 0 < q.mass h ∧ 0 < v ∧
  (∀ k, ¬ q.composite k → q.charge k ≠ 0 → q.spin2 k = 1 →
     Near (q.yukawa k * v) (q.mass k) (16 * q.mass k / 100)) ∧
  ∃ w, q.carrier w ∧ q.charge w ≠ 0 ∧ 2 * q.mass w = q.weakL_strength * v`.
  Honest limit, to be written in the kit comment: with `yukawa` and the weak strength both declared, the
  proportionality is still close to definitional. It gains teeth only when a decay-rate piece exists. The
  16% is 2σ of κ_F with its offset (0.84 to 1.04).
- The mass number goes to **N6** (4.9).

### 4.3 Gravity

**G1. RESTATE (form W).**
- Words: "Everything falls the same way, whatever it is made of."
- Measured: titanium and platinum fall toward Earth alike to (−1.5 ± 2.3 ± 1.5) × 10⁻¹⁵ (MICROSCOPE 2022). raw.
- Explained by: Newton (as an axiom) and general relativity (test bodies follow geodesics). Newton's is
  provable in core Lean now.
- Lean (new piece `accel`; squares instead of absolute values):
  `(∃ b₁ b₂ : g.Body, b₁ ≠ b₂) ∧ (∃ b s, g.accel b s ≠ 0) ∧ ∀ b₁ b₂ s,
  (g.accel b₁ s - g.accel b₂ s) * (g.accel b₁ s - g.accel b₂ s) * ofInt (10^30)
    ≤ 49 * (g.accel b₁ s * g.accel b₁ s)` (that is \|Δa\| ≤ 7 × 10⁻¹⁵ \|a\|). Bodies are small, uncharged and
  not spinning: said in the kit comment.

**G2. RESTATE (form W).**
- Words: "Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size
  of the solar system."
- Measured: no departure from 1/r² down to 52 µm (Lee et al. 2020, raw); planetary and lunar ranging bound
  departures between 10⁸ and 10¹² m (inferred through ephemeris fits). The far limit is not measured, and the
  target no longer asks for it.
- Explained by: Newton; general relativity as its weak-field limit. Newton's is provable in core Lean now.
- Lean (the theory chooses the band and an acceleration range in it, so neither a horizon, a cosmological
  constant nor a low-acceleration change of law is tested here):
  ```lean
  def G2 (g : Gravity sc) : Prop :=
    ∃ G A₁ A₂ R₁ R₂ : sc.S, 0 < G ∧ 0 < A₁ ∧ 1000 * A₁ ≤ A₂ ∧ 0 < R₁ ∧ ofInt (10^15) * R₁ ≤ R₂ ∧
      ∀ m₁ m₂ r, R₁ ≤ r → r ≤ R₂ → A₁*r*r ≤ m₁ → m₁ ≤ A₂*r*r → A₁*r*r ≤ m₂ → m₂ ≤ A₂*r*r →
        Near (g.pull m₁ m₂ r * (r * r)) (G * m₁ * m₂) (G * m₁ * m₂ / 100)
  ```
  The 1/100 is provisional and loose (3.2).

**G3. RESTATE (form D, light).**
- Words: "Light passing the Sun bends, by twice what Newton's gravity would give a particle."
- Measured: VLBI of radio sources: γ = 0.99984, known to 2 × 10⁻⁴. inferred through the PPN delay model; raw
  data: VLBI group delays. Stated for a ray at the IAU nominal solar radius, 695,700 km, **given as data**
  (this removes the "which limb" spread GF found).
- Window: **1750750 to 1751450** µas. `own := ["gamma_PPN", "light_deflection"]`. Allowed inputs: GM_sun, c,
  R_sun (nominal), π.
- Explained by: general relativity (1.75124″). examples/DerivedNumber.lean already proves the arithmetic.
  Newton: ruled out (half).

**G4. KEEP (form D).** Words as now. Givens named in the text: Mercury's semi-major axis, eccentricity and
period, and the Sun's GM. Window **4290 to 4306** (0.01″/century) kept and labelled an inherited round window;
the "± 0.04" is removed from the Measured text and replaced by "ephemeris fits give 42.98; MESSENGER bounds the
PPN β to 4 × 10⁻⁵". `via`: inferred through the PPN ephemeris fit; raw data: MESSENGER and radar ranges.
`own := ["perihelion_Mercury", "beta_PPN"]`. Explained by general relativity. "Does not apply (refit)" allowed.

**G5. KEEP (form W), tolerance added.**
- Words as now. Measured: Galileo satellites 5 and 6: redshift = (1 + α)ΔU/c² with α = (0.19 ± 2.48) × 10⁻⁵
  (Delva et al. 2018). raw.
- Lean: as now with the first-order term given the measured tolerance: the `Near` allowance becomes
  `52 * d / (ofInt (10^6) * c²) + K·(φ² + φ'²)/c⁴` where d is `φ − φ'` or its negative, whichever is ≥ 0
  (write as two cases or with squares).
- Explained by: general relativity. True, not yet in Lean; among the first G targets a GR sheet could prove.

**G6. SPLIT into G6 (form W) + G10 (form D).**
- G6 words: "Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of
  a spin-2 wave."
- Measured: GW170817 and its gamma-ray burst arrived 1.74 ± 0.05 s apart after 130 million years: speeds equal
  within −3 × 10⁻¹⁵ and +7 × 10⁻¹⁶. raw apart from an assumed emission delay. Polarization: pure vector and
  pure scalar are disfavoured (bound, not a measurement of "exactly two").
- Lean: as now without `NumGoal`, and with `g.waveSpeed = cs.c` replaced by
  `-(3 * cs.c) ≤ (g.waveSpeed - cs.c) * ofInt (10^15) ∧ (g.waveSpeed - cs.c) * ofInt (10^16) ≤ 7 * cs.c`.
- Explained by: general relativity. True, not yet in Lean.

**G10 (new id, from G6; form D).**
- Words: "A pair of orbiting neutron stars spirals together as it radiates gravitational waves."
- Measured: PSR B1913+16: Ṗ_b = −(2.398 ± 0.004) × 10⁻¹² after the Galaxy's pull is removed. Timing raw;
  the Galactic correction is modelled.
- Givens (inputs): P_b = 0.322997448918 d, e = 0.6171340, ω̇ = 4.226585°/yr, γ = 4.307 ms.
- Window: **−2406 to −2390** (10⁻¹⁵ s/s). `own := ["Pb_dot_B1913"]`. Needs `Formula.root` (1.2).
- Explained by: general relativity (quadrupole formula; −2.40263). True, not yet in Lean.

**G7. RESTATE; goal provisional until two givens are confirmed.**
- Words: "There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy
  casts a shadow of the predicted size."
- Measured: Sgr A*'s shadow is (1 + δ) × 6√3 GM/(c²D) across, δ = −0.08 ± 0.09 with the VLTI mass and
  distance, −0.04 +0.09/−0.10 with Keck's (EHT 2022, Paper VI); ring 51.3 ± 2.0 µas. inferred: the
  ring-to-shadow step uses general-relativistic simulations.
- Form D once the givens (the mass and distance from stellar orbits) are confirmed (3.2): predicted shadow
  diameter in µas inside 6√3·θ_g × (0.74 to 1.14). `own := ["shadow_SgrA", "ring_SgrA"]`. Until then the target
  is listed words-only and can't be met by anyone, which the page must say.
- The area-theorem clause **leaves the goal**: every piece it used was declared by the theory, and the areas in
  GW250114 are computed from general relativity's own templates. It is kept in the Measured text as "a
  consistency check of general relativity, not counted".
- Explained by: general relativity. "Does not apply (refit)" allowed.

**G8. KEEP (form D).** Words become "A gyroscope orbiting the spinning Earth slowly turns in the direction of
the spin." Measured: −37.2 ± 7.2 mas/yr (Gravity Probe B). raw. Window **228 to 516** (0.1 mas/yr) on the size.
Givens: GP-B's orbit, Earth's mass and spin. `own := ["frame_dragging_GPB"]`. Explained by general relativity
(39.2). The geodetic drift is a candidate addition (4.11).

**G9. RESTATE (form D).**
- Words: "The outer parts of galaxies turn faster than the pull of their visible matter gives under
  Newton's law. Whether unseen matter or a different law is the cause is open."
- Measured: NGC 3198's gas turns at 151.9 ± 7.7 km/s at 48 kpc (D = 13.8 Mpc), far past its light. raw (21 cm
  Doppler shifts and an inclination). The visible mass given as data uses a fitted mass-to-light ratio.
- Window: **137 to 167** km/s at the last measured point. `own := ["v_NGC3198", "halo_NGC3198"]`: a halo or
  any parameter fitted to this galaxy can't be an input. A universal constant fixed from other galaxies can.
- Explained by: nobody derives it. Visible matter with general relativity: ruled out. ΛCDM with a fitted halo:
  Adapted.

### 4.4 Light, the speed limit and moving frames

Kit change for all: `speedSq`, `distSq` replace `speed`, `dist` (LC finding A). The line sheet's proofs carry
over by squaring.

**L1. RESTATE (form W).**
- Words: "Light's speed is the same whatever the motion of its source, and slower speeds do not simply add."
- Measured: gamma rays from pions moving at 0.99975c travel at c to k = (−3 ± 13) × 10⁻⁵ (Alväger et al. 1964,
  raw); light in moving water is dragged by 0.434 ± 0.02 of the water's speed (Michelson and Morley 1886, ✗).
  Michelson–Morley 1887 moves to L2's sources.
- Explained by: special relativity. Met in Lean on a line today.
- Lean: today's clauses on `speedSq`, plus LC's composition window (provisional):
  for u with 0.74c ≤ speed ≤ 0.76c and v with speed ≤ c/10⁶ in the same direction, the gain in speed is
  between 0.41 and 0.46 of v's. On a line, with `speed`: LC.md §L1 point 8.

**L2. RESTATE (form S).** Takes the interval clauses from L6.
- Words: "No experiment can tell a moving laboratory from one at rest."
- Measured: no change in the beat of two crossed resonators as the apparatus turns and the Earth moves,
  9.2 ± 10.7 × 10⁻¹⁹ (Nagel et al. 2015); Michelson and Morley 1887. raw.
- Explained by: special relativity. The line sheet's existing proofs meet the restated goal.
- Lean: LC.md §L2 point 5 with ties 1, 2 and 6 of 2.12 (Galileo now fails, as its sheet already says).

**L3. RESTATE (form S). Absorbs L6.**
- Words: "Space has three directions and time one, and boosts in different directions don't commute."
- Measured: inverse-square laws (F1, G2) for three directions; the leftover rotation shows up as the factor ½
  in atomic spin–orbit splitting (Thomas 1926), inferred through atomic theory.
- Explained by: nobody derives 3 + 1 (every sheet stays "adapted"); special relativity gives the rotation.
- Lean: LC.md §L3 point 5, plus from L6: `(∀ u v, … ∃ w, speedSq w = speedSq (add u v) ∧ ∃ R, (∀ d, time (R d)
  = time d ∧ distSq (R d) = distSq d) ∧ ∀ d, boost u (boost v d) = boost w (R d)) ∧ ∃ u v, … ∀ w, ∃ d,
  boost u (boost v d) ≠ boost w d`.

**L4. RESTATE (form W).**
- Words: "Nothing outruns light, and causes come before their effects for every observer."
- Measured: neutrinos from SN 1987A kept pace with light to 2 × 10⁻⁹ over 160,000 years; GW170817 (G6). raw.
- Explained by: special relativity; field theory proves it as microcausality. Met on a line today.
- Lean: `0 < c ∧ (∀ d, influences d → 0 ≤ time d ∧ distSq d * ofInt (10^8) ≤ (ofInt (10^8) + 1) * c² * time d²)
  ∧ (∃ d, influences d ∧ 0 < time d ∧ distSq d = c² * time d²) ∧ ∀ v d, speedSq v < c² → influences d →
  influences (boost v d)`.

**L5. RESTATE (form W).**
- Words: "Moving clocks run slow." (Rulers leave the words: length contraction has not been measured directly.)
- Measured: lithium ions at 0.338c: the relativistic Doppler relation holds to ±2.3 × 10⁻⁹ (Botermann et al.
  2014); muons in a storage ring live 64.378 ± 0.026 µs against 2.197 µs at rest (Bailey et al. 1977). raw.
- Explained by: special relativity. Met on a line today.
- Lean: LC.md §L5 point 8 (window 5 × 10⁻⁹ on `clockRate v² · c²` against `c² − speedSq v` for speeds between
  0.33c and 0.35c, a velocity in that range exists, positivity, and the clock–boost tie). The line sheet needs
  a velocity in the range (D = 7/5 gives 0.324c: widen the existence clause to 0.32c to 0.35c).

**L6. MERGE into L3.** It is a consequence of the restated L2 and L3, no experiment isolates it (its evidence
was labelled raw but goes through atomic theory), and as written special relativity could not meet it over the
rationals. Its non-commuting clause lives on in L3.

### 4.5 Quantum behaviour

**Q1. RESTATE (form S).**
- Words: "Some measurements disturb each other: measure A, then B, then A again, and the second A need not
  repeat the first, though A straight after A always does."
- Measured: sequential Stern–Gerlach and polarizer experiments; neutron-spin error–disturbance (Erhart et al.
  2012). raw. No single number.
- Explained by: quantum mechanics; meetable in core Lean today with one spin ½ and two axes.
- Lean: QT.md §Q1 point 5. The commutator moves to Q9's note as the premise quantum mechanics derives Q9 from.

**Q2. RESTATE (form S, small).** Words as now plus "and the rest of the pattern still gets clicks". Lean:
QT.md §Q2 point 5 (stated with `prob`; the dark fringe is not the empty state). Sources: Tonomura 1989; Bach
2013. Explained by quantum mechanics; meetable today.

**Q3. RESTATE (form W).**
- Words: "Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for
  by the one-path and two-path patterns."
- Measured: third-order term κ = (0.0 ± 1.8) × 10⁻³ with single photons (Kauten et al. 2017). raw.
- Explained by: quantum mechanics (the Born rule). Meetable in core Lean today (`normSq` of a sum is quadratic).
- Lean: QT.md §Q3 with the window: `∀ o r a b c, Near (third q o r a b c) 0 (36 * pairwise q o r a b c / 10000)`
  where `pairwise` is the sum of the three two-path interference terms' sizes (define with squares), plus Q2's
  clause so pairs do interfere. `prob` is a rate on unnormalized states (kit comment).

**Q4. MERGE into Q5.** My call, against QT's "restate" (QT named it the first to merge). Reasons: the headline
"amplitudes need complex numbers" is representation-dependent and disputed (Hoffreumon and Woods 2025), the
`i² = −1` clause locks out equivalent real formulations, and without that reading what is left is a second
Bell-type score, which a declared table passes. The measured scores (8.09 ± 0.01; 7.83 ± 0.03 under locality;
real-amplitude quantum theory with the usual composition rule tops out at 7.66) are recorded under Q5.
Reversible if Brennan prefers it kept as "score at least 8.07".

**Q5. KEEP (form W), tightened.**
- Words: "Entangled pairs beat Bell's limit of 2 and still send no signal."
- Measured: S = 2.82759 ± 0.00051 (Poh et al. 2015, fair sampling assumed); loophole-free: 2.42 ± 0.20
  (Hensen et al. 2015) and the 2015 photon tests. raw. The text stops running the two together.
- Lean: correlations and marginals computed from one `joint` table, no-signalling both ways, `S² ≤ 8` ("never
  seen exceeded"), and `∃ a c b d, 28266 ≤ 10000 * q.chsh a c b d` in place of 2.8. Rational settings reach
  82/29 = 2.82759.
- Explained by: quantum mechanics. Met in Lean today on its sheet (the proof needs the tighter settings).

**Q6. RESTATE the words, Lean as now (form S).** Words: "An ideal measurement, repeated at once, gives the
same result; before the first, the result was a matter of chance." Measured: repeated non-demolition readout
(Hume et al. 2007, 99.94%; Guerlin et al. 2007). Kit comment: only ideal discrete measurements are handed over.

**Q7. RESTATE (form W). Not split.**
- Words: "Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the
  ionization limit, with gaps in the ratios 1 − 1/n²."
- Measured: 1S–2S = 2 466 061 413 187 035 ± 10 Hz (Parthey et al. 2011). raw. That absolute frequency is an
  Input for every established theory (the Rydberg constant is fitted to it), so the goal tests the series,
  which is parameter-free.
- Explained by: quantum mechanics (Bohr 1913; Schrödinger 1926). Meetable in core Lean with levels −1/n².
- Lean: today's three structural clauses, and in place of `NumGoal`:
  `∀ n : Nat, 1 ≤ n → n ≤ 5 → Near ((q.hydrogenLevel n - q.hydrogenLevel 0) * (3 * ((n+1)*(n+1))))
  ((q.hydrogenLevel 1 - q.hydrogenLevel 0) * (4 * ((n+1)*(n+1) - 1)))
  ((q.hydrogenLevel 1 - q.hydrogenLevel 0) * (4 * ((n+1)*(n+1) - 1)) / 10000)`.
  The 10⁻⁴ is looser than the data (the real series departs from 1 − 1/n² at about 10⁻⁶ to 10⁻⁵); a tight
  window on the 1S–3S to 1S–2S ratio waits on a confirmed 1S–3S figure (3.2).

**Q8. KEEP (form D).** Words: "The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13)." raw: Fan et
al. 2023. Window unchanged. `own := ["g_e", "a_e", "alpha_from_g2"]`. The "To pass" text gains "given α from
atom recoil as data". Needs the input-sigma rule. Explained by QED given α. True, not yet in Lean.

**Q9. KEEP (form S), spreads tied.** Words as now. Sources: Nairz et al. 2002 (C70 behind a slit); Shull 1969.
Lean: as now, with `spreadX` and `spreadP` computed from `prob` (tie 5 of 2.12). Until that kit change lands,
the goal stays as now with the weakness stated. Note: quantum mechanics derives it from xp − px = iħ, which is
exact only with infinitely many states; that is why its sheet can't meet it in core Lean.

### 4.6 Time, heat and information

**T1. MERGE into T2.** No measurement, no neutral definition of a record, passes with "record := earlier"
(compiled in audit/lean/Degen.lean), and its explanation is T2's.

**T2. RESTATE (form S).** As written, the established theory cannot prove it.
- Words: "From an ordered start, an isolated system's coarse-grained entropy is never below its starting value
  and rises; falls happen only as fluctuations, rarer the larger they are."
- Measured: no fall in any large system; in small ones entropy-consuming paths occur at the rate the
  fluctuation theorem gives (Wang et al. 2002; Collin et al. 2005). raw. No number taken.
- Explained by: statistical mechanics with a low-entropy start. Provable in core Lean on a finite state space.
- Lean (kit: `micros : List Micro`, `cell : Micro → Nat`, `startCell : Nat`; `spread n` is the sum over cells
  of the squared share of the start cell's states that sit in that cell after n steps):
  `(∀ n, spread t n ≤ spread t 0) ∧ ∃ n, spread t n < spread t 0`, with `spread t 0 = 1` by construction. The
  first half is a theorem for any step; the second needs two states of the start cell to part. `step` is T4's.

**T3. RESTATE (form W).**
- Words: "Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached."
- Measured: 0.71 ± 0.03 kT against ln 2 = 0.693 (Jun et al. 2014); Bérut et al. 2012. Partly inferred (work
  computed from the bead's path).
- Lean: `0 < cs.kB ∧ ∀ T, 0 < T → 65 * (cs.kB * T) ≤ 100 * t.eraseHeat T ∧ 100 * t.eraseHeat T ≤ 77 * (cs.kB * T)`.
- Explained by: statistical mechanics (Landauer 1961). True, not yet in Lean. `eraseHeat` is still a declared
  function; the README keeps saying so.

**T4. RESTATE the words; Lean as now on the shared `Micro` and `step` (form S).**
- Words: "No loss of information has been seen in an isolated system: evolutions that have been reversed come
  back, and any built-in loss is below the measured limits."
- Measured: spin echoes; interference of molecules above 25,000 Da; entangled kaons give a loss parameter
  γ = (0.13 ± 0.94 ± 0.42) × 10⁻²¹ GeV, consistent with zero (KLOE-2 2022), inferred through a decoherence
  model.
- Explained by: quantum mechanics (unitary evolution, a postulate) and classical mechanics. Met in Lean today.
- A theory with a built-in loss inside the bound answers **Does not apply (refit)** with its own rate against
  −1.93 to +2.19 × 10⁻²¹ GeV. It is not marked ruled out, and it is not met.

### 4.7 What is conserved

**C1, C2, C3. KEEP (form S), with the flow law.** Add `∀ s t x, 0 ≤ s → 0 ≤ t → evolve (s + t) x = evolve s
(evolve t x)` to each. Newton's sheet then needs positions in its state (still rational). Sources: C1 Bothe and
Geiger 1925, Compton and Simon 1925, Rainville 2005; C2 Compton and Simon 1925; C3 Einstein and de Haas 1915,
Beth 1936. Explained by Newton in its domain and by symmetry in every later theory. C1 and C2 are met in Lean
by Newton today; C3 is true of Newton and not yet in Lean.

**C4. RESTATE (form S): the one home of charge conservation.**
- Words: "Electric charge is never made or lost: whatever turns into whatever, the total charge stays."
- Measured: no electron decay to neutral particles, lifetime above 6.6 × 10²⁸ yr (Borexino 2015). raw.
- Explained by: Maxwell's theory (continuity) and QED (gauge symmetry). True, not yet in Lean.
- Lean (on Quanta): `(∀ a b, q.becomes a b → (a.map q.charge).sum = (b.map q.charge).sum) ∧
  (∀ k ch, ch ∈ q.decays k → q.becomes [k] ch) ∧
  (∃ a b, q.becomes a b ∧ a ≠ b ∧ ∃ k, k ∈ a ∧ q.charge k ≠ 0) ∧ ∃ k, q.free k ∧ q.charge k ≠ 0 ∧ q.decays k = []`.
  The last clause is M1's old electron half: some charged particle that exists alone has no decay.

### 4.8 The universe as a whole

**K1. RESTATE (form W).**
- Words: "The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same
  factor that stretches their light."
- Measured: redshift proportional to distance (Hubble 1929; the distance ladder, raw); supernova light curves
  slowed as (1 + z)^b with b = 1.003 ± 0.005 ± 0.010 (DES 2024, raw). The value of H0 is **not** asked: 73.04 ±
  1.04 and 73.50 ± 0.81 locally against 67.4 ± 0.5 from the CMB through ΛCDM is an open dispute, and the row
  says so. The ladder is relabelled raw.
- Explained by: general relativity with Friedmann's solution. True, not yet in Lean.
- Lean: KN.md §K1's tied statement (one H for the scale factor's growth and the Hubble law), plus the new piece
  `stretch`: `∀ t, t ≤ u.now → 0 < u.scale t → u.scale u.now ≤ 22 * u.scale t / 10 →
  Near (u.stretch t * u.scale t) (u.scale u.now) (2 * u.scale u.now / 100)`. The 2% is b's window at the far
  end of the measured range (2.2^0.025 − 1).

**K2. RESTATE (form S).**
- Words: "Over the last few billion years the expansion has been speeding up."
- Measured: distant supernovae are fainter than a coasting universe allows (Riess 1998; Perlmutter 1999;
  Pantheon+); a kinematic fit gives q0 = −0.51 ± 0.024. inferred (assumes an even universe and fixes the next
  term). "Now" leaves the words (DESI's hints of weakening dark energy).
- Explained by: ΛCDM with Λ as an Input. No established theory derives it.
- Lean: `∃ H h, 0 < H ∧ 0 < h ∧ [K1's growth clause for this H] ∧ ∀ e, 0 < e → e ≤ h →
  2 * u.scale u.now < u.scale (u.now + e) + u.scale (u.now - e)`. No number in the goal. "Does not apply
  (refit)" allowed, naming the Pantheon+ distance table.

**K3. RESTATE (form W).**
- Words: "Space is filled with heat radiation with a blackbody spectrum, the same in every direction to
  better than 1 part in 1000 once our own motion is removed."
- Measured: Planck's curve (COBE FIRAS); T = 2.72548 ± 0.00057 K (an Input, not a goal); ripples of a few parts
  in 10⁵. raw.
- Explained by: the hot big bang (thermal equilibrium plus expansion). True, not yet in Lean. The temperature
  and the ripple size are Inputs of ΛCDM, and its sheet's "checked" for the evenness is corrected to Input.
- Lean: as now with the evenness bound `u.afterglowTemp d / 1000` (today's 2 in 10⁴ would fail the real sky;
  provisional, 3.2) and the Wien tie of 2.12.

**K4. KEEP (form D).** Words as now. Measured: Y_p = 0.245 ± 0.003. `via` corrected to "inferred through
emission-line physics and an extrapolation to zero metals; nucleosynthesis is the prediction, not the
measurement". Window **2390 to 2510**. `own := ["Y_p", "eta_BBN"]`; the given input is η from the CMB.
Explained by the Standard Model's nuclear rates with general relativity's expansion: 0.2467 ± 0.0002. True,
computed numerically, not in Lean (not a closed formula, so it will read Not yet in Lean for a long time).

**K5. RESTATE (form W), provisional tolerance.**
- Words: "Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion."
- Measured: CMB ripples against order-one clumping today; growth rates from galaxy surveys. inferred through
  ΛCDM; raw data: redshift-space galaxy correlations and lensing shear.
- Explained by: general relativity's linear growth with cold dark matter. True, not yet in Lean.
- Lean: KN.md §K5 (contrast grows in proportion to the scale factor within 10% over the matter era).
  "Does not apply (refit)" allowed.

**K6. RESTATE (form W).**
- Words: "Space is flat on the largest scales, to within 1%."
- Measured: \|Ω_k\| below 0.01 once distances are added to the CMB. inferred through Friedmann models; raw data:
  the acoustic scale 100 θ* = 1.0411 ± 0.0003 and BAO distances.
- Explained by: nobody among the sheets (ΛCDM assumes it: Input; inflation is not on a sheet).
- Lean (new piece `angleExcess`, how far a triangle of side L misses 180°, in radians):
  `∃ H, 0 < H ∧ [K1's Hubble clause for this H] ∧ ∀ L, 0 < L → H * L ≤ cs.c →
  Near (u.angleExcess L) 0 (44 * (H * L) * (H * L) / (10000 * cs.c * cs.c))`
  (0.01 × the triangle's area √3/4·L², in units of (c/H)²). "Does not apply (refit)" allowed.

### 4.9 The numbers nature picked

All form D. Page heading: "Numbers no theory yet predicts; taking one as an input is not a failure."

| Id | Verdict | Words | Window (unit) | `own` | Source, label |
|---|---|---|---|---|---|
| N1 | KEEP, window re-centred | "The fine-structure constant at low energy: 1/α" | 137035998992 to 137035999228 (10⁻⁹) | every α | Rb and Cs recoil, which disagree by 5σ: hull. Near raw |
| N2 | KEEP, window to CODATA 2022 | proton to electron mass ratio | 1836152673362 to 1836152673490 (10⁻⁹) | `m_p/m_e` | Penning traps; lightly inferred |
| N3 | KEEP, window to CODATA 2022 | muon to electron mass ratio; stands for the whole unexplained list of masses (with M9) | 2067682735 to 2067682919 (10⁻⁷) | `m_mu/m_e` | muonium; inferred through QED |
| N4 | KEEP | gravity between two protons over their electric push | 8090 to 8096 (10⁻⁴⁰) | `G` | lab measurements of G, which scatter by 5 parts in 10⁴: the range covers them. Raw |
| N5 | RESTATE (words) | "The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²²." It is the size of K2, not a separate observation | 200 to 400 (10⁻¹²⁴) | `Lambda`, `Omega_Lambda` | inferred through Friedmann models. "Does not apply (refit)" allowed |
| **N6** | **new id, from F5** | "The Higgs boson's mass, as a multiple of the Z's" | 137057 to 137541 (10⁻⁵) | `m_H` | ATLAS and CMS; raw (invariant mass) |

Explained by: nobody, for all six. The Standard Model's sheet reads **Input** on N1, N3, N6 and on the electron
mass in N2 (the proton's mass is computed on the lattice to about 1%); general relativity reads Input on G;
ΛCDM reads Input on N5.

### 4.10 Counts

| | Ids |
|---|---|
| KEEP (17) | M5, M6, M12, G4, G5, G8, Q5, Q8, Q9, C1, C2, C3, K4, N1, N2, N3, N4 |
| RESTATE (37) | M1, M2, M4, M7, M8, M9, M10, M11, F1, F2, F3, F4, G1, G2, G3, G7, G9, L1, L2, L3, L4, L5, Q1, Q2, Q3, Q6, Q7, T2, T3, T4, C4, K1, K2, K3, K5, K6, N5 |
| SPLIT (2) | F5 → F5 + N6; G6 → G6 + G10 |
| MERGE (4) | M3 → M7; L6 → L3; Q4 → Q5; T1 → T2 |
| RETIRE (0) | none |

G5 is counted as a keep: its statement is unchanged apart from the added measured tolerance. 17 + 37 + 2 + 4 =
60, and the live count is **58** = 60 − 4 merged + 2 new ids (G10, N6).

### 4.11 Candidate additions (none decided; each needs Brennan's yes)

| Candidate | Would be | Measured (all ✔) | Recommendation |
|---|---|---|---|
| Rest energy, E = mc² | **L7**, form W | 1 − Δmc²/E = (−1.4 ± 4.4) × 10⁻⁷ (Rainville et al. 2005); window −1.02 to +0.74 × 10⁻⁶ | **Add.** It is a raw, famous result that no current target covers, Newton fails it and special relativity explains it. Needs one piece: the mass of a bound system before and after it gives off energy E |
| Cassini radar delay | second windowed number under **G3**, or **G11** | γ − 1 = (2.1 ± 2.3) × 10⁻⁵; window −2.5 to +6.7 × 10⁻⁵ | **Add as its own id (G11)**, not under G3: one id, one goal. Ten times sharper than light bending, and the same γ |
| Contextuality | **Q10**, form W on a declared table | 5.46 ± 0.04 against a bound of 4 (Kirchmair et al. 2009); quantum theory gives 6 | **Add, lower priority.** It is the "no pre-existing values" result without space separation, raw, and distinct from Q5. Like Q5 a table passes it, which is acceptable only with a proved non-contextual bound in a kit |
| Muon g − 2, measured value only | **Q11**, form D | world average 1 165 920 715 (145) × 10⁻¹² (Fermilab final, 2026); window 1165920425 to 1165921005 | **Add, with a note.** Raw and settled as a measurement. The Standard Model's own value depends on which hadronic input is used, so its sheet would read "true given inputs, not yet in Lean", not a failure |
| Light neutrino count | **M13**, form D | 2.996 ± 0.007, inferred through the Standard Model's Z line shape | **Hold.** The rawer width ratio has conflicting figures (3.2) |
| Gravity Probe B geodetic drift | **G12**, form D | −6601.8 ± 18.3 mas/yr; window 6565.2 to 6638.4 | **Hold.** A 0.3% test of the same theory G3 and G11 already test more sharply |

With the first four the list would be 62.

---

## 5. Sanity table

"Should meet" means: under the new statements, the theory can prove the goal in its own domain once formalized
(not that a sheet does so today). Checked for each target against the theory known to explain it.

| Theory | Should meet (in its domain) | Should read Input / Adapted | Should read Ruled out |
|---|---|---|---|
| **Newton** (slow, weak gravity) | C1, C2, C3, G1, G2, T4 (and T2, T3 with statistical mechanics) | L3 (assumed) | L1, L2, L4, L5, G3 (half), G4 (0), G5, G6, G8, G10 |
| **Special relativity** | L1, L2, L3 (3 + 1 assumed, boosts derived), L4, L5; C1, C2 for collisions; candidate L7 | L3's count of dimensions | none in its domain |
| **Quantum mechanics** | M2 (within the window), M5, M7, Q1, Q2, Q3, Q5, Q6, Q7, Q9, T4; T2 and T3 with statistical mechanics | M6 (an added rule until field theory) | L5, and every relativistic target, as its sheet says |
| **General relativity** | G1, G2 (band), G3, G4, G5, G6, G7, G8, G10; K1 with Friedmann's solution; candidate G11 | N4 (G) | G9 with visible matter only |
| **Standard Model** | M1, M2, M4, M7, M8, M10, M11 (to lattice precision; the window is finer), F1, F2, F3, F4, F5, C4, Q8 given α | M9 (three by hand), N1, N3, N6, N2's electron mass, M4's hypercharges | M12 (too little matter excess) |
| **ΛCDM** | K1, K3 (spectrum), K4 (given η), K5 | K2 and N5 (Λ), K3's temperature and ripple size, K6 (flatness assumed), M12 (η), G9 (fitted halo: Adapted) | none settled (H0 is a dispute, not a failure) |

Targets that failed this check **before** the restatements, and how each was fixed:

| Target | Why the explaining theory could not meet it | Fix |
|---|---|---|
| M2 | exact exponential is false in quantum theory | window over 40 half-lives, some kind |
| M10 | unbounded separation energy is false in QCD with light quarks | clause deleted |
| M9 + F2 | jointly unmeetable by the Standard Model | kind = whole particle; `composite`; `weakL`, `weakR` |
| F1 | uniform in the charges: false of QED | bounded charges, band |
| F3 | "for all energies": not QCD | a window of scales |
| F4 | spin-1-only: false with the Higgs or a graviton as carrier | whole spin |
| F5 | every spin-½ kind: false for the proton | elementary charged kinds |
| G2 | far limit uniform in mass: false of general relativity, and of ΛCDM | band, theory-chosen acceleration range |
| L3 + L6 | unmeetable together over the rationals | `speedSq`, `distSq`; L6 folded into L3 |
| T2 | never falls at any step: unprovable for a reversible theory | start-anchored coarse entropy on T4's own evolution |
| K3 | 2 parts in 10⁴ for every pair: fails the real sky | 1 part in 10³ |
| Q8 | with either independent α the Standard Model misses the window | input sigma rule; "given α" |
| every form-D target | capped at Adapted | Derive.lean with the three changes of 1.2 |

Targets no established theory can meet, **kept on purpose** as open: M9 (why three), M12, G9, K2/N5, K6 (why
flat), N1 to N6. Each says "explained by: nobody" on the page.

Still weak after this plan, and to be listed under "What it can't do" in the README: F3 (`1/μ` passes), T3 and
F5 (a declared function or coupling can be written to fit), Q5 and candidate Q10 (a table passes; the content
is the proved classical bound), G7 (not meetable until its givens are confirmed), and every form-D formula's
literals.

---

## 6. CHANGELOG text (ready to paste, newest first)

```markdown
## December 2026: every target audited; the list is now 58

Five reviewers went through all 60 targets, one family each, and a sixth cross-checked them and re-opened the
sources. Three questions were asked of each target: is it a real, settled observation; does the Lean goal say
what was observed, no more and no less; and could the established theory that explains it meet the goal once
formalized? The full audit is in [the audit notes]; this entry lists what happened to every target.

### How measured results are now scored

- A goal is one of three forms: a **statement** about the theory's pieces; a **windowed statement** (the
  theory's own function, evaluated at the experiment's setting, lies in the measured window); or a **derived
  number** (a formula in declared inputs lands in the measured window, RealityCheck/Derive.lean). No goal mixes
  a derived number with anything else.
- Windows are the published value ± 2 standard deviations, rounded outward; a published bound for one-sided
  results; the hull of both where two routes disagree. A disputed value (the Hubble constant) gets no window.
- A derived number may not use the target's own measurement as an input, directly or through another theory.
  Inputs carry their uncertainty, and a prediction matches if it lands in the window for input values within
  2 standard deviations.
- New labels: **Input** (a measured constant the theory takes as given: not a prediction, not a fit),
  **Not yet in Lean** (true of the theory, derived in the literature) kept apart from **Ruled out** (the theory
  gets it wrong), and **Does not apply (refit)** for a theory that has no such quantity because the number was
  inferred through another theory's model.
- Unchanged: a target is met only by a typed Lean proof, and the audit allows only propext, Classical.choice
  and Quot.sound.

### Kit changes

- Kinds are whole particles. New: `composite`, `weakL`, `weakR`. Removed: `leftHanded`, `rightHanded`,
  `separationEnergy`, the free `entropy` and `record`, and the Conserved kit's charge.
- Kinematics hands over squared speeds and distances, so a 3 + 1 model fits in the rationals.
- The pieces of each kit are now tied to each other inside the goals (clock rate to boosts, the Hubble law to
  the scale factor, the wave speed to the force constants, coarse entropy to the evolution T4 undoes, and so
  on), so a piece written to pass one goal has to agree with the others.

### What happened to each target

**Merged (the id stays and no longer counts)**

- **M3** (each kind has one mass) into **M7**: its main clause was true by definition; the masses are N2, N3.
- **L6** (two boosts leave a rotation) into **L3**: a consequence of L2 and L3 that no experiment isolates.
- **Q4** (complex numbers are needed) into **Q5**: the reading is disputed and depends on how a theory is
  written; the measured scores are recorded under Q5.
- **T1** (records point one way) into **T2**: no measurement and no neutral definition; same explanation.

**Split**

- **G6** keeps the speed and shape of gravitational waves; the binary pulsar's orbit decay is the new **G10**.
- **F5** keeps the spin-0 boson and its couplings; its mass is the new **N6** (as a multiple of the Z's mass).

**Reworded because the established theory could not meet the old goal**

- **M2**: exact exponential decay for every kind is not what quantum theory predicts. Now: exponential within
  tolerance over 40 half-lives, for some kind. The neutron-lifetime dispute was the wrong backing and is gone.
- **M10**: "the energy to separate quarks passes any bound" is not observed and not true in QCD. Deleted. Every
  quark kind is coloured; quark charges come in thirds (moved from M4).
- **M9** and **F2**: one Standard Model could not meet both. M9 now counts elementary kinds below 56 tau masses;
  F2 is about the charged weak force and treats antiparticles correctly.
- **T2**: "entropy never falls at any step" can't be proved for a theory whose steps can be undone, and is false
  for small systems. Now: coarse-grained entropy is never below its starting value, and rises, for the same
  evolution T4 asks to be undoable.
- **G2**: the far limit, uniform in the masses, is unmeasured and false of general relativity. Now a band, from
  the lab to the solar system.
- **F1**, **F3**, **F4**, **F5**: no longer ask for all charges, all energies, spin 1 for every carrier, or a
  Higgs coupling for the proton.
- **K3**: the evenness bound of 2 parts in 10⁴ would have failed the real sky. Now 1 part in 10³.

**Reworded to say what was measured (exact claims became windows or bounds; sources fixed)**

- **M1**: a proton lifetime bound in place of exact baryon conservation. Charge conservation moved to C4.
- **M4**: free charges are whole multiples of e to 10⁻²¹.
- **M7**: swapping is tied to exchanging the two particles; takes M3's clause.
- **M8**: equal masses within the measured tolerance; the photon-mass and charge clauses moved to F1 and C4.
- **M11**: the proton's radius only, window 0.83947 to 0.84203 fm (CODATA 2022). The electron's size bound is
  cited under M9.
- **G1**: accelerations agree to 7 × 10⁻¹⁵, and something must actually fall.
- **G3**: stated at the nominal solar radius, given as data; window 1.75075″ to 1.75145″.
- **G7**: the shadow of Sgr A* against its mass and distance. The area-theorem clause is no longer counted (it
  was general relativity checking itself). Provisional until the mass and distance are confirmed.
- **G9**: NGC 3198 at the right distance (13.8 Mpc); window 137 to 167 km/s at 48 kpc; open to either
  explanation.
- **L1**: adds how speeds compose (Fizeau); sources corrected. **L2**: boosts keep the interval, so Galileo no
  longer passes. **L3**: the four directions are tied to time, distance and boosts; takes L6's clause.
  **L4**: light itself is an influence, and the cone holds for every observer. **L5**: clocks only, to
  5 × 10⁻⁹ at 0.338c.
- **Q1**: order dependence of measurements, in odds; the commutator is now a note under Q9. **Q2**: a dark
  fringe with clicks elsewhere. **Q3**: no third-order interference, to 3.6 × 10⁻³. **Q6**: words say
  "repeatable", which is what the goal always tested. **Q7**: the series 1 − 1/n² on the handed-over levels;
  the absolute frequency is an input for every theory.
- **T3**: 0.65 to 0.77 kT, the measurement, in place of ln 2 to four figures. **T4**: words say "no loss
  seen"; a theory with loss below the bound may answer "does not apply (refit)".
- **C4**: the one home of charge conservation, stated on particle kinds.
- **K1**: one H for the scale factor and the Hubble law, plus the slowing of distant supernovae; no value of
  H0 is asked. **K2**: "over the recent past". **K5**: growth in step with the scale factor. **K6**: a bound
  of 1%. **N5**: words say what the number is.

**Kept** (statement unchanged, or only a tolerance, tie, window or source updated)

- **M5**, **M6** (better sources), **M12** (window widened to cover both routes: 580 to 628), **G4** (the
  untraced "± 0.04" removed), **G5** (measured tolerance added), **G8**, **Q5** (threshold raised to the
  measured value; one table for correlations and odds), **Q8** ("given α"), **Q9** (spreads tied to the odds),
  **C1**, **C2**, **C3** (evolution must be a real flow), **K4** (label corrected: measured through emission
  lines), **N1** (window covers both α measurements), **N2**, **N3** (windows to CODATA 2022), **N4**.

**Retired outright**: none.

### The new denominator

58 targets count: the 60, less M3, L6, Q4 and T1, plus G10 and N6. Scores before and after are not comparable.
```

---

## 7. What needs Brennan's yes

1. **The four merges** (M3, L6, Q4, T1). M3 and T1 have both a reviewer's verdict and mine. **Q4 and L6 are my
   calls** against a reviewer's softer "restate" (each reviewer named merging as the fallback).
2. **The two new ids from splits** (G10, N6) and with them the denominator **58**.
3. **The candidate additions** in 4.11: recommended L7 (E = mc²), G11 (Cassini), Q10 (contextuality), Q11 (muon
   g − 2); held M13, G12.
4. **G7 losing the area-theorem clause** and sitting unmeetable until two givens are confirmed.
5. **The scoring design**: three goal forms, the Input and Does-not-apply labels, the four-figure headline, and
   the input-uncertainty rule (a change to Derive.lean that another agent is still writing).
6. **Kit changes** large enough to touch every sheet: squared speeds and distances; `composite`, `weakL`,
   `weakR`; the Thermo rebuild.
7. **Provisional windows** that go in marked provisional or wait: F1's exponent, L1's Fizeau clause, M2's
   tolerance, G2's band tolerance, K3's evenness bound, K5's 10%, G4's inherited window, Q7's tight ratio, G7.
