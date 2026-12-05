# Changes to the targets

Target ids are permanent. When a goal's statement changes, it is recorded here with the reason, newest first.
A goal is only ever reworked, never deleted.

## Dec 5, 2026: the checks on a regime grid

The owner said yes, on a call, to: "map the checks onto a regime grid so you can see the gaps." He had also pointed
out that special relativity is a theory and not a domain, and asked what the domains really are.

No target, goal, window, score or Lean file changed. This is a page and a picture.

- **[docs/REGIMES.md](docs/REGIMES.md)** places each of the 62 targets, and O1 to O3, by the regime of the experiment
  that measured it. The axes are the three questions of the cube of theories: does the speed of light matter (c),
  do quanta matter (ħ), is gravity what is measured (G). That makes eight cells. Two boxes sit beside the cube,
  because the list measures them and the cube has no place for them: many bodies (heat and number) and the whole
  universe (cosmic size). The cube is credited through L. B. Okun's note "Cube or hypercube of natural units"
  (arXiv hep-ph/0112339), which was checked; the earlier papers it names were not re-opened.
- **What it shows.** Of the ten boxes, four have targets some sample theory has met in Lean (c, c G, ħ, c ħ), four
  have measured checks that no sheet has met (the everyday cell, slow gravity, heat, the cosmic box), one holds
  only consistency requirements (c ħ G, with O1 to O3 and no measurement), and one is empty: ħ G, slow quantum
  matter in gravity.
- **Domains and regimes.** A domain is a subject and a regime is a place in nature. The page counts each domain's
  targets by cell, and says plainly that special relativity, quantum mechanics and the rest are theories that
  claim cells, not domains.
- **Proposed, awaiting approval.** The page lists measured results that would fill the empty and thin cells
  (neutron interferometry in Earth's gravity, neutrons bouncing in gravity, atom interferometers, clocks compared
  across centimetres and a millimetre, and two older ones for the everyday and heat boxes), each marked checked or
  unconfirmed. They are proposals on that page only: none is a target, none has an id, a goal or a window, and none
  is in TARGETS.md or the Lean.
- **A first target for Root Composition.** The page ends with advice, read from that theory's own sheet: nothing
  is close; the least far is the c cell (L1, then L5), with T4 the nearest single target by steps left.
- **How it is made.** `scripts/regimes.py` (standard library only) writes the page and
  [docs/regimes-grid.svg](docs/regimes-grid.svg) from the Lean lists, the sample sheets and its own table of
  placements, and fails if a target has no cell. CI runs it with `--check`. The placements are a first pass by one
  reader; 31 of the 62 carry a reason. README.md and TARGETS.md each gained one line linking to the page, the
  second through `scripts/targets_md.py`.

## Dec 5, 2026: six targets added, and the list is 62

The owner, on the six proposals the audit recommended: "Add all six". They are counted targets now, with ids G10,
G11, L7, Q10, Q11 and N6. M13 and G12 stay proposed, as the audit advised, and so do O4 to O6 for the overlap
tier.

Met still needs a typed Lean proof, and the audit still allows only propext, Classical.choice and Quot.sound.

### The six

| Id | Section | Domains | Form | What it asks | Window |
|---|---|---|---|---|---|
| G10 | Gravity | gravity | derived number | The Hulse–Taylor pulsar's orbital period falls at the rate gravitational waves would carry energy away, worked out from declared inputs (the period, the eccentricity, the advance of periastron, γ). | −2406 to −2390, in units of 10⁻¹⁵ s/s: (−2.398 ± 0.004) × 10⁻¹², two standard deviations (Weisberg and Huang 2016) |
| G11 | Gravity | gravity | derived number | The radar delay past the Sun: the delay coefficient (1 + γ)·GM/c³ for the Sun, from declared inputs. | 9850858 to 9851312 picoseconds: Cassini's γ − 1 = (2.1 ± 2.3) × 10⁻⁵, two standard deviations, with the Sun's GM as data (Bertotti, Iess and Tortora 2003) |
| L7 | Light and moving frames | spacetime and motion; particles and nuclei | window | Mass lost against energy given off: whenever a system at rest gives off an energy E > 0, the mass it loses times c² is E. The owner's wording of what is observed is kept as it was. No formula is in its name. | 1 − Δmc²/E within −1.02 and +0.74 parts in 10⁶: (−1.4 ± 4.4) × 10⁻⁷, two standard deviations (Rainville et al., Nature 438, 1096, 2005) |
| Q10 | Quantum behaviour | quantum and atomic | window | Contextuality: a square of nine yes-or-no measurements whose rows and columns have tables of chances, with each measurement's own odds the same in its row and its column, reaches a sum above what fixed results allow. | at least 5.38: 5.46 ± 0.04 less two standard deviations, against a proved bound of 4 (Kirchmair et al. 2009) |
| Q11 | Quantum behaviour | particles and nuclei | derived number | The muon's magnetic anomaly, the measured value only. The Standard Model's own value depends on which hadronic input is used, so a gap between theory and experiment is not part of the target. | 1165920425 to 1165921005, in units of 10⁻¹²: 1 165 920 715 (145), two standard deviations (Fermilab final result) |
| N6 | The numbers nature picked | particles and nuclei | derived number | The Higgs boson's mass as a multiple of the Z's. | 137057 to 137541, in units of 10⁻⁵ (Particle Data Group 2025) |

Choices made in writing them, each open to correction:

- **G11 is stated as a physical number, not as γ.** A derived number has to come from declared measured inputs by
  a formula, and γ − 1 near zero can't be reached that way. So the target is the delay coefficient for the Sun in
  picoseconds, and the window is Cassini's γ carried onto it. Its source line says "inferred through the PPN delay
  model", so a theory with no such quantity may answer that it would refit the raw Doppler data.
- **L7 needs a new optional kit, `Emission`** (a system's mass before and after, and the energy it gives off). The
  three are declared pieces, so a thin model can pass it; the README's list of weak goals says so.
- **Q10 needs a table of chances for the square on the `Quanta` kit** (`square`, with a default so no existing
  sheet has to change), and a new shared kit, [RealityCheck/Contextual.lean](RealityCheck/Contextual.lean), which
  proves that results fixed in advance, and any weighted mix of them, keep the sum within 4
  (`noncontextual_misses_q10`). Like Q5, a table of chances can pass it; the proved bound carries the content.
- **Q11 is tagged particles and nuclei only**, though it is listed beside the electron's moment (Q8, which is also
  quantum and atomic): it is a storage-ring measurement of a particle, not of an atom or a single trapped system.

### G6 and F5, reworded to match the split

Neither goal changed, and neither asks for anything more or less than before. Only the "measured" text moved:

- **G6** no longer quotes the binary pulsar's orbital decay; it ends "The binary pulsar's shrinking orbit is its
  own target, G10." Its Lean goal never held that number.
- **F5** no longer quotes the Higgs mass; it says "Its mass is its own target, N6." Its Lean goal never held it.

### Counts

62 targets count. By domain: gravity 12, light and electromagnetism 5, quantum and atomic 16, particles and nuclei
23, heat and information 4, cosmology 9, spacetime and motion 10. 15 targets sit in more than one domain (L7 is
the new one). [examples/Degenerate.lean](examples/Degenerate.lean) now proves an empty-handed model fails all 44
statement goals, L7 and Q10 included. docs/PREDICTIONS.md has the six as counted rows.

### The sample theories, re-scored

Two of the six are now met, each by a typed Lean proof:

- **General relativity meets G11**, the same way it meets G3: the sheet writes the formula 2GM/c³ in declared
  inputs (the Sun's GM and c) and Lean proves the value, 9850982 picoseconds, lands in the window for inputs
  within two standard deviations. The formula is the theory's word and is labelled so; it is not derived in Lean
  from the field equations.
- **Quantum mechanics meets Q10**, on its own two-spin model: Peres and Mermin's square on the singlet state, with
  each row's and column's chances worked out by Lean from the operators and the state. The sum is 6. That the
  three measurements of a row or column commute is used to write the chances and is not itself proved there.

G10 is not met by general relativity's sheet: the quadrupole formula needs 5/3 powers the rational sheet can't
take, so it is marked "Not yet in Lean". Nobody meets L7, Q11 or N6.

| Theory | In its own domains, before | Now | Whole list, before | Now |
|---|---|---|---|---|
| Newton | 2 of 19, ruled out 11 | 2 of 22, ruled out 14 | 2 of 56 | 2 of 62 |
| Maxwell | 0 of 5 | 0 of 5 | 0 of 56 | 0 of 62 |
| Special relativity with Maxwell | 4 of 13 | 4 of 14 | 4 of 56 | 4 of 62 |
| Bohr's atom | 0 of 15 | 0 of 16 | 0 of 56 | 0 of 62 |
| General relativity | 1 of 19 | 2 of 22 | 1 of 56 | 2 of 62 |
| Quantum mechanics | 6 of 15 | 7 of 16 | 6 of 56 | 7 of 62 |
| The Standard Model | 0 of 39 | 0 of 43 | 0 of 56 | 0 of 62 |
| ΛCDM | 0 of 9 | 0 of 9 | 0 of 56 | 0 of 62 |
| Standard Model + general relativity | 0 of 56 | 0 of 62 | 0 of 56 | 0 of 62 |
| String theory | 0 of 56 | 0 of 62 | 0 of 56 | 0 of 62 |
| Loop quantum gravity | 0 of 56 | 0 of 62 | 0 of 56 | 0 of 62 |

Newton's three new ruled-out answers are in his own domains: no gravitational waves (G10), no radar delay
(G11), and mass that is kept whatever energy leaves (L7). The Standard Model takes the Higgs mass as an input (N6)
and its Q11 answer says the value depends on the hadronic input. Every sheet answers all six; the notes on each
page say why.

## Dec 5, 2026: theories are graded on the domains they claim; an overlap tier for where domains meet

The owner, on why a theory should not be marked down for what it never claimed: "these theories aren't claiming to
cover everything on their own"; "they're claiming to cover what they cover, but then they don't agree with each
other in certain areas." His standing rule is that the targets are mostly experimental results. He approved the
plan with "Make it so".

**No target changed.** No wording, window or goal moved, and no id. This entry is about grouping and scoring only.
Met still needs a typed Lean proof, and the audit still allows only propext, Classical.choice and Quot.sound.
[docs/DOMAINS.md](docs/DOMAINS.md) is the page for all of it.

### Domains

Every target now carries one or more of seven domains, written on the target in Lean (`Target.domains`, a list of
`Domain`) and shown as a column in TARGETS.md. Lean proves that every target has a domain and every domain has a
target. Counts, over the 56 that count:

| Domain | Targets |
|---|---|
| Gravity | 10 |
| Light and electromagnetism | 5 |
| Quantum and atomic | 15 |
| Particles and nuclei | 20 |
| Heat and information | 4 |
| Cosmology | 9 |
| Spacetime and motion | 9 |

14 targets sit in two or three domains: M2, M5, M6, M7, M11 and Q8 (quantum, particles), M12 (particles,
cosmology), G9 (gravity, cosmology), L1 (motion, light), C4 (particles, light), N1 (light, quantum), N4 (gravity,
particles), T4 (heat and information, quantum, motion) and K3 (cosmology, heat and information, light). The rule:
tag by what was measured and what the statement is about, not by which theory explains it, and never to help or
hurt a theory. The nine sections of TARGETS.md are unchanged.

### Scoring

- A sheet declares the domains it claims (`domains := [.gravity, .motion]`). Its headline is met out of the
  targets in those domains: `Met 1 of 19 in its own domains`. The four figures (met, true but not yet in Lean,
  inputs needed, ruled out) are counted within the domain.
- Targets outside its domains are shown as "outside its domain". They count neither for nor against it, and the
  sheet's own answer is still printed beside each.
- The whole-list figure is printed beside every headline, labelled "Whole list", so nothing is hidden.
- A sheet that declares no domain is graded on the whole list, so an empty declaration can't shrink the test.
  The size of the test is in the score, the number of domains declared is shown on the page and in the
  comparison table, a made-up domain does not compile, and CI checks every sample sheet's declaration.
- The badge reads `m of N derived in its domains` when N is not the whole list.

### The overlap tier

A separate tier for where domains meet and data is scarce or absent, starting with the owner's three examples.
These are **consistency requirements, not measurements**. They have their own ids, they are not experimental
targets, and they are never counted in the experimental score. Each says what it is grounded in
([RealityCheck/Overlap.lean](RealityCheck/Overlap.lean); the end of TARGETS.md). None has a Lean goal yet, so none
can be shown as met: a theory's answer is a label.

- **O1, black hole interiors.** The theory's equations keep giving finite answers for what falls in. Grounded in
  Penrose's singularity theorem (1965); nothing inside a horizon has been observed.
- **O2, the very early universe.** The theory's history can be followed back past the first minutes with finite
  answers. Grounded in the Hawking and Penrose theorems (1970) and Borde, Guth and Vilenkin (2003); nothing
  before the first minutes has been measured.
- **O3, black hole entropy.** Counting the theory's own states gives a quarter of the horizon area in Planck
  units, with the ¼ not put in. This is the Bekenstein–Hawking area formula, **a theoretical result and not a
  measurement**: Hawking radiation has never been detected.

Three more candidates (black hole evaporation keeping information, the gravity of a mass in superposition, and
general relativity's quantum corrections at low energy) are listed in TARGETS.md under "Proposed for the overlap
tier, awaiting approval". They are not in the tier.

### Theories that claim to unify

A sheet with `unifies := true` is graded on every domain, and the overlap tier is shown beside its score, apart.
String theory claims it. Loop quantum gravity is treated as claiming it: it does not claim to unify the forces,
but it claims a quantum theory of gravity with the Standard Model's matter, and the overlap tier is where its
headline results are. The Standard Model with general relativity declares all seven domains and is graded on all
56, but does not claim to unify: it is two theories side by side, known not to agree where gravity and quanta
meet. Root Composition claims to unify, and its sheet (in its own repo) now says so.

### The sample theories, re-scored

| Theory | Declares | Before (whole list) | Now, in its own domains | Whole list now |
|---|---|---|---|---|
| Newton | gravity; spacetime and motion | met 2 of 56, ruled out 16 | met 2 of 19, ruled out 11 | met 2 of 56, ruled out 16 |
| Maxwell | light and electromagnetism | met 0 of 56, ruled out 1 | met 0 of 5, ruled out 1 | met 0 of 56, ruled out 2 |
| Special relativity with Maxwell | spacetime and motion; light and electromagnetism | met 4 of 56, ruled out 1 | met 4 of 13, ruled out 1 | met 4 of 56, ruled out 2 |
| Bohr's atom | quantum and atomic | met 0 of 56, ruled out 1 | met 0 of 15, ruled out 1 | met 0 of 56, ruled out 1 |
| General relativity | gravity; spacetime and motion | met 1 of 56, ruled out 1 | met 1 of 19, ruled out 1 | met 1 of 56, ruled out 1 |
| Quantum mechanics | quantum and atomic | met 6 of 56, ruled out 5 | met 6 of 15, ruled out 1 | met 6 of 56, ruled out 5 |
| The Standard Model | particles; quantum; light; spacetime and motion | met 0 of 56, ruled out 1 | met 0 of 39, ruled out 1 | met 0 of 56, ruled out 1 |
| ΛCDM | cosmology | met 0 of 56, ruled out 0 | met 0 of 9, ruled out 0 | met 0 of 56, ruled out 0 |
| Standard Model + general relativity | all seven | met 0 of 56, ruled out 2 | met 0 of 56, ruled out 2 | the same |
| String theory | all seven (claims to unify) | met 0 of 56, ruled out 0 | met 0 of 56, ruled out 0 | the same |
| Loop quantum gravity | all seven (claims to unify) | met 0 of 56, ruled out 0 | met 0 of 56, ruled out 0 | the same |

No theory meets a target it did not meet before, and none lost one. Two answers changed, both on K3 (the
blackbody afterglow), on the sheets for Maxwell and for special relativity with Maxwell: from "not yet (says
nothing about this)" to **ruled out**. Both sheets already said the theory fails on the light from hot bodies,
but they had put that failure on Q7 (hydrogen's lines), which is outside their domains. K3 is the target that
asks for the blackbody curve, and it is tagged light, so the failure now sits where it belongs and still counts.
Without that fix, grading by domain would have hidden Maxwell's one real failure.

### In the code

- `Domain`, `Target.domains`, `Overlap`, and on a sheet `domains`, `unifies` and `overlap`
  (RealityCheck/Basic.lean). All three sheet fields have defaults, so a sheet written before today builds
  unchanged and is graded on the whole list. The core layer is still core Lean only.
- The target shorthand gained one argument: `t id area domains form ...`.
- The run's JSON gained `domains`, `declared`, `scope`, `unifies`, `wholeList`, `overlap`, and on each target
  `domains` and `inDomain`. `headline` is now the figure in the theory's own domains.
- The exit code is unchanged: the run still fails until every one of the 56 targets is met.


## Dec 5, 2026: a record of which came first, prediction or measurement

The owner asked to "show where experimental results were predicted before, like where theory predicted experimental
results and which theory predicted it." [docs/PREDICTIONS.md](docs/PREDICTIONS.md) is that record: one row for each of
the 56 counted targets and each of the 8 proposals, with the theory and year, the first measurement and year, and the
sources read. Of the counted targets, 22 were predicted first, 22 were measured first and 12 are mixed. A timeline
figure, docs/predictions-timeline.svg, sits at the top of the page. Both files are written by `scripts/predictions.py`.
Dates that could not be checked against a source are marked unconfirmed. Documentation only: no target's wording,
goal, score or Lean file changed.

## Dec 5, 2026: proposed L7 reworded as a measurement

The owner said a formula is not an experimental result: "what I want is the experimental result ... of that 2005 study."
Proposed L7 is now worded as the measurement only, the mass a nucleus loses when it gives off gamma rays set against
the gamma rays' energy (Rainville et al., Nature 438, 1096, 2005), with no formula in its name. It is still a proposal
and does not count.

## Dec 5, 2026: every target audited; calculus added; the list is now 56

Two things landed together.

**Calculus.** Reality Check now has three layers. The core layer is unchanged in kind: core Lean only, compiled
with plain `lean`, so a core-only answer sheet builds exactly as before. The new calculus layer
(`RealityCheckCalculus`) depends on Mathlib, pinned to release v4.36.0, and gives a theory the real numbers,
derivatives, exponentials and square roots. A third layer (`RealityCheckPhyslib`) restates results proved in
[PhysLean](https://github.com/HEPLean/PhysLean) (the `Physlib` package, pinned to v4.36.0, which itself pins
the same Mathlib release) under plain names, with credit on each. CI fetches Mathlib's prebuilt files and never
builds it from source, and the kits audit covers all three layers.

**The audit.** Five reviewers went through all 60 targets, one family each, and a sixth cross-checked them and
re-opened the sources. Three questions were asked of each target: is it a real, settled observation; does the
Lean goal say what was observed, no more and no less; and could the established theory that explains it meet the
goal once formalized? The summary is [docs/TARGET-AUDIT.md](docs/TARGET-AUDIT.md) and the full notes are in
[docs/audit/](docs/audit/) ([FINAL.md](docs/audit/FINAL.md) is the cross-check the changes follow). This entry
lists what happened to every target.

Counts: **17 kept, 39 restated, 4 merged, none retired outright. 56 targets count** (the 60, less M3, L6, Q4 and
T1). Scores before and after are not comparable. Every id is still listed; a merged id never counts and is never
reused.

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

**Split: proposed, not done**

The audit proposes two splits. Both wait for the owner's yes, so no new id exists and nothing new counts:

- **G6** would keep the speed and shape of gravitational waves, and the binary pulsar's orbit decay would become
  a new derived number (proposed id G10). Until then G6 is one restated target.
- **F5** would keep the spin-0 boson and its couplings, and its mass would become a new number (proposed id N6).
  Until then F5 is one restated target.

Six candidate new targets are also proposed and none is added: the 2005 comparison of mass lost with gamma-ray energy given off (L7), the Cassini radar delay
(G11), contextuality (Q10), the muon's magnetic anomaly as measured (Q11), the light neutrino count (M13) and
Gravity Probe B's geodetic drift (G12). All eight are listed under "Proposed, awaiting approval" in
[TARGETS.md](TARGETS.md).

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
- **L1**: stated on squared speeds, sources corrected. The audit's Fizeau clause (how speeds compose, as a
  window) is **left out for now**: its number was not confirmed against the source, and an unconfirmed number
  may not set a window that scores a target. **L2**: boosts keep the interval, so Galileo no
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

### Provisional

Where a tolerance or a source was not re-opened, the target carries a note saying which part (M2, F1, G2, G4,
G7, L1, Q7, K3, K5). No unconfirmed number sets a window that scores a target. **G7 can't be met by anyone
yet**: its window waits until the mass and distance of the black hole at our galaxy's centre are confirmed.

### The sample sheets, re-scored

Each sheet's headline is now four figures. Only the first is the score.

| Theory | Met | True but not yet in Lean | Inputs needed | Ruled out |
|---|---|---|---|---|
| Newton's mechanics and gravity | 2 of 56 (C1, C2) | 4 | 0 | 16 |
| Maxwell's electromagnetism | 0 of 56 | 7 | 0 | 1 |
| Special relativity | 4 of 56 (L1, L2, L4, L5) | 6 | 0 | 1 |
| Bohr's atom | 0 of 56 | 1 | 0 | 1 |
| General relativity | 1 of 56 (G3) | 10 | 5 | 1 |
| Quantum mechanics | 6 of 56 (M5, Q2, Q3, Q5, Q6, T4) | 8 | 0 | 5 |
| The Standard Model | 0 of 56 | 28 | 3 | 1 |
| ΛCDM | 0 of 56 | 4 | 3 | 0 |
| Standard Model + general relativity | 0 of 56 | 37 | 4 | 2 |
| String theory | 0 of 56 | 30 | 0 | 0 |
| Loop quantum gravity | 0 of 56 | 7 | 0 | 0 |

- Every met target was proved again against its restated goal. Newton's model now has positions in its state
  (two bodies pushed apart by a constant force), so its evolution is a real flow. Special relativity's proofs are
  on squared speeds and distances. Quantum mechanics' Q5 is now a table of joint chances for the singlet, with no
  signal either way proved, Tsirelson's bound, and rational settings that reach 82/29 ≈ 2.8276; its Q3 proves the
  three-path term is exactly zero.
- General relativity's G3 is new: light bending as 4GM/(c²R), worked out from the Sun's GM and radius, c and π,
  and proved to lie in the measured window. The formula is the theory's weak-field result and is written on the
  sheet, not derived in Lean from the field equations.
- Answers that said "checked" for a derivation in the literature now say "Not yet in Lean" and name a source.
  Measured constants a theory takes as given (the fine-structure constant, Newton's G, the cosmological
  constant) now say "Input".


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
