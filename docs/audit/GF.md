# Reality Check audit: G1 to G9 (gravity) and F1 to F5 (forces)

Reviewer pass, Dec 5, 2026. Read-only on the repo (commit state of /home/claude/reality-check on that day).
Read: README.md, TARGETS.md, CHANGELOG.md, RealityCheck/Goals.lean, Model.lean, Targets.lean, Run.lean, and the
G and F answers on every sheet in Theories/.

How to read the source marks: **[web]** = I opened the source today and the number is there. **[mem]** = from
memory of the paper, not re-opened today; check before it goes in the repo.

Each section has eight points: 1 backing, 2 settled?, 3 statement check, 4 overlap, 5 verdict, 6 which theory,
7 the experimental result it should rest on, 8 proposed experimental restatement.

## Three things that cut across all fourteen

**A. The number-goal cap collides with "checks should be experimental results".** Run.lean caps every number
goal at Adapted (`Goal.isNumber`), because a theory can write any integer into `predict`. If most targets become
measured numbers, then under today's rule almost nothing can ever count as Derived. Two ways out, and I use the
second in my proposals wherever I can: (i) leave the cap and accept a near-zero score for everyone; (ii) state the
measurement as a **statement about the theory's pieces with the measured tolerance inside it** (for example
"clock rates differ by ΔU/c² to within 5 parts in 10⁵"), so Lean checks that the number comes out of the handed-over
pieces and it can count. Where the measured thing can't be a function of a kit piece yet, I say so.

**B. "For all masses, at long range" is false of general relativity and QED.** G2 and F1 pick the range R before
the masses or charges (`∃ R, ∀ m₁ m₂ r, R ≤ r → …`). Newton and Maxwell pass because they are exactly linear.
General relativity does not: for any R there are masses whose horizon is bigger than R. QED does not either: for
any R there are charges big enough that the field at R passes the pair-creation field. Both are fixed by putting
the masses (charges) before R, or by bounding them. Details under G2 and F1.

**C. Dimensionful windows carry convention error.** G3's window (±0.35 mas) is narrower than the spread from
which solar radius you call "the limb" (1.7512″ for 695,700 km, 1.7504″ for 696,000 km, 1.7496″ for 696,342 km; my
arithmetic, 4GM/c²R). F5 is in MeV, which needs a unit conversion the theory has to import. Dimensionless ratios
avoid both.

---

## G1. Everything falls the same way

1. **Backing.** MICROSCOPE final result: η(Ti, Pt) = [−1.5 ± 2.3 (stat) ± 1.5 (syst)] × 10⁻¹⁵, Touboul et al.,
   PRL 129, 121102 (2022) [web: https://arxiv.org/abs/2209.15487]. Also Eöt-Wash torsion balances (Be–Ti, Be–Al,
   about 10⁻¹³; Schlamminger et al. 2008 [mem]) and lunar laser ranging for bodies with gravitational self-energy
   (about 10⁻¹³ [mem]).
2. **Settled?** Settled **bound**, raw. Not an exact fact: only two materials at 10⁻¹⁵, a handful at 10⁻¹³.
3. **Statement check.** Lean: `∀ b₁ b₂ s, fall b₁ s = fall b₂ s`, exact equality of whole paths, plus two bodies
   exist and the path depends on the start.
   - *Stricter than the observation.* A theory with a composition-dependent difference of 10⁻¹⁸ is not ruled out
     by any experiment but is locked out here. The Dec 5 changelog loosened M2, K3 and Q5 for exactly this reason;
     G1 was missed.
   - *Too weak the other way.* Nothing ties `fall` to gravity. A theory with no gravity at all passes: free bodies
     all move the same way from the same start. Body := Bool, fall _ s := s passes.
   - General relativity meets the exact form for test bodies (geodesics). Spinning or charged or extended bodies
     don't follow the same path even in GR, so "every body" needs "small, uncharged, non-spinning test body".
4. **Overlap.** None exact. G5 follows from G1 plus special relativity in most frameworks (Schiff's conjecture)
   but is tested separately, so both stand.
5. **Verdict: RESTATE** (loosen to the measured bound, tie to an acceleration).
6. **Theory.** GR and Newton: true of the theory, not yet in Lean (Newton's could be done in core Lean today).
7. **Experimental result.** Two test masses of titanium alloy and platinum alloy in orbit fall toward Earth with
   accelerations that differ by η = (−1.5 ± 2.3 ± 1.5) × 10⁻¹⁵ of the acceleration. Raw: a differential
   accelerometer signal at the orbital frequency; no theory of gravity in the reduction.
8. **Proposed restatement.** "Predict the Eötvös ratio for titanium against platinum falling toward Earth; match
   if it lies in −7 to +4 (units of 10⁻¹⁵, 2σ with stat and syst added in quadrature)." As a countable statement
   (needs a new piece `accel : Body → Start → sc.S`):
   ```lean
   def G1 (g : Gravity sc) : Prop :=
     (∃ b₁ b₂ : g.Body, b₁ ≠ b₂) ∧ (∃ b s, g.accel b s ≠ 0) ∧
     ∀ b₁ b₂ s, (g.accel b₁ s - g.accel b₂ s) * (g.accel b₁ s - g.accel b₂ s) * ofInt (10^28)
       ≤ g.accel b₁ s * g.accel b₁ s
   ```
   That is |a₁ − a₂| ≤ 10⁻¹⁴·|a₁|, written with squares so no absolute value is needed. The "some acceleration is
   not zero" clause is what stops a theory with no gravity from passing. Not compiled; a sketch.

## G2. Gravity pulls as 1/r²

1. **Backing.** Lab: inverse-square holds down to 52 µm, Lee et al., PRL 124, 101101 (2020) [mem]. Solar
   system and Earth–Moon: Yukawa-type departures bounded to roughly 10⁻⁸ to 10⁻¹¹ of gravity between 10⁸ and
   10¹² m (review: Adelberger, Heckel and Nelson, Annu. Rev. Nucl. Part. Sci. 53, 77, 2003 [mem]).
2. **Settled?** Settled bound **inside the tested band** (about 50 µm to a few tens of AU). Not settled beyond:
   at galaxy scale this is exactly what G9 questions, and at the largest scale the accelerating expansion (K2)
   means the far limit is not 1/r² in general relativity with a cosmological constant.
3. **Statement check.** Lean: `∃ G > 0, ∀ ε > 0, ∃ R, ∀ m₁ m₂ r, 0 < m₁ → 0 < m₂ → R ≤ r → pull·r² within ε of G m₁m₂`.
   - *Asks for the limit r → ∞, which nobody has measured*, and which GR with Λ, and any MOND-like theory, does
     not have. So ΛCDM read literally fails G2 and a MOND theory that passes G9 fails G2. The observation is a band.
   - *Uniform in the masses* (point B above): GR fails the literal statement; the relative correction is of order
     Gm/rc², not bounded over all m at fixed r.
   - Newton passes by writing `pull := G·m₁·m₂/r²`; that's fine, it is Newton's axiom.
   - The words say "grows with mass and never cancels"; the Lean has that through G > 0 with positive masses. Fine.
4. **Overlap.** N4 uses G and Coulomb's k as numbers; not a duplicate. In tension with G9 (see there).
5. **Verdict: RESTATE** (band instead of limit; masses bounded or quantified first).
6. **Theory.** Newton: true, provable in core Lean now. GR: true as the weak-field limit inside the band; fails
   the literal statement for the two reasons above.
7. **Experimental result.** Torsion-pendulum force between masses at 52 µm to millimetres shows no departure from
   1/r² larger than gravity itself (Lee 2020); planetary and lunar ranging bound departures to about 10⁻⁸ or
   better at 10⁸ to 10¹² m. Raw at lab scale. The planetary bounds come out of ephemeris fits done in the PPN
   framework (fitted); raw data: radar and laser ranges.
8. **Proposed restatement.** "Over the tested band, the pull times r² is the same constant times m₁m₂ to within
   the measured tolerance." Structure, with the two numbers to be read off the published exclusion plot:
   ```lean
   def G2 (g : Gravity sc) : Prop :=
     ∃ G M R₁ R₂ : sc.S, 0 < G ∧ 0 < M ∧ 0 < R₁ ∧ ofInt (10^15) * R₁ ≤ R₂ ∧
       ∀ m₁ m₂ r, 0 < m₁ → m₁ ≤ M → 0 < m₂ → m₂ ≤ M → R₁ ≤ r → r ≤ R₂ →
         Near (g.pull m₁ m₂ r * (r * r)) (G * m₁ * m₂) (G * m₁ * m₂ / ofInt 100)
   ```
   10¹⁵ is roughly 50 µm to 30 AU with room; 1/100 is a safe tolerance across the whole band (much tighter at
   solar-system scale, looser at 50 µm). Tighten both against Adelberger et al.'s plot before adopting.

## G3. Light grazing the Sun bends

1. **Backing.** Eddington 1919 (about 20 to 30 %); VLBI of quasars near the Sun: γ = 0.99983 ± 0.00045, Shapiro
   et al., PRL 92, 121101 (2004) [mem for the ±0.00045; Lambert quotes its statistical error as ±0.00026, web];
   γ = 0.99984 ± 0.00015 with "cannot be estimated at better than 2 × 10⁻⁴", Lambert and Le Poncin-Lafitte, A&A
   499, 331 (2009) [web: https://arxiv.org/abs/0903.1615].
2. **Settled?** Settled fact with a settled size, to about 2 parts in 10⁴.
3. **Statement check.** Number goal: 1.7508″ to 1.7515″ "at the limb".
   - Nobody measures at the limb; VLBI sources sit degrees from the Sun and the limb figure is an extrapolation
     through the 1/b law with γ. The label "fitted" is right.
   - The window is narrower than the limb convention (point C). A correct theory using 696,000 km fails.
   - GR's own figure is fine (1.7512″ with the IAU nominal radius).
4. **Overlap.** Same PPN γ as the Shapiro radar delay (Cassini: γ − 1 = (2.1 ± 2.3) × 10⁻⁵, Bertotti et al.,
   Nature 425, 374, 2003 [mem]), which is ten times sharper and is not on the list. Not a duplicate of G4 (β) or G5.
5. **Verdict: RESTATE** (dimensionless coefficient; drop "at the limb").
6. **Theory.** GR: true, number goal, caps at Adapted today. Newton: ruled out (half the value), correctly marked.
7. **Experimental result.** The apparent positions of radio sources shift by an angle that, for a ray passing at
   distance b from the Sun, is (1 + γ)/2 × 4GM☉/(c²b) with γ = 0.99984 ± 0.00015 to ± 0.00045 depending on the
   analysis. GM☉ is read from planetary orbits (Kepler), so the ratio is close to raw; the fit to group delays is
   done with the PPN delay model (fitted). Raw data: the VLBI group delays (IVS archive).
8. **Proposed restatement.** "Predict the bending angle of a light ray passing the Sun, as a multiple of
   GM☉/(c²b): match in 3.9992 to 4.0008 (units of 10⁻⁴: 39992 to 40008)." Half that, 2, is the Newtonian
   particle value, so the window separates the two cleanly. Consider giving the Cassini delay as a second measured
   number under this id rather than a new target (same effect on light, same number in every metric theory).

## G4. Mercury's extra perihelion turn

1. **Backing.** Le Verrier 1859; Clemence 1947: observed total 574.10 ± 0.65″/century [web: Wikipedia, Tests of
   general relativity, citing Clemence]. MESSENGER ranging: 1 − β = (−2.7 ± 3.9) × 10⁻⁵, and a relativistic part
   of 42.9799 ± 0.0009″/century, Park et al., AJ 153, 121 (2017) [web: MIT DSpace copy].
2. **Settled?** Settled fact and size.
3. **Statement check.** Number goal 42.90 to 43.06.
   - **The quoted "42.98 ± 0.04" is not a measurement I could trace.** Park et al. say plainly their 42.9799 is a
     model output: integrate the ephemeris with and without relativity and take the difference, with the error
     coming from the fitted β and Cassini's γ. The only direct figure is Clemence's total, and
     574.10 − 532.30 (planets) − 0.03 (Sun's oblateness) = 41.77 ± 0.65, which is 1.9σ below 42.98. The repo's
     label "fitted: residual from ephemerides in the PPN framework" is honest; the ± 0.04 needs a source or should go.
   - "Extra turn beyond Newton" presumes the theory has a Newtonian part to subtract. Acceptable: any theory
     meeting G2 has one.
   - Window is generous against MESSENGER, fine for GR (42.98).
4. **Overlap.** Tests β; G3 tests γ; G8 a third combination. In PPN terms the three are independent.
5. **Verdict: KEEP**, with the source fixed and the "given" data stated.
6. **Theory.** GR: true, number goal. Newton: ruled out (0), correctly marked.
7. **Experimental result.** Radar and spacecraft ranges to Mercury (1960s onward; MESSENGER 2011 to 2015) are
   fitted by an orbit whose perihelion advances 575.31″/century in total, of which Newtonian pulls of the planets
   give 532.30 and the Sun's shape 0.03. Fitted through the PPN equations of motion. Raw data a theory could refit:
   the MESSENGER range measurements and planetary radar ranges.
8. **Proposed restatement.** "Given Mercury's orbit (semi-major axis, eccentricity, period) and the Sun's GM as
   data, predict the perihelion advance left after Newtonian planetary pulls and the Sun's oblateness: match in
   42.90 to 43.06″/century (hundredths: 4290 to 4306)." Keep the window until a traced 2σ figure replaces it; the
   MESSENGER β bound would support ± 0.004.

## G5. Clocks run slower lower down

1. **Backing.** Pound and Rebka 1960 (10 %), Pound and Snider 1965 (1 %); Gravity Probe A hydrogen maser rocket,
   7 × 10⁻⁵, Vessot et al., PRL 45, 2081 (1980) [web: Wikipedia quotes 0.007 %]; Galileo satellites 5 and 6:
   α = (0.19 ± 2.48) × 10⁻⁵, Delva et al., PRL 121, 231101 (2018) [web: https://arxiv.org/abs/1812.03711], and
   (4.5 ± 3.1) × 10⁻⁵, Herrmann et al., same issue [mem]; 33 cm, Chou et al., Science 329, 1630 (2010) [mem].
2. **Settled?** Settled fact, size settled to 2.5 parts in 10⁵. Raw (a clock comparison; the potential
   difference is from the Newtonian orbit).
3. **Statement check.** Lean: rate(p) − rate(p′) = (φ − φ′)/c² up to K(φ² + φ′²)/c⁴; a place with φ = 0; places
   with φ as weak as you like but nonzero; c > 0.
   - Says what the words say, with the sign right. GR meets it (rate = √(1 + 2φ/c²), K = 2 works outside the horizon).
   - First order only is the right call: second order isn't measured.
   - Quirk: "some place has potential exactly 0" means a place at infinity; a theory with a lattice or a closed
     universe has to add one by hand. Minor. Note the tolerance uses φ itself, so the zero of potential matters;
     acceptable since the weak-potential clause pins it.
   - Passable by `clockRate := potential/c²` on Place := numbers. That is the first-order law itself, so fair.
4. **Overlap.** None exact. Related to L5 (moving clocks), different effect.
5. **Verdict: KEEP** (add the measured tolerance so it is an experimental statement).
6. **Theory.** GR: true, not yet in Lean (needs a square root or an approximate rate; no differential geometry
   needed, so this is one of the first G targets a GR sheet could actually prove). Newton: ruled out, correctly.
7. **Experimental result.** Two hydrogen masers on Galileo satellites in eccentric orbits tick against ground
   clocks at a rate that follows (1 + α)·ΔU/c² with α = (0.19 ± 2.48) × 10⁻⁵ as they rise and fall 8,500 km each
   orbit. Raw.
8. **Proposed restatement.** "Predict the fractional rate difference of two clocks as a multiple of ΔU/c²: match
   in 0.99995 to 1.00005 (2σ)." Structural part stays because the first-order law is the measured thing; add the
   tolerance: replace the exact first-order term by `Near … ((φ − φ′)/c²) (5·|φ − φ′|/(10⁵c²) + second-order term)`.

## G6. Gravitational waves: speed, two polarizations, orbit decay

1. **Backing.** Speed: GW170817 with GRB 170817A, −3 × 10⁻¹⁵ ≤ (v − c)/c ≤ +7 × 10⁻¹⁶, Abbott et al., ApJL 848,
   L13 (2017) [mem]. Decay: PSR B1913+16, measured-to-GR ratio 0.9983 ± 0.0016, Weisberg and Huang, ApJ 829, 55
   (2016) [web: https://arxiv.org/abs/1606.02744]; intrinsic Ṗ_b = (−2.398 ± 0.004) × 10⁻¹², GR −2.40263 [mem].
   Polarization: pure tensor strongly favoured over pure vector or pure scalar for GW170817 (Abbott et al., PRL
   123, 011102, 2019 [mem]).
2. **Settled?** Speed: settled bound (raw apart from an assumed emission delay of 0 to 10 s). Decay: settled.
   Two tensor polarizations: settled only as "pure vector and pure scalar are out"; a small extra mode mixed in
   is weakly bounded.
3. **Statement check.** Three claims in one goal, plus a number.
   - Because the goal carries an interval, `isNumber` is true and **the whole target caps at Adapted**: the
     structural part (speed, spin 2) can never count however well a theory proves it.
   - `waveSpeed = c` exactly: stricter than the 10⁻¹⁵ bound (same issue as G1).
   - "Exactly two modes turning by twice the angle" is general relativity's answer. It is meetable by GR and it is
     categorical, so I'd keep it structural, but the text should say "bound: no pure scalar or vector".
   - The decay number is only predictable given the two masses, and the masses come from GR's reading of two other
     timing parameters. The target text says so under "how it was got" but the goal doesn't say what is given.
4. **Overlap.** The speed clause is one instance of L1 and L4 (one top speed, nothing outruns light). It is still
   its own observation: gravity is not instantaneous. Keep, cross-reference.
5. **Verdict: RESTATE and SPLIT.** G6 keeps speed and polarization (structural, countable). The pulsar decay
   becomes its own number target under a new id (ids are permanent; it would be G10).
6. **Theory.** GR: all three true, none in Lean. Newton: ruled out, correctly.
7. **Experimental result.** (a) A gravitational-wave signal and a gamma-ray burst from the same merger 40 Mpc
   away arrived 1.7 s apart, so the two speeds agree to between −3 × 10⁻¹⁵ and +7 × 10⁻¹⁶. Raw apart from the
   assumed emission delay. (b) The binary pulsar's orbital period shrinks by (2.398 ± 0.004) × 10⁻¹² s/s after
   removing the galaxy's acceleration. The pulse arrival times are raw; the masses are GR-inferred. Raw data a
   theory could refit: the timing observables themselves (period 7.75 h, eccentricity 0.617, periastron advance
   4.2265°/yr, Einstein delay 4.3 ms [mem]).
8. **Proposed restatement.** G6: "Gravitational waves travel at light speed to within the measured bound
   (`−3·c ≤ (waveSpeed − c)·10¹⁵ ≤ 0.7·c`… i.e. within 10⁻¹⁴ of c), and carry the two spin-2 modes." Structural
   on purpose: which modes exist is a yes-or-no fact, and the speed is a bound, not a number to hit. New G10:
   "Given PSR B1913+16's orbital period, eccentricity, periastron advance and Einstein delay as data, predict its
   orbital period change: match in −2406 to −2390 (10⁻¹⁵ s/s)."

## G7. Black holes exist and a merger never shrinks the horizon

1. **Backing.** LIGO–Virgo–KAGRA mergers since GW150914; EHT images of M87* (ring 42 ± 3 µas, 2019) and Sgr A*
   (ring 51.8 ± 2.3 µas, 2022) [mem]; area law: GW250114, remnant area larger than the two initial areas "to high
   credibility", LVK, PRL 2025 [web: https://arxiv.org/abs/2509.08054; the abstract gives no sigma, so I do not
   repeat the 4.4σ figure I remember from press coverage].
2. **Settled?** That dark compact objects of 5 to 10¹⁰ solar masses exist and merge: settled. That they have
   horizons: an inference (no surface seen), not an observation. The area law: one loud event plus a weaker
   earlier one (GW150914, about 95 %, Isi et al. 2021 [mem]), with both areas computed from masses and spins
   through the Kerr formula after matching GR templates. That is a consistency check of GR, not yet an
   independent measurement.
3. **Statement check.** Lean: three horizons, one merger, positive areas, A₁ + A₂ ≤ A₃.
   - All four pieces (Solution, horizon, area, merges) are declared by the theory. Solution := positive numbers,
     area := id, merges a b c := (c = a + b) passes. The README already admits this ("mergers still rest on which
     solutions the theory says merge"). It is the same weakness as T1.
   - "Horizon" is general relativity's word. The observation is a dark compact object.
   - Meetable by GR (Hawking 1971, classical).
4. **Overlap.** None.
5. **Verdict: RESTATE** toward things telescopes and detectors read off, and say plainly that the area clause is
   a GR-template result.
6. **Theory.** GR: true (theorem), not in Lean. Newton: correctly "partly" at most.
7. **Experimental result.** Two candidates. (a) Sgr A*: stars orbit an unseen 4.3 × 10⁶ solar-mass object 8.28 kpc
   away (GRAVITY, raw Keplerian orbits [mem]); the 1.3 mm image shows a ring whose inferred shadow diameter is
   (1 + δ) × 6√3 GM/(c²D) with δ = −0.08 ± 0.09 (EHT 2022, Paper VI [mem]). The ring-to-shadow step uses GR
   simulations (fitted). (b) GW250114: final area over the sum of initial areas is above 1. Fitted through GR
   templates; raw data: the public strain.
8. **Proposed restatement.** "Given Sgr A*'s mass and distance from stellar orbits as data, predict the diameter
   of its dark shadow in units of GM/(c²D): match in about 7.7 to 11.4 (2σ; tighten against EHT Paper VI)." Keep
   the area inequality as a second, clearly labelled clause ("the ratio of final to initial horizon area in
   GW250114 is above 1"). This one honestly can't be made a statement about kit pieces without a real strong-field
   kit, so it stays a number goal.

## G8. Frame dragging

1. **Backing.** Gravity Probe B: frame dragging −37.2 ± 7.2 mas/yr against GR's −39.2; geodetic −6601.8 ± 18.3
   against −6606.1, Everitt et al., PRL 106, 221101 (2011) [mem; Wikipedia page confirms 37 mas, 19 %, web].
   LAGEOS and LARES satellite results claim 2 to 10 % but their error budgets are disputed (noted as
   controversial on the Wikipedia page [web]).
2. **Settled?** Settled as a detection at about 5σ from zero (GP-B), size known to 19 %.
3. **Statement check.** Number goal 22.8 to 51.6 mas/yr. Says what was measured. Zero is outside the window, so it
   does reject "no dragging". "Raw" is fair: no gravity theory in the reduction (heavy instrument modelling, yes).
   The observed words "drags the space round it" are an interpretation; the observation is a gyroscope turning.
4. **Overlap.** In metric theories this is fixed by γ (G3) and one more PPN parameter, so it is not fully
   independent of G3, but it is a different phenomenon (the pull of a moving mass). Keep.
5. **Verdict: KEEP** (reword the observation; state the givens; consider adding the geodetic number).
6. **Theory.** GR: true, number goal. Newton: ruled out, correctly.
7. **Experimental result.** Four gyroscopes in a 642 km polar orbit drifted −37.2 ± 7.2 mas/yr in the direction
   of Earth's rotation and −6601.8 ± 18.3 mas/yr in the orbital plane, measured against the guide star IM Pegasi. Raw.
8. **Proposed restatement.** "Given Gravity Probe B's orbit and Earth's mass and spin as data, predict the
   gyroscope's drift (a) along Earth's rotation: 22.8 to 51.6 mas/yr, and (b) in the orbit plane: 6565 to 6638
   mas/yr." (b) is a 0.3 % test and costs nothing to add; two numbers under one id, as M11 does.

## G9. Galaxy rotation curves

1. **Backing.** Flat H I rotation curves: Bosma 1978; van Albada et al., ApJ 295, 305 (1985); Begeman, A&A 223,
   47 (1989) for NGC 3198. Across 153 galaxies the observed acceleration follows one function of the acceleration
   the visible matter would give, with 0.13 dex scatter: McGaugh, Lelli and Schombert, PRL 117, 201101 (2016)
   [web: https://arxiv.org/abs/1610.08981 by title; numbers mem].
2. **Settled?** The observation (speeds stay flat far past the light) is settled and raw (Doppler shifts of the
   21 cm line plus an inclination). The cause is open: unseen matter or a different law. So the target must not
   presume either.
3. **Statement check.** Number goal: "given the visible mass as data, predict the speed far out: 144 to 156 km/s".
   - **Distance error in the text.** "Out to 30 kpc" is Begeman's figure at the old Hubble-flow distance (about
     9.4 Mpc). With the Cepheid distance, 13.8 ± 0.5 Mpc, the same curve reaches about 45 kpc (Karukes, Salucci and
     Gentile, A&A 578, A13, 2015 [web: https://arxiv.org/abs/1501.06424]). The speed doesn't change; the radius
     and the visible mass (∝ D²) do.
   - **Leans toward one answer.** "Given the visible mass, predict the speed" is natural for modified gravity. A
     dark-matter theory predicts a halo only statistically for a given galaxy, with scatter well above ± 4 %, so it
     can only pass by fitting the halo to this curve (the ΛCDM sheet rightly marks itself forced fit). The words
     "faster than their visible matter explains" also assume Newtonian gravity as the baseline.
   - The window is a round figure and the target says so. SPARC lists V_flat = 150.1 ± 3.9 km/s for NGC 3198 [mem],
     which would make 2σ 142 to 158.
   - In tension with G2 as written: a theory that passes G9 without dark matter fails G2's r → ∞ limit.
4. **Overlap.** None exact. Related to K5 and the ΛCDM matter numbers; those are other reviewers'.
5. **Verdict: RESTATE** (fix the distance, name the baryonic model given, make both explanations able to pass).
6. **Theory.** GR or Newton with visible mass only: fails (ruled out), correctly marked. ΛCDM: forced fit,
   correctly marked. No established theory derives it; that is the honest state of the field and a good reason to
   keep the target.
7. **Experimental result.** The 21 cm line of NGC 3198 shows gas circling at 150 ± 4 km/s from about 10 kpc to
   about 45 kpc (D = 13.8 Mpc), where the starlight has dropped by a factor of more than a hundred. Raw. The
   visible mass used as input needs a stellar mass-to-light ratio (about 0.5 at 3.6 µm in SPARC), which comes from
   stellar population models (fitted, about 25 % uncertain).
8. **Proposed restatement.** "Given NGC 3198's stars and gas as mapped (SPARC mass model, D = 13.8 Mpc) and nothing
   else fitted to this galaxy, predict the rotation speed over the flat outer part: match in 142 to 158 km/s.
   Unseen matter is allowed if its amount for this galaxy comes out of the theory." A shape version is more robust
   to the mass-to-light ratio and distance: "predict the ratio of the speed at the last measured point to the
   peak speed: match in 0.9 to 1.1" (visible matter alone gives roughly 0.5 to 0.6; check against the SPARC file).
   Worth considering later: the one-function relation of McGaugh et al. as the general statement, of which
   NGC 3198 is one row.

---

## F1. Coulomb's 1/r², and light is the same field's wave

1. **Backing.** Exponent: force ∝ 1/r^(2+q), q = (2.7 ± 3.1) × 10⁻¹⁶, Williams, Faller and Hill, PRL 26, 721
   (1971) [mem]. Photon mass below 10⁻¹⁸ eV, PDG 2025 [web], which stretches the law to about 10¹¹ m. Light as an
   electromagnetic wave: Weber and Kohlrausch 1856 (ratio of electric to magnetic units ≈ 3.1 × 10⁸ m/s), Hertz
   1887; Rosa and Dorsey 1907 got the ratio to about 1 part in 10⁴ of c [mem].
2. **Settled?** Settled bound (exponent) and settled fact (light is electromagnetic). Raw.
3. **Statement check.** Lean: c > 0; Coulomb at long range with the same "R before the charges" shape as G2;
   some wave exists; every wave has speed c.
   - **Uniform in the charges** (point B): Maxwell passes; QED does not pass the literal statement.
   - **The two halves aren't connected.** `Wave` is a bare type. Wave := Unit, waveSpeed := c passes. The actual
     discovery, that the electric and magnetic force constants fix the wave speed, isn't in the goal because the
     model has no magnetic force.
   - "All waves move at c" exactly is stricter than the bounds on photon dispersion (same issue as G1, G6), and
     would lock out a discrete theory with a Planck-scale correction that no experiment excludes.
   - Short range is rightly left out (vacuum polarization changes the law below about 10⁻¹² m).
4. **Overlap.** The wave-speed clause restates part of L1 (light has the top speed) for another family's
   reviewer to weigh. N1 (α) is the strength; not a duplicate.
5. **Verdict: RESTATE.**
6. **Theory.** Maxwell: true; the Coulomb half is provable in core Lean now. QED/Standard Model: true at long
   range for fixed charges; fails the literal uniform statement.
7. **Experimental result.** (a) No field appears inside a charged closed conductor, which bounds the exponent's
   departure from 2 at (2.7 ± 3.1) × 10⁻¹⁶ (lab scale, tens of cm). (b) The ratio of the electrostatic to the
   electromagnetic unit of charge equals the measured speed of light to about 1 part in 10⁴ (Rosa and Dorsey).
   Both raw. Since 2019 the SI no longer fixes μ₀, so (b) is again a measurable relation.
8. **Proposed restatement.** "(a) Predict the exponent of the electric force law between lab charges as 2 + q:
   match q in −3.5 to +8.9 (10⁻¹⁶). (b) Predict the ratio √(k_e/k_m) of the electric to the magnetic force constant
   over the speed of light: match in 0.9998 to 1.0002 (confirm against Rosa and Dorsey)." For (b) the Quanta kit
   needs one more piece, the magnetic force between currents. Lean for (a), charges first:
   `∃ ke > 0, ∀ q₁ q₂, ∀ ε > 0, ∃ R, ∀ r, R ≤ r → Near (coulomb q₁ q₂ r * (r*r)) (ke*q₁*q₂) (ε * (ke*(q₁*q₁ + q₂*q₂)))`.

## F2. The weak force and handedness

1. **Backing.** Wu et al., Phys. Rev. 105, 1413 (1957); neutrino helicity −1.0 ± 0.3, Goldhaber, Grodzins and
   Sunyar 1958 [mem]; muon decay spectrum parameters ρ = 0.74977 ± 0.00026, δ = 0.75049 ± 0.00034 (TWIST 2011;
   V−A predicts 3/4 for both) [mem]. Against the wording: SLD's left-right asymmetry A_LR = 0.1514 ± 0.0022 [mem]
   shows the neutral weak force (Z) **does** act on right-handed electrons, just with a different strength.
2. **Settled?** Parity violation: settled fact. "Only left-handed": settled bound for the charged weak force
   (W); false for the neutral one (Z).
3. **Statement check.** Lean: right-handed kinds exist with weakCharge = 0; no kind is both; some left-handed kind
   has weakCharge ≠ 0.
   - **The words are wrong for the Z**, as above. If `weakCharge` means weak isospin the Standard Model passes;
     if it means "feels the weak force" it doesn't. The piece's meaning is left to the sheet.
   - **Antiparticles.** The W acts on left-handed particles and **right-handed antiparticles**. M8 requires every
     kind to have an antikind, and a right-handed positron has weak isospin. So a sheet that labels kinds by their
     own handedness fails F2 and M8 together; it passes only by labelling antiparticles by their partner's
     handedness. That is a representation quirk.
   - Nothing says left and right are mirror images of the same particle, so the goal doesn't state parity
     violation, only that two labelled sets differ.
   - Interpretation level: "handedness of states" is the theory's language; the observation is an asymmetry in
     decay directions. Acceptable if the measured numbers are attached.
4. **Overlap.** M9 uses `weakCharge` to say the three generations match. No duplicate.
5. **Verdict: RESTATE** (say "charged weak force"; state it as mirror asymmetry; attach measured numbers).
6. **Theory.** Standard Model: true but put in by hand (the sheet's "forced fit" is the right label); not in Lean.
7. **Experimental result.** Electrons from polarized cobalt-60 come out against the nuclear spin (Wu, raw). In
   muon decay the electron's energy spectrum has shape parameter ρ = 0.74977 ± 0.00026 and δ = 0.75049 ± 0.00034
   (raw spectrum fit with the general four-fermion form, which assumes no particular theory).
8. **Proposed restatement.** "The charged weak force acts on left-handed particles and right-handed
   antiparticles only. Predict the muon-decay spectrum parameters ρ and δ: match ρ in 0.7492 to 0.7503 and δ in
   0.7498 to 0.7512 (2σ; confirm against PDG)." Structural core, with a new piece `mirror : Kind → Kind`:
   some kind k has `weakCharge k ≠ 0` while `weakCharge (mirror k) = 0`, with `mass (mirror k) = mass k`,
   `charge (mirror k) = charge k`, `mirror (mirror k) = k`, and `weakCharge (anti k) = −weakCharge k`. Keep it
   structural as well as numeric: "the mirror-image process doesn't happen" is a yes-or-no fact that Wu settled.

## F3. The strong force weakens at short range

1. **Backing.** World average α_s(M_Z) = 0.1180 ± 0.0009 (PDG) [mem; search confirmed the figure is PDG's];
   α_s(m_τ) ≈ 0.31 from tau decays [mem]; jet data follow the predicted fall up to a few TeV (CMS, ATLAS).
   Discovery: scaling in deep inelastic scattering (SLAC 1969), Gross, Wilczek and Politzer 1973.
2. **Settled?** Settled fact that the effective strength falls with energy between about 1.8 GeV and a few TeV.
   Every α_s value is extracted through QCD (fitted, as labelled).
3. **Statement check.** Lean: `strongCoupling μ > 0` and strictly decreasing for **all** μ > 0.
   - **Not true of QCD as actually defined, and not observed.** Below about 1 GeV the perturbative coupling blows
     up at a finite scale and isn't defined under it; couplings defined from observables level off instead of
     rising (Deur, Brodsky and de Téramond, Prog. Part. Nucl. Phys. 90, 1, 2016 [mem]). Above a few TeV nothing is
     measured. So the goal asks for more than either the theory or the data give.
   - Passable by `strongCoupling μ := 1/μ`. No tie to anything else in the model.
   - The words "binds quarks… strengthens at long range" are M10's confinement, not this goal's Lean.
   - `strongCoupling` only exists in a theory that looks like QCD. A measured ratio is more neutral.
4. **Overlap.** With M10 (confinement). Side note for M10's reviewer: M10's Lean says the energy to separate a
   quark pair "passes any bound", but its own words say pulling them apart makes new particles; with light quarks
   the energy levels off when the string breaks (seen in lattice QCD at about 1.2 fm, Bali et al. 2005 [mem]).
5. **Verdict: RESTATE** (a window of scales, and measured anchors).
6. **Theory.** QCD: true in the measured window; fails the literal "all μ". Not in Lean.
7. **Experimental result.** Raw observables: the ratio of hadronic to leptonic Z decays, R_Z = 20.767 ± 0.025
   (LEP [mem]), and the ratio of hadronic to electronic tau decays, R_τ ≈ 3.636 ± 0.008 (HFLAV [mem]). Read through
   QCD they give α_s = 0.118 at 91 GeV and about 0.31 at 1.78 GeV: the strength falls by a factor of about 2.7
   over a factor 51 in energy.
8. **Proposed restatement.** "Predict R_τ and R_Z in their measured ranges" (raw, no QCD needed to state them),
   or, through QCD, "predict α_s at the tau mass and at the Z mass: 0.29 to 0.34 and 0.1162 to 0.1198". Structural
   part restricted to what is seen:
   `∃ μ₀ > 0, (∀ μ, μ₀ ≤ μ → μ ≤ 1000·μ₀ → 0 < α μ) ∧ ∀ μ ν, μ₀ ≤ μ → μ < ν → ν ≤ 1000·μ₀ → α ν < α μ`.

## F4. Forces are carried by spin-1 particles

1. **Backing.** W and Z found at CERN in 1983 (UA1, UA2), spin 1 from decay angles; gluon seen as the third jet
   at PETRA in 1979, spin 1 from jet angles (TASSO 1980 [mem]). PDG 2025: m_W = 80.3692 ± 0.0133 GeV,
   m_Z = 91.1880 ± 0.0020 GeV, photon mass < 10⁻¹⁸ eV, gluon J^P = 1⁻ [web: PDG 2025 summary table].
2. **Settled?** Settled facts. Raw (masses from decay products; spins from angular distributions).
3. **Statement check.** Lean: photon is a carrier; a massive carrier exists; **every** carrier has spin 1; some
   kind isn't a carrier.
   - "Every carrier has spin 1" is stricter than the words ("whole-spin") and collides with G6: a theory whose
     gravitational waves have quanta has a spin-2 carrier. The Higgs boson (spin 0) also carries a force in the
     Standard Model. Such a theory must leave those out of `carrier` to pass, which makes the predicate a label.
   - `carrier` is declared, like T1's records. What experiments settle is that these named particles exist with
     these spins and masses.
   - Nothing about the W's charge or the gluon's colour.
4. **Overlap.** None exact; M8 already says the photon is massless and neutral.
5. **Verdict: RESTATE** (name what is observed; whole spin in general, spin 1 for the ones seen; add the mass ratio).
6. **Theory.** Standard Model: true by construction (gauge fields); not in Lean.
7. **Experimental result.** Three massive spin-1 particles, two charged at 80.3692 ± 0.0133 GeV and one neutral
   at 91.1880 ± 0.0020 GeV, so m_W/m_Z = 0.88136 ± 0.00015; a massless spin-1 photon; spin-1 gluons seen as jets.
8. **Proposed restatement.** "The photon (massless), a charged massive carrier and a neutral massive carrier
   exist, all with spin 1; every carrier has whole spin. Predict m_W/m_Z: match in 0.88106 to 0.88166." The ratio
   is a real test: the Standard Model computes it from other inputs (it gives about 80.356 GeV for the W [mem]).
   The spin part stays structural because spin is a whole-number label the angular data settle outright.
   `q.carrier q.photon ∧ q.spin2 q.photon = 2 ∧ (∃ w z, q.carrier w ∧ q.carrier z ∧ q.spin2 w = 2 ∧ q.spin2 z = 2 ∧
   q.charge w ≠ 0 ∧ q.charge z = 0 ∧ 0 < q.mass w ∧ q.mass w < q.mass z) ∧ (∀ k, q.carrier k → q.spin2 k % 2 = 0) ∧ ∃ k, ¬ q.carrier k`.

## F5. The Higgs boson

1. **Backing.** ATLAS and CMS 2012. PDG 2025: mass 125.20 ± 0.11 GeV, J = 0; coupling modifiers κ_F = 0.94 ± 0.05
   and κ_V = 1.023 ± 0.026; signal strengths μμ 1.21 ± 0.35, ττ 0.91 ± 0.09, bb̄ 0.99 ± 0.12 [web: PDG 2025
   summary table].
2. **Settled?** A spin-0 particle at 125.2 GeV: settled, and the mass is close to raw (invariant mass of two
   photons or four leptons). "Couplings grow with mass": measured for W, Z, top, bottom, tau, and at about 3σ for
   the muon; not measured for the electron or the light quarks. "Particles get their masses from a field": an
   interpretation, and known to be untrue of most visible mass (see below).
3. **Statement check.** Lean: a spin-0 kind exists; the mass number is in range; **every** spin-½ kind has
   mass = yukawa × v for one v > 0.
   - **Out-of-date window.** 124.91 to 125.59 is centred on an older average. PDG 2025 at 2σ is 124.98 to 125.42.
   - **The coupling clause is empty.** Define `yukawa k := mass k / v` and it holds for anything.
   - **Read honestly, it is false of the Standard Model.** The proton and neutron are spin-½ kinds (M1 and M10
     need them), and about 99 % of their mass is strong-force binding energy, not coupling times v. Neutrino
     masses may not come from this field either.
   - The spin-0 kind isn't tied to the mass number or to `yukawa`.
   - Has an interval, so the whole target caps at Adapted (same as G6).
   - The Standard Model doesn't predict the mass; it is an input. So this number is a "number nature picked" and
     sits more naturally with the N family.
4. **Overlap.** In kind, with N1 to N5 (unexplained constants).
5. **Verdict: RESTATE.**
6. **Theory.** Standard Model: predicted the particle and the coupling pattern (true, not in Lean); the mass is
   put in. The Yukawa clause as written is false for composite fermions.
7. **Experimental result.** A spin-0 boson at 125.20 ± 0.11 GeV whose measured decay and production rates to W,
   Z, top, bottom, tau and muon are those of couplings m/v (fermions) and m²/v (W, Z), with v = 246.22 GeV taken
   independently from the muon's lifetime, to within 5 % (fermions together) and 2.6 % (W and Z together). Mass:
   raw. Coupling modifiers: fitted through the Standard Model's production and decay formulas; raw data: the event
   rates per channel.
8. **Proposed restatement.** Observation text: "There is a spin-0 boson near 125 GeV that couples to other
   particles in proportion to their mass." Numbers: "predict m_H/m_Z: match in 1.3706 to 1.3754 (2σ)", which is
   unit-free, and "predict the boson's coupling to the tau, the bottom quark, the W and the Z, each as a multiple
   of mass/v with v from muon decay: match within the PDG 2σ ranges". Drop "every spin-½ kind", or restrict it to
   charged kinds that are quarks or carry no baryon number, and tie v to a second measured quantity so the clause
   can't be met by definition. Consider moving the mass number to the N family under a new id and leaving F5 as
   the coupling pattern.

---

## Summary

| Id | Verdict | One-line reason | Proposed measured result |
|---|---|---|---|
| G1 | RESTATE | Exact equality is stricter than the 10⁻¹⁵ bound, and a theory with no gravity passes | Eötvös ratio Ti vs Pt: (−1.5 ± 2.3 ± 1.5) × 10⁻¹⁵, MICROSCOPE 2022; match −7 to +4 × 10⁻¹⁵ |
| G2 | RESTATE | Asks for the r → ∞ limit, uniformly in mass: unmeasured, and false of GR (and of GR with Λ) | 1/r² holds from 52 µm (Lee 2020) to planetary scale within the published bounds; band statement |
| G3 | RESTATE | Window is narrower than the "limb" convention; nobody measures at the limb | Bending = 4.0000 ± 0.0008 (2σ) × GM/(c²b), VLBI γ = 0.99984 ± 0.00015 to ± 0.00045 |
| G4 | KEEP | Sound; but "42.98 ± 0.04" is a model output, not a traced measurement | 42.98″/century beyond Newton, window 42.90 to 43.06; MESSENGER β to 4 × 10⁻⁵ |
| G5 | KEEP | Says what is measured; GR meets it; add the tolerance | Redshift = (1 + α)ΔU/c², α = (0.19 ± 2.48) × 10⁻⁵, Galileo 5 and 6, 2018 |
| G6 | RESTATE + SPLIT | Three claims and a number in one goal, so the structural part can never count | G6: speed within −3 × 10⁻¹⁵ to +7 × 10⁻¹⁶ of c (GW170817), two spin-2 modes. New id: pulsar Ṗ_b = (−2.398 ± 0.004) × 10⁻¹² |
| G7 | RESTATE | Every piece is declared; "horizon" and the areas are GR's reading of the data | Sgr A* shadow = (1 + δ)·6√3·GM/c²D, δ = −0.08 ± 0.09 (EHT 2022); area ratio > 1 in GW250114 as a labelled second clause |
| G8 | KEEP | Raw, direct, rejects zero | GP-B: −37.2 ± 7.2 mas/yr; add geodetic −6601.8 ± 18.3 mas/yr |
| G9 | RESTATE | Radius is at an outdated distance; wording leans to modified gravity; window unchecked | NGC 3198 flat speed 150 ± 4 km/s out to about 45 kpc at 13.8 Mpc; or speed ratio last point / peak in 0.9 to 1.1 |
| F1 | RESTATE | Uniform in charge is false of QED; the wave half isn't tied to the force half | Exponent 2 + q, q = (2.7 ± 3.1) × 10⁻¹⁶ (Williams 1971); √(k_e/k_m)/c = 1 to about 10⁻⁴ |
| F2 | RESTATE | "Only left-handed" is false for the Z; antiparticles break the Lean as worded | Muon decay ρ = 0.74977 ± 0.00026, δ = 0.75049 ± 0.00034 (TWIST); Wu asymmetry as the structural fact |
| F3 | RESTATE | "For all energies" is neither QCD nor observed; `1/μ` passes | R_τ and R_Z (raw), or α_s = 0.31 at 1.78 GeV and 0.1180 ± 0.0009 at 91 GeV |
| F4 | RESTATE | "Every carrier has spin 1" collides with G6's spin-2 waves and with the Higgs | m_W/m_Z = 0.88136 ± 0.00015; spin 1 for photon, W, Z, gluon |
| F5 | RESTATE | Window out of date; Yukawa clause is empty by definition and false for the proton | m_H = 125.20 ± 0.11 GeV (m_H/m_Z = 1.3730 ± 0.0012); couplings ∝ mass: κ_F = 0.94 ± 0.05, κ_V = 1.023 ± 0.026 |

No target retired and none merged: each of the fourteen rests on a real, separate measurement. Twelve need their
statement changed; two (G6, and optionally F5) are better as two measured results.

## Cross-family notes

- **The Adapted cap** (point A) decides whether "experimental results mostly" can ever score. Needs an owner's call.
- **Exactness where only a bound is measured**: G1, G6 (speed), F1 (wave speed). The Dec 5 review fixed this for
  M2, K3 and Q5 only. Likely also in L1, L2, L5, C1 to C4, M7, M8 (other reviewers).
- **G2 against G9 and K2/N5**: G2's far limit contradicts both a modified-gravity answer to G9 and a cosmological
  constant.
- **F4 against G6**: spin-1-only carriers against spin-2 gravitational waves.
- **F2 against M8**: handedness labels against "every kind has an antikind".
- **F3 against M10**: M10's Lean (energy without bound) contradicts M10's own words and lattice QCD (string breaking).
- **F5 against M1/M10**: protons are spin-½ kinds whose mass isn't a Higgs coupling.
- **F1 and G6 against L1/L4**: both restate "moves at c"; fine as cross-references, not duplicates.
- **F5 with the N family**: the Higgs mass is an unexplained constant like N1 to N3.
- **Missing measurement worth a line under G3**: the Cassini radar delay, ten times sharper than light bending.
- **Sample-sheet scoring**: Newton's G2 and Maxwell's Coulomb half of F1 could be proved in core Lean today; they
  are marked "checked" only because the sheets hand over no gravity or force kit.
- **Numbers marked [mem]** above were not re-opened today and must be checked against the papers before use.

## Sources opened today

- MICROSCOPE final results: https://arxiv.org/abs/2209.15487
- Lambert and Le Poncin-Lafitte, VLBI γ: https://arxiv.org/abs/0903.1615
- Park et al. 2017, Mercury from MESSENGER: https://dspace.mit.edu/entities/publication/376acd74-0228-439d-ba96-2fef07d91acf
- Wikipedia, Tests of general relativity (Clemence total, GP-B, redshift): https://en.wikipedia.org/wiki/Tests_of_general_relativity
- Weisberg and Huang 2016, binary pulsar: https://arxiv.org/abs/1606.02744
- Delva et al. 2018, Galileo redshift: https://arxiv.org/abs/1812.03711
- GW250114 area law: https://arxiv.org/abs/2509.08054
- Karukes, Salucci and Gentile 2015, NGC 3198 distance and extent: https://arxiv.org/abs/1501.06424
- McGaugh, Lelli and Schombert 2016: https://arxiv.org/abs/1610.08981
- PDG 2025 gauge and Higgs boson summary table: https://ccwww.kek.jp/pdg/2025/tables/rpp2025-sum-gauge-higgs-bosons.pdf
