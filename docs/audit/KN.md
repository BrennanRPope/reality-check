# Reality Check audit: K1 to K6 (the universe as a whole) and N1 to N5 (the numbers nature picked)

Reviewer pass, Dec 5, 2026. Read: README.md, TARGETS.md, RealityCheck/Goals.lean, Model.lean, Targets.lean,
CHANGELOG.md, Theories/*.lean. Nothing in the clone was changed. Points 1 to 6 are the original brief; 7 and 8
answer Brennan's later direction ("the checks should just be, like, experimental results mostly").

Confidence marks: numbers I checked on the web today are marked (checked); numbers from memory of the standard
sources are marked (recalled) and should be re-read from the source before they go on a public page.

## Three things that apply to the whole K and N block

**A. The K statement goals are about pieces a theory simply declares, with nothing tying them together.** `Cosmos`
holds `scale`, `recession`, `occupancy`, `afterglowTemp`, `contrast` as free functions. K1, K2 and K5 are met
together by `scale t = t²`, `now = 1`, `recession d = 2d`, `contrast t = t`, `matterStart = 0`, `matterEnd = 1`
over the rationals. That is not a degenerate model in the changelog's sense (nothing is empty or zero), but it is
a model with no physics in it, and it passes three of six K targets. The Dec 5 review tested empty-handed models;
it did not test written-in ones. The safeguard "one model per theory" does not bite here because no other goal
looks at `Cosmos`. In K1 the H in the Hubble law is not even tied to the growth rate of `scale`.

**B. Number goals can never count.** README "What it can't do": a proved number goal "shows as Adapted and doesn't
count". K4, K6 and N1 to N5 are all number goals (7 of my 11; 17 of the 60 overall). So the headline "x of 60"
has a ceiling of 43 for every theory, and the N family is unscoreable by design. If the suite moves toward
"experimental results mostly", this is the first thing to fix, because experimental results are numbers. Options:
(i) score number goals out of their own denominator ("statements 12 of 43, numbers 3 of 17 claimed"), or (ii)
make a number goal a statement goal by asking for the number as a function of the theory's pieces (as F5 and Q7
already half do), so Lean can see where it came from.

**C. Input versus prediction.** None of N1 to N5 is predicted by any established theory. The Standard Model takes
α, m_e, m_μ and the QCD scale as inputs; general relativity takes G; ΛCDM fits Λ. The sheets mark these
`.forcedFit`, which shows in yellow as "Adapted: made to fit", the same colour as a fudge. A measured input is
not a fudge. Proposal: a sixth label, **Input** ("taken from measurement; the theory does not claim to predict
it"), neutral colour, value shown; and the N family shown as its own block headed "Numbers no theory yet predicts;
taking one as an input is not a failure". The count of inputs a theory needs is itself the honest score here
(Standard Model: about 19, or 26 with neutrino masses; ΛCDM: 6).

---

## K1. The universe expands: farther galaxies recede faster

1. **Backing.** Hubble 1929; today the distance ladder. Local Distance Network 2026: H0 = 73.50 ± 0.81 km/s/Mpc
   (checked, https://www.aanda.org/articles/aa/full_html/2026/04/aa57993-25/aa57993-25.html). SH0ES, Riess et al.
   2022: 73.04 ± 1.04 (recalled, https://arxiv.org/abs/2112.04510). Chicago-Carnegie with JWST, Freedman et al.
   2024: 69.96 ± 1.05 (recalled, https://arxiv.org/abs/2408.06153). CMB through ΛCDM: 67.4 ± 0.5 (Planck 2018 VI,
   https://arxiv.org/abs/1807.06209); combined early-universe value 67.24 ± 0.35 (checked, same A&A paper), 7.1σ
   from the ladder. That expansion is real and not "tired light": supernova light curves are stretched by (1+z)^b
   with b = 1.003 ± 0.005 (DES, White et al. 2024, recalled, https://arxiv.org/abs/2406.05050).
2. **Settled?** The fact (linear redshift-distance law, expansion) is settled. The value of H0 is disputed at 5 to
   7σ between methods. The page's "67 to 73" understates the spread; central values run 67.2 to 73.5.
3. **Statement check.** The Lean goal asks for no number, which is the right call for a disputed value. Words and
   Lean agree. Weak in the way of note A: H is not tied to `scale`. "How it was got: fitted: distance ladder, or
   CMB through ΛCDM" mislabels the ladder: it uses geometric anchors and standard candles at low redshift and no
   cosmological model; it is as raw as astronomy gets. Only the CMB route is fitted.
4. **Overlap.** K2 (same function `scale`), N5.
5. **Verdict: RESTATE** (tighten and add the measured number as a range).
6. **Explained by.** General relativity with Friedmann's solution: expansion is derived, true of the theory, not
   yet in Lean (needs calculus). H0 itself is an input (fitted) in ΛCDM, and ΛCDM is in real trouble matching both
   routes: that is "disputed", not "fails".
7. **Experimental result to rest on.** (a) Redshift is proportional to distance for galaxies in the Hubble flow,
   slope H0; raw apart from stellar calibration. Everyone-agrees range for the locally measured slope: 68 to 75
   km/s/Mpc (covers CCHP −2σ to LDN +2σ). (b) Time dilation of distant supernovae: exponent 1.003 ± 0.005, raw
   (light-curve widths against redshift).
8. **Proposed restatement.** Split in two.
   - K1 (number): "Predict today's expansion rate as measured locally." Range 68 to 75 km/s/Mpc, label raw
     (distance ladder), note that the CMB-through-ΛCDM value 67.2 to 67.9 lies just outside and why. If a
     dimensionless number is wanted, ask for the time-dilation exponent instead: range 0.99 to 1.01.
   - K1 (statement, keep): add the tie between the two pieces:
     ```lean
     def K1 (u : Cosmos sc) : Prop :=
       0 < u.scale u.now ∧
       ∃ H : sc.S, 0 < H ∧
         (∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ e, 0 < e → e < δ →
            Near (u.scale (u.now + e) - u.scale u.now) (H * u.scale u.now * e) (ε * H * u.scale u.now * e) ∧
            Near (u.scale u.now - u.scale (u.now - e)) (H * u.scale u.now * e) (ε * H * u.scale u.now * e)) ∧
         (∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ d, 0 < d → d < δ → Near (u.recession d) (H * d) (ε * H * d))
     ```
     (the same H is the growth rate of the scale factor and the slope of the Hubble law).

## K2. The expansion is speeding up

1. **Backing.** Riess et al. 1998 (https://arxiv.org/abs/astro-ph/9805201), Perlmutter et al. 1999
   (https://arxiv.org/abs/astro-ph/9812133); now Pantheon+ (1701 light curves, https://arxiv.org/abs/2202.04077),
   DES 5-year, Union3. Riess et al. 2022 fit q0 = −0.51 ± 0.024 from the supernova diagram alone (recalled).
2. **Settled?** Settled that the expansion sped up over the last few billion years, under the assumption that
   the universe is even (homogeneous and isotropic). "Speeding up *now*" is slightly less settled: DESI DR2 finds
   2.8 to 4.2σ evidence that dark energy is weakening (recalled, https://arxiv.org/abs/2503.14738), and a few
   contested papers argue it may already be slowing. The target should say "over the recent past (z below about
   0.5)", not "now".
3. **Statement check.** Lean says `scale` is convex near now. Matches the words; passes for `t²`; fails honestly
   for a theory whose acceleration ended yesterday. The "how it was got" label is right (fitted through Friedmann
   models). No number, so it is weak (note A).
4. **Overlap.** N5 is the size of this same effect, inferred from the same data. They should be shown as one
   observation and its size, and N5 should say "uses K2".
5. **Verdict: RESTATE** as a measured number; keep the id.
6. **Explained by.** ΛCDM by fitting Λ (an input: `.forcedFit` on the sheet is right; under note C it would read
   Input). General relativity allows it but doesn't predict it. No established theory derives it.
7. **Experimental result.** Type Ia supernovae at z ≈ 0.5 are about 0.12 mag fainter than in a coasting (empty)
   universe and about 0.4 mag fainter than in a matter-only one (my arithmetic from the standard formulas below;
   Riess 1998 quote 0.25 mag against their Ω_m = 0.2 open model). Raw data a theory can refit: the public
   Pantheon+ distance moduli against redshift.
8. **Proposed restatement.** "Predict how far away a standard candle at redshift 0.5 looks, in units of c/H0."
   The supernova's unknown brightness and H0 both cancel in this ratio, so it is dimensionless and nearly raw.
   Reference values (my calculation): ΛCDM with Ω_m = 0.3 gives H0·d_L/c = 0.661; coasting 0.625; matter-only
   0.551. The range must be computed from the Pantheon+ binned data before publishing; expect roughly 0.65 to
   0.68. A draft range from me would be a guess, so I give none. Keep the convexity statement beside it,
   reworded "over the recent past".

## K3. Space is filled with light from a hot, even early universe

1. **Backing.** COBE FIRAS: Planck spectrum, deviations under 50 parts per million of the peak, |y| < 1.5 × 10⁻⁵,
   |μ| < 9 × 10⁻⁵ (Fixsen et al. 1996, https://arxiv.org/abs/astro-ph/9605054); T = 2.72548 ± 0.00057 K (Fixsen
   2009, https://arxiv.org/abs/0911.1955). Anisotropy: dipole 3362.08 ± 0.99 µK (Planck 2018 I,
   https://arxiv.org/abs/1807.06205), read as our motion; what is left has rms about 110 µK, 4 parts in 10⁵.
2. **Settled?** Settled, and raw. The best-measured blackbody in nature.
3. **Statement check. One real error.** The Lean asks every pair of directions to agree within 2 parts in 10⁴,
   that is 545 µK. The real sky fails that at Planck's resolution: rms ≈ 113 µK (my sum over the measured power
   spectrum, D_ℓ integrated over ln ℓ ≈ 12,900 µK²), so among a million or so independent patches the extremes
   sit near ±550 µK, a spread of about 1.1 mK, 4 parts in 10⁴. A theory that hands over the true sky would be
   marked wrong. (I did not find a published peak-to-peak figure today; check against the Planck SMICA map's
   min and max before changing the number.) Also the words say "1 part in 10⁵" while the goal says 2 in 10⁴;
   both should say "rms about 4 parts in 10⁵; no two directions differ by more than 1 part in 10³".
   Second, smaller: the blackbody clause (1 + 1/n multiplies over a step) says "exponential on a ladder of
   frequencies" but never ties the step to the temperature (hν₀/kT) or to `afterglowTemp`. Third: the evenness
   level is not a prediction of ΛCDM; the ripple size A_s is one of its six fitted numbers, and why the sky is
   even at all needs inflation. The ΛCDM sheet's `.checked` for K3 overstates that part.
4. **Overlap.** K5 (the ripples are K5's seeds). The decay kit shares the maths with M2, which is fine.
5. **Verdict: RESTATE** (fix the bound; split spectrum from evenness).
6. **Explained by.** Blackbody shape: thermal equilibrium plus expansion keeps Planck's curve, derived in the
   hot big bang model (Alpher and Herman 1948), true of the theory, not in Lean. Temperature today: input.
   Ripple size: input.
7. **Experimental result.** Three raw measurements: (a) spectrum is Planck's within 5 × 10⁻⁵ of peak (FIRAS);
   (b) T = 2.72548 ± 0.00057 K; (c) after removing a 1.23 × 10⁻³ dipole, rms variation about 4 × 10⁻⁵.
8. **Proposed restatement.** Structural goal kept for the spectrum, because the shape is exactly what FIRAS
   settled. In Lean, change the bound `2 * T / 10000` to `T / 1000` and tie the ladder step to T:
   ```lean
   (∀ d d', 0 < u.afterglowTemp d ∧ Near (u.afterglowTemp d) (u.afterglowTemp d') (u.afterglowTemp d / 1000))
   ```
   Add one number goal for the evenness: "rms temperature variation over the sky, dipole removed, in parts per
   million of T", range to be read off the Planck map (expect about 35 to 45). T itself stays data (page already
   says so; under note C it is an Input).

## K4. A quarter of ordinary matter is helium

1. **Backing.** Helium emission lines in metal-poor galaxies, extrapolated to zero metals. LBT Y_p Project 2026:
   Y_p = 0.2458 ± 0.0013 (checked, https://arxiv.org/abs/2601.22238). PDG review: 0.245 ± 0.003 (recalled,
   https://pdg.lbl.gov/2024/reviews/rpp2024-rev-bbang-nucleosynthesis.pdf). Outliers: EMPRESS 2022, 0.2370
   +0.0033/−0.0034 (recalled, https://arxiv.org/abs/2203.09617); Izotov et al. 2014, 0.2551 ± 0.0022 (recalled).
   A 2026 reanalysis of fifty years of values finds convergence near 0.245 to 0.247, with shared data
   (checked, https://arxiv.org/abs/2606.03192). Prediction: 0.2467 ± 0.0002 given Planck's baryon density (checked).
2. **Settled?** Settled to about 1%. The range 0.2390 to 0.2510 is PDG ± 2σ; EMPRESS's centre is just outside,
   its 1σ band inside. Reasonable as it stands.
3. **Statement check.** "How it was got: fitted: through Big Bang nucleosynthesis" is wrong and should be fixed:
   the measurement goes through atomic physics of glowing gas and an extrapolation in metal content, not through
   nucleosynthesis. Nucleosynthesis is the *prediction*. The goal says "given the baryon density as data", but the
   Lean is `Predicts m "K4" (2390, 2510)` and cannot see any dependence on the baryon density. This is the best
   number goal in the block: a genuine one-input prediction that could have failed.
4. **Overlap.** M12 is its input (baryons per photon). Beware a circle: M12's value partly comes from deuterium
   *through* nucleosynthesis. If M12 is used as K4's input, M12 should cite the CMB value only. M2 (neutron
   lifetime, itself disputed between 878 s and 888 s) moves the prediction by about 0.0002 per second: harmless.
5. **Verdict: KEEP**, fix the label, consider adding deuterium.
6. **Explained by.** Standard Model nuclear rates plus general relativity's expansion (Standard Model + GR sheet:
   `.checked`, right). True of the theory, computed numerically, not in Lean.
7. **Experimental result.** Y_p = 0.2458 ± 0.0013, inferred through emission-line physics (raw data: line
   strengths in 15 or so metal-poor H II regions). Sharper and nearer raw: primordial deuterium, D/H =
   (2.527 ± 0.030) × 10⁻⁵ from quasar absorption lines (Cooke, Pettini and Steidel 2018, recalled,
   https://arxiv.org/abs/1710.11129).
8. **Proposed restatement.** "Given baryons per photon (M12) as data, predict the helium-4 mass fraction."
   Match: 0.2390 to 0.2510 (keep). Optional second number, same input: D/H in 2.47 to 2.59 × 10⁻⁵. Do not add
   lithium-7: the prediction is three times the observed value and the cause is disputed (stars may destroy it),
   so it is neither a settled target nor a settled failure.

## K5. Galaxies and clusters grew from small early ripples

1. **Backing.** CMB ripples of a few parts in 10⁵ at z ≈ 1100 (COBE DMR 1992; Planck) against order-one clumping
   today (galaxy counts in 8 h⁻¹ Mpc spheres vary by about 100%, Davis and Peebles 1983); clustering measured
   weaker at higher redshift; growth rates from redshift-space distortions (BOSS, DESI full-shape, checked that
   it exists: https://arxiv.org/abs/2602.18761); lensing amplitude S8 between about 0.76 and 0.83 across DES,
   KiDS and Planck (recalled).
2. **Settled?** The fact of growth is settled. The growth *rate* is measured only through a fiducial ΛCDM model
   to 5 to 10%; the "S8 tension" was a 2 to 3σ dispute and has eased. Not a clean number.
3. **Statement check.** Lean: `contrast` strictly increasing over the matter era. Says what the words say, but it
   is the weakest goal in the block (any increasing function passes) and is not tied to `scale`, to gravity, or
   to K3's ripples. The physical content, that the ripples grow in step with the scale factor and that this is
   too slow without dark matter, is absent.
4. **Overlap.** K3 (seeds), G9 (dark matter, which is what makes the growth fast enough), T2 (entropy rising as
   structure forms).
5. **Verdict: RESTATE.** As written it is not an experimental result and barely a constraint.
6. **Explained by.** General relativity's linear perturbation theory with cold dark matter (Peebles 1980): derived
   on paper and in simulations, not in Lean. Start amplitude and tilt are inputs.
7. **Experimental result.** No raw number exists for growth; honest candidates, both inferred through ΛCDM:
   fσ8 ≈ 0.45 ± 0.04 near z = 0.5 (BOSS, recalled) and S8 = 0.74 to 0.86 (range covering DES Y3, KiDS and Planck
   at 2σ, recalled). Raw data a theory could refit: galaxy two-point functions in redshift space; lensing shear
   correlations.
8. **Proposed restatement.** Minimum: tie the statement to the scale factor, which is what linear growth means:
   ```lean
   def K5 (u : Cosmos sc) : Prop :=
     u.matterStart < u.matterEnd ∧ 0 < u.contrast u.matterStart ∧ 0 < u.scale u.matterStart ∧
     (∀ t t', u.matterStart ≤ t → t < t' → t' ≤ u.matterEnd → u.contrast t < u.contrast t') ∧
     ∀ t, u.matterStart ≤ t → t ≤ u.matterEnd →
       Near (u.contrast t * u.scale u.matterStart) (u.contrast u.matterStart * u.scale t)
            (u.contrast u.matterStart * u.scale t / 10)
   ```
   (contrast ∝ scale factor within 10%, the measured precision). Label it fitted. Better, if numbers are wanted:
   "predict S8", range 0.74 to 0.86, labelled fitted through ΛCDM, raw data named. If neither is acceptable,
   merge K5 into K3 as "the ripples exist" and retire it; I lean RESTATE, not retire, because structure growth
   is where modified-gravity theories actually live or die.

## K6. Space is close to flat

1. **Backing.** Planck 2018 + BAO: Ω_k = 0.0007 ± 0.0019 (https://arxiv.org/abs/1807.06209). Planck alone:
   −0.044 +0.018/−0.015, more than 2σ toward closed (same paper; Di Valentino, Melchiorri and Silk 2019,
   https://arxiv.org/abs/1911.02087); the later PR4 reanalysis: −0.012 ± 0.010 (recalled). DESI DR2 + CMB:
   0.0023 ± 0.0011, a 2σ pull the other way (checked, https://arxiv.org/abs/2505.00659).
2. **Settled?** Settled as a bound: |Ω_k| below about 0.01 once any distance data are added to the CMB. The
   central value is not settled at the 0.002 level, and every figure is inferred inside a Friedmann model.
3. **Statement check.** Range −40 to 45 is not the stated 2σ of 7 ± 19 (that is −31 to 45); the lower end was
   rounded differently. Ω_k is not an observable; it is a parameter of general relativity's Friedmann model, so a
   theory without that model has nothing to put in the box. And the number that passes most easily is 0, which
   six-parameter ΛCDM simply assumes. So this goal tests almost nothing as a number.
4. **Overlap.** None direct. Shares its data with K1 (CMB route) and N5.
5. **Verdict: RESTATE** as a bound, with the raw measurement named.
6. **Explained by.** ΛCDM assumes it (input, value 0). Inflation is the usual explanation and predicts |Ω_k|
   below about 10⁻⁴; inflation is not on any sheet.
7. **Experimental result.** Raw: the angular size of the sound horizon on the CMB sky, 100 θ* = 1.0411 ± 0.0003
   (first peak near multipole 220; Planck 2018 VI, recalled), and the BAO distance ratios D_M/r_d and D_H/r_d at
   each redshift (DESI DR2). Curvature is what a model infers from these together.
8. **Proposed restatement.** "Space is flat to within 1%: predict Ω_k, or your theory's equivalent (how far the
   angles of a triangle spanning the visible universe depart from 180°)." Range −100 to 100 parts in 10⁴,
   labelled "bound, inferred through Friedmann models; refit from the CMB peak positions and BAO distances".
   If the suite wants a raw number here instead, ask for the acoustic scale 100 θ* in 1.0405 to 1.0417, noting
   that ΛCDM takes it as one of its six inputs.

---

## N1. The fine-structure constant

1. **Backing.** CODATA 2022: 1/α = 137.035999177(21) (https://arxiv.org/abs/2409.03787, title checked, value
   recalled). Rubidium recoil: 137.035999206(11) (Morel et al. 2020,
   https://www.doi.org/10.1038/S41586-020-2964-7). Caesium recoil: 137.035999046(27) (Parker et al. 2018,
   https://arxiv.org/abs/1812.04130). Electron moment plus QED: 137.035999166(15) (Fan et al. 2023,
   https://arxiv.org/abs/2209.13084). Review of the methods: https://arxiv.org/abs/2506.18328.
2. **Settled?** To nine figures, yes. Rubidium and caesium disagree by 5.4σ in the tenth. The page says so and
   the range covers both: the right way to handle a dispute.
3. **Statement check.** Range 137.035999000 to .300: caesium −2σ is .035998992, a hair outside; suggest
   137.035998990 to 137.035999230 so both measurements sit inside at 2σ. Label "fitted: atom recoil with QED"
   overstates: the recoil route needs the Rydberg constant and mass ratios, with QED entering only in small
   corrections; it is close to raw. The electron-moment route is the QED-heavy one. The words should say "at low
   energy", since α grows with energy (1/128 at the Z mass). Not predicted by any established theory (note C).
4. **Overlap. Important: Q8.** In QED the electron's g-factor is computed *from* α. A theory cannot claim both N1
   and Q8 as independent predictions unless it derives α; and the Standard Model's honest answer is "N1 input,
   Q8 predicted given N1". Q8's "to pass" should say "given α (N1) as data", as K4 does for the baryon density.
5. **Verdict: KEEP** (adjust range and label; show as Input for theories that take it).
6. **Explained by.** Nobody. Standard Model: input (its sheet's `.forcedFit` should read Input).
7. **Experimental result.** h/m of rubidium-87 and caesium-133 from atom-interferometer recoil, combined with
   the Rydberg constant: values above. Raw data to refit: recoil velocities, hydrogen transition frequencies.
8. **Proposed restatement.** "Predict 1/α at low energy." Match: 137.035998990 to 137.035999230. Page note:
   "No established theory predicts this; a theory that takes it from measurement shows Input."

## N2. Proton to electron mass ratio

1. **Backing.** CODATA 2022: 1836.152673426(32); CODATA 2018: 1836.15267343(11) (recalled; CODATA 2022,
   https://arxiv.org/abs/2409.03787). Independent check from HD⁺ molecular-ion spectroscopy (Patra et al. 2020,
   recalled).
2. **Settled?** Yes. (It moved by about 3σ in 2017 when the proton's mass was re-measured; stable since, with
   two independent methods agreeing.)
3. **Statement check.** Range is CODATA 2018 ± 2σ and contains the 2022 value. Label is right (Penning traps,
   with bound-electron QED for the electron's mass). Honest. Not predicted to this precision by anything: lattice
   QCD gets the proton's mass to under 1% from fitted quark masses.
4. **Overlap.** N4 uses the proton's mass. M3 (each kind has one mass).
5. **Verdict: KEEP.**
6. **Explained by.** Standard Model: electron mass is an input; proton mass is computed (lattice QCD, Dürr et al.
   2008) to about 1%, eleven figures short. "Input" for m_e; "true of the theory to 1%" for the rest.
7. **Experimental result.** Cyclotron frequency ratios in Penning traps and the bound-electron g-factor in
   carbon ions; value above. Inferred lightly through QED.
8. **Proposed restatement.** Unchanged words. Consider two tiers on the page: "within 1%" (1818 to 1855, which
   lattice QCD could one day claim) and the full-precision range. Otherwise the target is all-or-nothing at
   eleven figures and no theory will touch it for decades.

## N3. Muon to electron mass ratio

1. **Backing.** CODATA 2022: 206.7682827(46); 2018: 206.7682830(46) (recalled; same source). From the muonium
   hyperfine splitting (Liu et al. 1999) with QED.
2. **Settled?** Yes.
3. **Statement check.** Range is 2018 ± 2σ; fine. Label right. Not predicted by anything.
4. **Overlap.** M9 ("three copies that differ only in mass") is the statement this number belongs to. The choice
   of the muon is a sample: the tau ratio (3477.23 ± 0.23) and the quark and neutrino masses are the same kind of
   fact. That is acceptable for "an idea, not a catalog", but the page should say N2 and N3 stand for the whole
   list of unexplained masses.
5. **Verdict: KEEP** (as the stand-in for the mass pattern; say so).
6. **Explained by.** Nobody. Standard Model: two inputs.
7. **Experimental result.** Muonium ground-state hyperfine interval and the muon's magnetic moment; inferred
   through QED.
8. **Proposed restatement.** Unchanged. Show as Input where taken.

## N4. Gravity's weakness between two protons

1. **Backing.** G m_p² / (k e²) = G m_p² / (α ħ c). With CODATA 2022 G = 6.67430(15) × 10⁻¹¹ this is
   8.0936 × 10⁻³⁷ (my arithmetic). G experiments disagree by far more than their errors: from 6.67191(99)
   (atom interferometer, Rosi et al. 2014) to 6.67554(16) (BIPM, Quinn et al. 2014), a spread of 5 parts in 10⁴
   (recalled; CODATA 2022 discusses the scatter).
2. **Settled?** To three or four figures. The range 8090 to 8096 (± 3.7 parts in 10⁴) happens to cover the whole
   scatter of G experiments, which is the honest range; the page should say that is why it is this wide (it is
   about 17 times CODATA's quoted uncertainty).
3. **Statement check.** Words and range agree. "Raw" is fair: torsion balances and atom interferometers, assuming
   only the inverse-square law. It is a derived combination of three measured constants, so strictly it adds no
   new experiment beyond G; its value is that it is dimensionless. The words say "about 10³⁶ times weaker", the
   number is 1.24 × 10³⁶: consistent.
4. **Overlap.** N2 (proton mass), N1 (α appears in the ratio), G2 (inverse-square pull).
5. **Verdict: KEEP.**
6. **Explained by.** Nobody (this is the hierarchy problem). GR and the Standard Model: input.
7. **Experimental result.** Newton's constant from laboratory experiments, range 6.6719 to 6.6755 × 10⁻¹¹.
8. **Proposed restatement.** Unchanged, with the source line "raw: laboratory measurements of G, which disagree
   by 5 parts in 10⁴; the range covers all of them".

## N5. The cosmological constant

1. **Backing.** Λ = 3 Ω_Λ H0²/c². With Planck 2018 (H0 = 67.4, Ω_Λ = 0.685) Λ·ℓ_P² = 2.85 × 10⁻¹²²; with the
   local H0 = 73 and Ω_Λ = 0.70 it is 3.4 × 10⁻¹²² (my arithmetic). Sources: Planck 2018 VI; supernovae as K2.
2. **Settled?** The order of magnitude is settled. Two disputes sit inside it: the Hubble tension (20% in Λ) and
   whether there is a *constant* at all, since DESI DR2 prefers dark energy that changes with time at 2.8 to
   4.2σ (https://arxiv.org/abs/2503.14738). The range 2.0 to 4.0 × 10⁻¹²² is wide enough to survive both, which
   is the right instinct.
3. **Statement check.** The words mix two quantities: "the vacuum's energy ... about 10⁻¹²²" but the number asked
   for is Λ times the Planck length squared (2.9 × 10⁻¹²²); the energy density in Planck units is that divided
   by 8π, about 1.1 × 10⁻¹²³. Pick one in the words. The label "fitted: through ΛCDM" is right. It is not an
   observation; it is the size ΛCDM gives to K2's observation.
4. **Overlap.** K2 (same data, same effect). Not a duplicate, because the famous puzzle is the *size* (quantum
   field estimates are 10⁵⁵ to 10¹²⁰ too large, Weinberg 1989), but it is not an independent experimental point.
5. **Verdict: RESTATE** (words), keep the range; show as "the size of K2".
6. **Explained by.** Nobody. ΛCDM: input. Quantum field theory's natural estimate fails by tens of orders of
   magnitude, which the Standard Model sheet records in a note under "not yet"; "Ruled out" would be too strong
   because the theory without gravity makes no prediction.
7. **Experimental result.** There is no direct measurement. Inferred from supernova distances, BAO and the CMB
   through a Friedmann model with a constant. Raw data to refit: the same Pantheon+ and DESI tables as K2.
8. **Proposed restatement.** "The dark energy today is tiny: written as a cosmological constant in Planck units
   (Λ times the Planck length squared) it is about 3 × 10⁻¹²². Predict it." Match 2.0 to 4.0 × 10⁻¹²². Label:
   "inferred through Friedmann models; uses K2; if dark energy turns out to change with time this becomes its
   value today". A theory that refits the supernovae itself and has no Λ should be able to answer K2's number
   instead and mark N5 "does not apply", which needs a label the sheet does not have yet.

---

## Summary

| Id | Verdict | One-line reason | Proposed measured result |
|---|---|---|---|
| K1 | RESTATE | Fact settled, H0 disputed; goal has no number and H isn't tied to the scale factor; ladder mislabelled "fitted" | Local expansion rate 68 to 75 km/s/Mpc (distance ladder, raw); supernova time-dilation exponent 1.003 ± 0.005 |
| K2 | RESTATE | Convexity of a declared function is no test; "now" slightly overclaims | H0·d_L/c for a standard candle at z = 0.5 (ΛCDM 0.661, coasting 0.625); range to be read off Pantheon+ |
| K3 | RESTATE | Evenness bound of 2 in 10⁴ is tighter than the real sky's extremes (about 4 in 10⁴); words and Lean disagree | FIRAS: Planck curve within 5 × 10⁻⁵; rms ripple about 4 × 10⁻⁵ of T, no pair beyond 10⁻³; T = 2.72548 ± 0.00057 K as input |
| K4 | KEEP | Real one-input prediction; fix label (measured through emission lines, not through nucleosynthesis) | Y_p = 0.2458 ± 0.0013, range 0.2390 to 0.2510; optional D/H = (2.527 ± 0.030) × 10⁻⁵ |
| K5 | RESTATE | Any increasing function passes; no raw number exists | Growth in step with scale factor within 10%, or S8 in 0.74 to 0.86 (inferred through ΛCDM) |
| K6 | RESTATE | Ω_k is a Friedmann-model parameter, value disputed at 0.002, and 0 passes; honest form is a bound | \|Ω_k\| ≤ 0.01 (inferred); raw: 100 θ* = 1.0411 ± 0.0003 and BAO distances |
| N1 | KEEP | Dispute handled by range; nudge range to hold caesium at 2σ; relabel; tie to Q8 | 1/α in 137.035998990 to 137.035999230 (Rb and Cs recoil) |
| N2 | KEEP | Settled, honest range | 1836.152673426(32) (CODATA 2022) |
| N3 | KEEP | Settled; say it stands for the whole unexplained mass list (with M9) | 206.7682827(46) (CODATA 2022) |
| N4 | KEEP | Range correctly spans the scatter of G experiments; say so | 8.090 to 8.096 × 10⁻³⁷ from G = 6.6719 to 6.6755 × 10⁻¹¹ |
| N5 | RESTATE | Not a measurement but ΛCDM's size for K2; words mix Λ and energy density; a constant is now in question | Effective Λ·ℓ_P² today 2.0 to 4.0 × 10⁻¹²² (inferred; uses K2) |

No target in this block should be retired or merged. Six need restating; the five keeps need label fixes only.
