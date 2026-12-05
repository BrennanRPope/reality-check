# Reality Check audit: L1 to L6 (light and relativity), C1 to C4 (conservation)

Reviewed at commit d8c5559 (read only). Files read: README.md, TARGETS.md, CHANGELOG.md, RealityCheck/{Goals,Model,Targets,Lorentz,Cone,Run}.lean, examples/Degenerate.lean, all sheets in Theories/.

Source checks: figures marked **[checked]** were confirmed against the linked page during this audit. Figures marked **[memory]** are quoted from memory of the paper and must be checked against the print before they go into a goal.

## Findings that cut across all ten

**A. Square roots.** `speed`, `dist` and `clockRate` are field elements, and the default field is the rationals. In more than one space direction a speed or a distance is a square root (the velocity (1/2, 1/2, 0) has speed 1/√2). So special relativity in 3+1 dimensions cannot hand over honest pieces for L1, L4, L5 or L6 over `Rat`; the only sheet that meets any L target does it on a line, where L6 is false (boosts commute) and L3 is not claimed. L3 (a 4-dimensional vector space with interval −a₀²+a₁²+a₂²+a₃²) and L6 (interval = dist² − c²·time²) cannot both be met honestly over `Rat`: the displacement (0,1,1,0) needs dist = √2. Fix: hand over `speedSq` and `distSq` instead of `speed` and `dist`. Every L goal only compares speeds or squares them, so nothing is lost, and rational 4-velocities (γ rational) then give a full 3+1 model in core Lean. `clockRate` stays rational for those.

**B. The pieces inside the Kinematics kit are not tied together.** The stated safeguard is "one model for all goals", but `add`/`speed` (L1), `boostHistory`/`allowed` (L2), `interval` (L3), `influences` (L4), `clockRate` (L5) and `boost` (L6) never appear together in a goal. A model can pass L1 with add u v = u + v − uv/c (not Einstein's rule), L5 with the right formula written into `clockRate`, and L2 with any invertible action on a made-up history type, and nothing notices they disagree. Three one-line ties fix most of it (each holds for special relativity and for the existing line sheet):
- clock and boost: a resting tick (distSq d = 0, 0 < time d) boosted by v has time (boost v d) · clockRate v = time d;
- composing and boosts: in L6, the w in boost u ∘ boost v = boost w ∘ R can be taken with speedSq w = speedSq (add u v);
- influence and boost: influences d → influences (boost v d) for v below c.

**C. Number goals cap at Adapted (Run.lean), so a target turned into "predict a number in the measured window" can never be met.** Brennan's new direction (targets as experimental results) therefore needs a third goal form, used in the restatements below: **the theory's own piece, evaluated at the experiment's setting, lies in the measured window.** Example: not `predict "L5" = 29327`, but "for every velocity v of the model whose speed is 0.338c (±), clockRate v² · c² / (c² − v²) is within 5 × 10⁻⁹ of 1". Lean checks it about the function the theory handed over, so it can count as Derived, and a theory that deviates below the measured bound still passes. This also answers the "exact continuum" worry: tolerance goals do not lock out grainy theories.

**D. Exactness.** L1, L2, L5 and L6 demand exact identities; observation gives bounds (10⁻⁹ to 10⁻¹⁸). The goals quantify only over the theory's own velocity type, which may be a discrete set (the line sheet would pass with D restricted to powers of 2), so a grainy set of velocities is not locked out. A theory with a real but tiny violation below every bound is locked out. The windowed form in C removes that.

**E. "raw" labels that are not raw.** L6's evidence (the ½ in fine structure) is inferred through atomic theory. L1 cites Michelson–Morley, which tests direction independence (L2's content), not source or observer independence. L2 and L4 cite no source at all. C1 to C3 cite none.

---

## L1. One top speed, the same for every observer

1. **Backing.** Light speed independent of the source's motion: Alväger et al. 1964 (gamma rays from π⁰ moving at 0.99975c: c′ = c + k·v with k = (−3 ± 13) × 10⁻⁵ **[memory]**, Phys. Lett. 12, 260, https://docente.unife.it/guido.zavattini/allegati/alvaeger-pl1964.pdf); Brecher 1977 (X-ray pulsars, k < 2 × 10⁻⁹ **[memory]**, Phys. Rev. Lett. 39, 1051). Independence of the lab's velocity: Kennedy–Thorndike 1932 and modern versions. That slower speeds do not simply add: Fizeau 1851, repeated by Michelson and Morley 1886 (light in moving water is dragged by 0.434 ± 0.02 of the water's speed **[memory]**, against 1 for plain addition). Michelson–Morley 1887, the source now cited, is an isotropy test and belongs to L2.
2. **Settled?** Settled, to bounds. Not proven exact.
3. **Statement.** The Lean says what the words say. Special relativity meets it (on a line, in Lean). Weakness: any rule with c absorbing passes, for example add u v = u + v − uv/c on speeds in [0, c]; the goal does not ask for Einstein's rule, and Fizeau's result is what picks it out. Newton cannot pass (no speed c with slow + c = c under plain addition) and its sheet says ruled out; correct. Finding A applies in 3D.
4. **Overlap.** L4 ("nothing outruns light") says the same fact about influences that L1 says about velocities. F1 and G6 each ask that waves move at c. Not duplicates in Lean (different pieces), but one physical fact stated four times.
5. **Verdict.** RESTATE (keep the structure, add the measured composition, fix the source).
6. **Theory.** Special relativity; it is a starting postulate there. Meets it in Lean on a line; in 3+1 it is true of the theory but not yet in Lean (blocked by finding A).
7. **Measured result.** (a) Alväger 1964: speed of photons from a source at 0.99975c equals c to k = (−3 ± 13) × 10⁻⁵; raw (time of flight over 31 m). (b) Fizeau/Michelson–Morley 1886: drag fraction in water 0.434 ± 0.02; raw (fringe shift), uses the measured refractive index 1.333.
8. **Experimental restatement.** Structural core stays, because the settled fact is a null result (no dependence on source or observer). Add one measured clause: "composing a velocity of speed c/n with a much slower one v (same direction) changes the speed by f·v with f within the measured 0.434 ± 0.02 for n = 4/3". Lean sketch (with `speedSq`, or `speed` on a line):
   `∀ u v, 0.74·c ≤ speed u ≤ 0.76·c → 0 < speed v ≤ c/10⁶ → speed u < speed (add u v) → 0.41·speed v ≤ speed (add u v) − speed u ≤ 0.46·speed v`, plus `∃` such a pair. Einstein's rule gives f = 1 − (u/c)² ≈ 0.42 to 0.45 on that range; plain addition gives 1 and the u + v − uv/c rule gives 0.25, so both fail.

## L2. The laws are the same in every moving frame

1. **Backing.** Direction independence of light speed: Michelson–Morley 1887; Herrmann et al. 2009 (rotating optical cavities, Δc/c ≲ 10⁻¹⁷ **[memory]**, Phys. Rev. D 80, 105011); Nagel et al. 2015 (rotating sapphire oscillators, fractional frequency change 9.2 ± 10.7 × 10⁻¹⁹ at 95% **[checked]**, https://www.nature.com/articles/ncomms9174). Matter sector: Sanner et al. 2019 (Yb⁺ clocks, 10⁻²¹ **[memory]**, Nature 567, 204). Energy dependence of light speed: Fermi GRB 090510, any linear effect needs a scale above 1.2 Planck energies (Abdo et al. 2009 **[memory]**, Nature 462, 331).
2. **Settled?** Settled bound; the tightest null results in physics. Whether it is exact at the Planck scale is open, and the loop quantum gravity sheet rightly says so.
3. **Statement.** Too weak and not about frames. `History`, `allowed` and `boostHistory` are free, and nothing ties them to `boost`, `interval` or `add`. Passes with History = Int, allowed = even, Vel = Int with speed 0, boostHistory v h = h + 2v. Galilean mechanics also passes as stated (Newtonian paths, Galilean boosts, any c), yet the Newton sheet says "partly" and the quantum mechanics sheet says "ruled out": the sheets answer the words (Lorentz invariance), the Lean asks only for some invertible symmetry. The content that makes a boost a Lorentz boost (it keeps the interval and changes times) sits in L6, not here.
4. **Overlap.** With L6's first three clauses (boosts keep the interval), which is what L2 should own. With L1 (Kennedy–Thorndike reads either way).
5. **Verdict.** RESTATE. Move "every boost below c keeps the interval, and some boost changes a time" from L6 to L2, and add the history clauses to it. Lean:
   `L2 := 0 < c ∧ (∀ d, interval d = distSq d − c²·time d²) ∧ (∀ v d, speedSq v < c² → interval (boost v d) = interval d) ∧ (∃ v d, speedSq v < c² ∧ time (boost v d) ≠ time d) ∧ (∀ v, speedSq v < c² → ∃ w, speedSq w < c² ∧ ∀ d, boost w (boost v d) = d) ∧ [the four history clauses as now]`.
   Then Galileo fails (x′ = x − vt, t′ = t does not keep x² − c²t²) and the line sheet still passes (it already proves `boost_keeps_interval`).
6. **Theory.** Special relativity (postulate). Meets today's goal on a line; would meet the restated one on a line with the proofs it has.
7. **Measured result.** Nagel et al. 2015: no change in the frequency difference of two orthogonal resonators as the apparatus turns and the Earth moves, 9.2 ± 10.7 × 10⁻¹⁹ (95%); raw (a beat frequency). Its reading as limits on nine named coefficients goes through the Standard-Model Extension; the raw result does not.
8. **Experimental restatement.** Keep structural. Reason: what experiments settle here is a null result, and invariance is the fact, not a number. If a windowed form is wanted so that theories with a preferred frame below the bounds can pass, the kit needs one new piece, the two-way light speed along a direction in a lab moving at v, with goal "for every lab speed up to 370 km/s (our speed against the afterglow) and any two directions, the two speeds differ by less than 10⁻¹⁷ c". I recommend offering that as the measured form and keeping the exact symmetry as a sufficient proof of it.

## L3. Space has three directions and time has one

1. **Backing.** Three large space directions: inverse-square laws, since flux spreading in n directions gives 1/rⁿ⁻¹. Coulomb exponent 2 to (2.7 ± 3.1) × 10⁻¹⁶ (Williams, Faller and Hill 1971, already F1's source); gravity 1/r² down to 52 µm (Lee et al. 2020, already G2's source). One time: no direct measurement; it is the signature that makes L1 and L4 possible.
2. **Settled?** Settled at every scale tested (down to about 50 µm for gravity, about 10⁻¹⁹ m for the other forces). Extra small directions are open, not excluded.
3. **Statement.** Lean matches the "To pass" text. But it is a declaration, not a result: hand over `Disp := Fin 4 → Rat` and write the formula into `interval`, and it is proved. Nothing ties `interval` to boosts, clocks or light, so Newton's theory could prove it as easily as relativity. Every sheet marks it "assumed" (forced fit), which is honest and shows no known theory derives it. The exact count of four is fine for a theory with folded-away directions (it hands over its large-scale displacements), and the string theory sheet reads it that way. The interval has no c in it while L6's has; consistent only after rescaling e₀.
4. **Overlap.** Evidence is F1's and G2's. Signature overlaps L6's interval clause.
5. **Verdict.** RESTATE so that it cannot be met by writing it down: tie the four displacements to time, distance and boosts. Lean:
   `L3 := ∃ e : Fin 4 → Disp, [spanning and unique, as now] ∧ (∀ a, c²·time (comb e a)² = a 0 · a 0) ∧ (∀ a, distSq (comb e a) = a 1² + a 2² + a 3²) ∧ (∀ a, interval (comb e a) = −a 0² + a 1² + a 2² + a 3²) ∧ (∀ v d, speedSq v < c² → interval (boost v d) = interval d) ∧ ∃ v d, speedSq v < c² ∧ time (boost v d) ≠ time d`.
   It stays a starting assumption for today's theories (Adapted), which is the honest label; a theory that derives 3 + 1 would earn it.
6. **Theory.** None derives it. Special and general relativity assume it; string theory needs ten and chooses how to fold six away.
7. **Measured result.** Williams, Faller and Hill 1971: force exponent 2 + q with q = (2.7 ± 3.1) × 10⁻¹⁶; raw in the sense of a null voltage between nested shells, read through a photon-mass or exponent model.
8. **Experimental restatement.** "The model's long-range force between point sources falls as 1/r^(n−1) with n = 3 space directions to within 10⁻¹⁵." That is already F1 and G2. So as a measured result L3 adds nothing to them; as a structural fact (one time direction, boosts mixing it with three space directions) it is worth one target. Keep it structural for that reason and cite F1/G2 as its measured side.

## L4. Nothing outruns light, and causes come before effects

1. **Backing.** Neutrinos from SN 1987A arrived within hours of the light after 168,000 years: |v − c|/c < 2 × 10⁻⁹ (Longo 1987 **[memory]**, Phys. Rev. D 36, 3276). Gravitational waves against gamma rays, GW170817: −3 × 10⁻¹⁵ ≤ (v_gw − c)/c ≤ +7 × 10⁻¹⁶ (Abbott et al. 2017, ApJ Lett. 848, L13 **[memory]**; G6 already quotes it). The one faster-than-light claim (OPERA 2011) was traced to a loose fibre and withdrawn; the corrected result agrees with c to a few × 10⁻⁶.
2. **Settled?** Settled bound for signal speed. Causal order is settled as far as anything is; general relativity allows closed timelike curves in exotic solutions, which its sheet notes.
3. **Statement.** Matches the words for one chosen frame. Weak in two ways. (i) `influences` is declared, and c need not be reached: a theory with only slow contact influences and any large c passes. (ii) "Causes come before effects" is only a fact for every observer if boosts keep the influence relation; the goal does not ask that. The line sheet says its L4 holds "almost by how they are defined", which is fair warning. The Cone kit (a local rule on a grid has a cone) is the right kind of derivation and should be what a pass looks like.
4. **Overlap.** L1 (same fact for velocities), Q5's no-signalling clause, F1 and G6 (waves at c).
5. **Verdict.** RESTATE (two added clauses). Lean:
   `L4 := 0 < c ∧ (∀ d, influences d → 0 ≤ time d ∧ distSq d ≤ c²·time d²) ∧ (∃ d, influences d ∧ 0 < time d ∧ distSq d = c²·time d²) ∧ (∀ v d, speedSq v < c² → influences d → influences (boost v d))`.
   The third clause says light itself is an influence, so c is the real limit; the fourth makes the order hold in every frame. The line sheet's proofs cover both (its sample influence (1, 0) is a light flash, and `LC.boost_forward` is the fourth clause).
6. **Theory.** Special relativity; relativistic field theory proves it as microcausality. Meets it in Lean on a line.
7. **Measured result.** GW170817/GRB 170817A: two signals of different kinds from one event 130 million light years away arrived 1.74 ± 0.05 s apart; raw (arrival times), with the speed bound needing only the distance and an assumed emission delay of 0 to 10 s.
8. **Experimental restatement.** Keep structural: the observation is "never seen", a null result, and the cone is the settled fact. A windowed form is easy if wanted: `distSq d ≤ (1 + 10⁻⁸)·c²·time d²`.

## L5. Moving clocks run slow (and moving rulers shorten)

1. **Backing.** Muons at γ = 29.33 in the CERN storage ring lived 64.378 ± 0.026 µs **[checked via arXiv:2406.05150]** against 2.197 µs at rest, agreeing with γ to about 1 part in 1000 (Bailey et al. 1977, Nature 268, 301). Ives–Stilwell 1938 (Doppler shift of moving hydrogen). Botermann et al. 2014: Li⁺ ions at 0.338c, γ·√(1 − β²) = 1 within ±2.3 × 10⁻⁹ **[checked]**, https://ui.adsabs.harvard.edu/abs/2014PhRvL.113l0405B. Chou et al. 2010: seen at 10 m/s with optical clocks.
2. **Settled?** Time dilation: settled bound at 2 × 10⁻⁹. Length contraction has never been measured directly; it is inferred (Michelson–Morley read with time dilation, the shape of heavy-ion collisions).
3. **Statement.** The words say clocks and rulers; the Lean says only clocks. The formula is demanded exactly. Passable by writing the formula into `clockRate` with nothing else in the model (finding B): the line sheet says as much. Meetable by special relativity (done on a line). Newton and 1925 quantum mechanics rightly fail (rate 1).
4. **Overlap.** G5 (clocks in gravity) is separate physics. With the clock–boost tie of finding B it would overlap L2 by design.
5. **Verdict.** RESTATE. Words: "Moving clocks run slow." Drop the rulers, or state them as following from L2 and L5. Add the tie to boosts and use the measured window (below).
6. **Theory.** Special relativity. Meets it in Lean on a line.
7. **Measured result.** Botermann et al. 2014: two lasers, one with and one against a Li⁺ beam at β = 0.338, are on resonance when ν₁ν₂/(ν_a ν_p) = 1 within 2.3 × 10⁻⁹; raw (laser frequencies). Bailey 1977: lifetime ratio 29.3 at γ = 29.327(4) **[memory]**, 0.1%; raw lifetimes, γ from the orbit frequency.
8. **Experimental restatement.** "For a clock moving at 0.338c the rate, squared, times c²/(c² − v²), is 1 within 5 × 10⁻⁹; for one with c²/(c² − v²) = 29.33² the rate is 1/29.33 within 0.1%." Lean:
   `L5 := 0 < c ∧ (∃ v, 0.33²·c² ≤ speedSq v ≤ 0.35²·c²) ∧ (∀ v, speedSq v < c² → 0 < clockRate v) ∧ (∀ v, 0.33²·c² ≤ speedSq v ≤ 0.35²·c² → Near (clockRate v² · c²) (c² − speedSq v) (5·10⁻⁹·c²)) ∧ (∀ v d, speedSq v < c² → distSq d = 0 → time (boost v d) · clockRate v = time d)`.
   The exact formula proves it, so the line sheet keeps its pass (it has velocities in the window: D = 3/2 gives speed 5/13 ≈ 0.385, so widen the window's ∃ to the range the experiments span, 0.064c to 0.9994c, or pick D = 7/5, speed 0.324; choose when writing it).

## L6. Two boosts in different directions leave a rotation

1. **Backing.** The factor ½ in the spin–orbit splitting of atoms (Thomas 1926): hydrogen's 2P splitting is about 10,969 MHz, half of what the electron's magnetic moment gives without the rotation. Muon spin in a storage ring: the spin turns ahead of the momentum by a·γ ≈ 0.034 turns per orbit, which holds only with the Thomas term (Bailey et al. 1979; Fermilab g − 2, 2021 to 2025).
2. **Settled?** Settled as mathematics: it is a theorem about Lorentz boosts in two or more space directions. As observation it is always seen through atomic theory or the spin equation of Bargmann, Michel and Telegdi, so the current label "raw" is wrong; it should read "fitted: through Dirac/atomic theory".
3. **Statement.** Lean matches the words. Problems: (i) finding A, it needs two space directions and `dist`, so honest pieces need square roots; no sheet meets it and special relativity, the theory that explains it, cannot with `Rat` and a full displacement space. (ii) R is any map keeping time and distance, not a linear rotation, and w is free. (iii) Its first three clauses are L2's content. Newton and Galilean quantum mechanics rightly fail (their boosts commute).
4. **Overlap.** Follows from the restated L2 plus L3 in any theory; it is a corollary, not an independent observation. Q8 (g − 2) uses the same precession experimentally.
5. **Verdict.** RESTATE and relabel. Keep it as the one target that forces boosts to be the real 3 + 1 ones (after L2 takes the interval clauses), with `distSq`, with w tied to `add u v` (finding B), and with "via" changed to fitted. If the list becomes experimental results only, MERGE into L2, since no experiment isolates it; say so in the changelog and keep the id.
   Lean: `L6 := (∀ u v, speedSq u < c² → speedSq v < c² → ∃ w, speedSq w = speedSq (add u v) ∧ ∃ R, (∀ d, time (R d) = time d ∧ distSq (R d) = distSq d) ∧ ∀ d, boost u (boost v d) = boost w (R d)) ∧ ∃ u v, speedSq u < c² ∧ speedSq v < c² ∧ ∀ w, ∃ d, boost u (boost v d) ≠ boost w d`.
6. **Theory.** Special relativity (Thomas 1926; Wigner 1939). True of the theory, not yet in Lean; meetable in core Lean once finding A is fixed (rational boost matrices in 2 + 1 are enough).
7. **Measured result.** Hydrogen n = 2 fine-structure interval 2P₁/₂–2P₃/₂ ≈ 10,969.0 MHz **[memory]** (Lamb-era microwave measurements; Hagley and Pipkin 1994 for 2S–2P₃/₂). Inferred through atomic theory: to refit, a theory needs its own bound-state calculation.
8. **Experimental restatement.** "Predict hydrogen's 2P fine-structure interval, 10,969 MHz, to the measured accuracy" needs quantum pieces as well as kinematics, so it belongs with Q7 as a second hydrogen number, not in the L family. Keep L6 structural, marked as a consequence, for that reason.

---

## C1. Energy is conserved

1. **Backing.** Single-event conservation in Compton scattering: Bothe and Geiger 1925 and Compton and Simon 1925 (which ruled out conservation only on average). Beta decay: the missing energy was a particle, found by Cowan and Reines 1956. Rest energy included: Rainville et al. 2005 compared the mass lost in neutron capture by sulphur and silicon with the gamma-ray energy, 1 − Δmc²/E = (−1.4 ± 4.4) × 10⁻⁷ **[memory]** (Nature 438, 1096).
2. **Settled?** Settled for every closed process measured. For the universe as a whole no total energy is defined in general relativity; the goal does not ask for that (the theory chooses its closed system), and the GR and ΛCDM sheets say it correctly.
3. **Statement.** Says what the words say, for one closed system the theory picks. Met by Newton in Lean (elastic bounce on a line). Weak points: `evolve` need not be a flow (Newton's is "bounce once if t > 0"; evolve 1 twice is not evolve 2), so no dynamics is really required; a toy (a, b) ↦ (a + t, b − t) passes. The two-part split forces interaction or field energy to be assigned to one part; harmless but worth a comment in Model.lean. Energy is not tied to the generator of `evolve` (Noether), which is beyond core Lean.
4. **Overlap.** T4 (reversible evolution) uses a different kit; none in Lean. M1's "decays go downhill in mass" is energy conservation with rest energy, stated in the Quanta kit.
5. **Verdict.** KEEP, with one tightening: add the flow law `∀ s t x, 0 ≤ s → 0 ≤ t → evolve (s + t) x = evolve s (evolve t x)`. Newton's sheet would then need positions in its state (still rational: straight lines and one bounce).
6. **Theory.** Newton (in its domain), and every later theory through Noether's theorem. Newton meets it in Lean; the others are true but not yet in Lean.
7. **Measured result.** Rainville et al. 2005: energy out equals mass lost times c² to 4.4 × 10⁻⁷; raw (a crystal-diffraction wavelength and a Penning-trap mass ratio).
8. **Experimental restatement.** Keep structural: conservation is a null result over every process, and the structure (a total that stays while parts trade) is what is settled. Rainville's number is really a test of rest energy, E = mc², which is **not among the 60 targets**; Newton's theory fails it. I recommend it as a new target in the L family (next free id), in the windowed form: "when a bound system gives off energy E, its mass falls by E/c² within 5 × 10⁻⁷".

## C2. Momentum is conserved

1. **Backing.** Compton and Simon 1925 (recoil directions event by event). Every collider balances transverse momentum to find unseen particles. Newton's third law for gravity: lunar laser ranging limits any self-push of the Moon from its uneven makeup, active/passive mass ratio of iron and aluminium equal to 4 × 10⁻¹² (Bartlett and Van Buren 1986 **[memory]**, Phys. Rev. Lett. 57, 21).
2. **Settled?** Settled.
3. **Statement.** Same shape as C1, with three components fixed (ties it to L3's three directions; a line theory pads with zeros, as Newton's sheet does). Same weak points as C1. Newton meets it in Lean.
4. **Overlap.** None in Lean. C1 to C3 are one template applied three times; in relativity energy and momentum are one conserved four-vector, so C1 and C2 could be one target, but Newton treats them separately and the list is about observations, so two is defensible.
5. **Verdict.** KEEP (same flow-law tightening as C1).
6. **Theory.** Newton (third law); later theories through translation symmetry. Met in Lean by Newton.
7. **Measured result.** Bartlett and Van Buren 1986: no anomalous acceleration of the Moon's centre, bounding third-law violation at 4 × 10⁻¹²; inferred from ranging residuals through a model of the Moon's makeup.
8. **Experimental restatement.** Keep structural, for the same reason as C1.

## C3. Angular momentum is conserved

1. **Backing.** Kepler's second law. Einstein and de Haas 1915: reversing a rod's magnetisation makes it turn. Beth 1936: circularly polarised light carries ħ per photon and twists a wave plate (Phys. Rev. 50, 115). Selection rules in every atomic transition.
2. **Settled?** Settled.
3. **Statement.** Same template. Not yet met by any sheet: Newton's line collision has zero angular momentum by construction. It is true of Newton's theory and meetable in core Lean (two point masses in a plane with an off-centre impulse stay rational), so this is "not yet in Lean", not a failure.
4. **Overlap.** M5 (spin one half) is about a different thing. None.
5. **Verdict.** KEEP (flow-law tightening).
6. **Theory.** Newton (central forces); later theories through rotation symmetry. True, not yet in Lean.
7. **Measured result.** Beth 1936: torque on a half-wave plate from circularly polarised light matches ħ per photon to about 10%; raw (a torsion pendulum).
8. **Experimental restatement.** Keep structural.

## C4. Electric charge is conserved

1. **Backing.** No electron decay into neutral particles: lifetime over 6.6 × 10²⁸ years at 90% (Borexino, Agostini et al. 2015, Phys. Rev. Lett. 115, 231802). Bulk matter neutral to 10⁻²¹ e (Bressi et al. 2011 **[memory]**), which is more about charge steps (M4).
2. **Settled?** Settled bound.
3. **Statement.** Same template in the Conserved kit, with no link to the Quanta kit's `charge`. Same weak points as C1. No sheet meets it. Maxwell's theory explains it (continuity follows from the equations) and should be the first to; with rationals a two-region toy with a current is easy, so it is "not yet in Lean". Newton says nothing, correctly.
4. **Overlap.** Real: M1 asks "decays conserve charge", M8 asks "whatever turns into whatever keeps the total charge", and C4's own evidence line points at M1. Charge conservation is asked three times, on two unrelated pieces, and M1's electron half and C4 rest on the same Borexino number.
5. **Verdict.** KEEP as the home of charge conservation, and RESTATE to use the Quanta kit so the three agree: either define the Conserved kit's charge from particle kinds, or move M8's clause here: `∀ a b, becomes a b → (a.map charge).sum = (b.map charge).sum`, with some `becomes` that changes which kinds carry the charge. Then M1 keeps only baryon number and the proton (Super-Kamiokande), and M8 drops its charge clause or cites C4.
6. **Theory.** Maxwell's electromagnetism; quantum electrodynamics (gauge symmetry). True, not yet in Lean.
7. **Measured result.** Borexino 2015: no 256 keV gamma line from e → γν in 408 days; lifetime > 6.6 × 10²⁸ years (90%); raw count limit, read through one assumed decay mode.
8. **Experimental restatement.** Keep structural: the measurement is a null result and the bound is on a rate the correct theory sets to zero. Windowed form if wanted: "the model's rate for any change of total charge is below 1/(6.6 × 10²⁸ years) per electron".

---

## Summary

| Id | Verdict | One-line reason | Proposed measured result |
|---|---|---|---|
| L1 | RESTATE | Sound, but a non-Einstein rule passes and the cited source tests L2 | Alväger 1964, k = (−3 ± 13) × 10⁻⁵ (source independence); Fizeau drag 0.434 ± 0.02 as a windowed clause |
| L2 | RESTATE | Too weak: any invertible action on a made-up history passes, Galileo included; give it L6's interval clauses | Nagel 2015, 9.2 ± 10.7 × 10⁻¹⁹ (stay structural: null result) |
| L3 | RESTATE | A declaration, met by writing the formula down; tie it to time, distance and boosts | Coulomb exponent 2 ± 3 × 10⁻¹⁶ (same as F1; stay structural) |
| L4 | RESTATE | c need not be reached and order is not shown for every frame; two clauses fix it | GW170817, (v − c)/c between −3 × 10⁻¹⁵ and +7 × 10⁻¹⁶ (stay structural) |
| L5 | RESTATE | Words promise rulers, Lean has clocks only; exact formula should be a measured window | Botermann 2014, ±2.3 × 10⁻⁹ at 0.338c; Bailey 1977, 0.1% at γ = 29.3 |
| L6 | RESTATE (or MERGE into L2 if the list goes experimental-only) | A corollary of L2 + L3; labelled raw but inferred through atomic theory; unmeetable over Rat as written | Hydrogen 2P splitting ≈ 10,969 MHz, fitted; belongs with Q7 |
| C1 | KEEP (+ flow law) | Right fact, met by Newton; evolve should be a real flow | Rainville 2005, 4.4 × 10⁻⁷, which is really E = mc², a missing target |
| C2 | KEEP (+ flow law) | Same | Bartlett–Van Buren 1986, 4 × 10⁻¹² (stay structural) |
| C3 | KEEP (+ flow law) | Same; true of Newton, not yet in Lean | Beth 1936 (stay structural) |
| C4 | KEEP, RESTATE on the Quanta kit | Asked three times (M1, M8, C4) on unconnected pieces | Borexino 2015, τ > 6.6 × 10²⁸ years (stay structural) |

Sheets against the expectation "Newton meets conservation, not relativity; special relativity meets relativity": they agree. Newton meets C1 and C2 and marks L1, L4, L5, L6 ruled out; special relativity meets L1, L2, L4, L5. The one mismatch is L2, where the Lean goal as written would let Newton pass and the sheets answer the stronger words instead.
