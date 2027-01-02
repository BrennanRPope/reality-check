# Changes to the targets

Target ids are permanent. When a goal's statement changes, it is recorded here with the reason, newest first.
A goal is only ever reworked, never deleted.

## Jan 1, 2027: Mathlib is no longer a dependency

Reality Check now stands on core Lean alone. The layer on [Mathlib](https://github.com/leanprover-community/mathlib4)'s real numbers,
`RealityCheckCalculus`, is gone, and so are the models that quantum mechanics and ΛCDM had on those reals. Both sheets hand over the models
they already had on the library's constructive reals, and meet the same targets with them.

- **What it proved is in the core library**, without the axiom of choice, from the pull requests since Dec 27; some of it asks for more than
  Mathlib did.
- **Four things cost more this way**: a slope comes with a bound, a wave brings its areas, no model made of waves meets the goals as they are
  written, and bending up needs a steady gain. The README says each in full
  ([What doing without Mathlib costs](README.md#what-doing-without-mathlib-costs)).
- **A theory on Mathlib plugs in as before.** [examples/on-mathlib](examples/on-mathlib) is one, in a package of its own with its own pinned
  Mathlib, and the build sends it through the public workflow on every pull request.
- **A sheet that imports `RealityCheckCalculus`, or passes `layers: calculus`,** has to change. The reals come in with one line,
  `{ S := ℝ }`, as in the example; for the kits, cite Mathlib's own theorems or the library's. The workflow no longer has a `layers:`
  setting. A sheet that isn't ready can stay on `run.yml@v0.2.0` with `targets-ref: v0.2.0`.
- **Carrying pieces from the fractions to Mathlib's reals** went with the layer: `realScalars`, `realEmbedding`, the facts about reading a
  fraction as a real (`toR`), and `Quanta.toReals`, `Thermo.toReals` and `Derived.toReals`. The example now has the one piece such a sheet
  needs, `realEmbedding`; the library's own `Quanta.carry`, `Thermo.carry` and `Derived.carry` do the rest.
- **A package that got Mathlib through this one** has to ask for it itself.
- **The build** fetches nothing but Lean for its own package, and fails if any file but the example imports Mathlib. A new check,
  `examples/ExactCopy.lean`, shows that a target met with choice, and proved again without it on an exact copy of the model, counts as
  choice-free, a derived number included; the two sheets showed that until now.
- Every fine enough grid has averages of its own (`WideGrid.exists_own_average`), which the spreads about them asked for.

No goal, window or score changed, and each score's choice-free figure is the same.

## Jan 1, 2027: waves with spin and pairs of waves, without choice

Facts about waves that were proved only on Mathlib's reals, said again in the core for waves handed over with their areas:

- **Squeezing a wave** (`RealityCheck/WaveRules.lean`): its size and two spreads change by fixed factors (`squeezed_areas`), so there is a wave of
  size 1 as narrow as you like (`RealityCheck/NarrowWave.lean`, `narrow`), and every wave kept to a short stretch has a small spread
  (`short_spread`). Two smooth waves mix to one (`SmoothWave.mix`), and momentum may act on
  either side of an overlap (`SmoothWave.momentum_symmetric`).
- **Momentum read on a grid** (`RealityCheck/GridLimit.lean`): over a stretch, the squared spread read from neighbours settles on the wave's own
  (`grid_momentum`).
- **A grid that gets wider as it gets finer** (`RealityCheck/WideGrid.lean`): the wave's size, spreads and averages, read on the grid with
  nothing past its ends, settle on the line's (`wide_momentum`, `place_average`, `momentum_average`), and so do the spreads about the averages
  the grid itself reads (`place_own_centre`, `momentum_own_centre`). The grid's exact bound reaches the line's (`bound_from_grids`).
  `Area.WideArea` is the area with one step length for every stretch. A curve whose ups and downs are bounded in all has it as soon as it
  has an area (`Area.LineArea.wide`), and it is the same number (`Area.LineArea.eq_wide`).
- **Asking a wave with spin** (`RealityCheck/SpinWaves.lean`): what a yes leaves decides every later chance (`asked_next`), three paths interfere
  only in pairs (`three_paths`), and a full turn is −1 (`full_turn`).
- **Pairs** (`RealityCheck/PairWaves.lean`): swapping two particles changes no average of the total spin (`average_swapped`), by areas over the plane
  (`RealityCheck/PlaneArea.lean`).
- **The matter era's two ends are exact** (`RealityCheck/Expansion.lean`): the curve has each height up to today's at a time worked out with one root
  and one logarithm (`timeAt`), so the scale factor is exactly 1/100 and exactly 1/4 there. They were fractions near those times before.
- **Growth from small steps** (`RealityCheck/StraightSteps.lean`): (1 + x/n)ⁿ closes in on e^x for any x, growing or falling (`exp_limit`).
- `Area.HasArea` and `Area.LineArea` are now two cases of `Area.Settles` and `Area.Grown`, and the plane's area is a third. They say what they said
  before.

No goal, window or score changed.

## Jan 1, 2027: the universe's curve from its start, without choice

`RealityCheck/Logarithm.lean` gives a constructive real not below 1 its logarithm (`exp_log`). The picture: cut the line into equal parts
and count how many fit before the exponential's first terms pass the number. The exponential is steep, so the counts settle.

`RealityCheck/Expansion.lean` uses it to place the start of the flat universe's curve:

- **The start** (`start`) is half a logarithm before now, and the scale factor is 0 there (`scale_start`).
- **Counted from there** the curve is the textbook sinh u / sinh u₀ (`growth_from_start`), with tanh u₀ = √Ω_Λ (`start_ratio`).
- **The scale factor grows at every later time** (`scale_rises_from_start`) and is above 0 there (`scale_pos`).

No goal, window or score changed.

## Dec 28, 2026: the build fails on a Lean file that no list names

A layer is built and audited from the list of imports at its top, so a file missing from the list is never compiled. For `Theories/`
the build already said so; for `RealityCheck/` and `RealityCheckCalculus/` nothing did. `scripts/imports.py`, the build's first step,
now checks all three lists against their Lean files, in place of the check on `Theories/` alone.

No goal, window or score changed.

## Dec 28, 2026: three small gaps in the uncertainty bound on grids

- **Place need not be symmetric** for the two orders of place and momentum to differ by i times the real part of how much the state looks
  like itself one step on (`EvenSteps.orders`). `EvenSteps.commutator` says it with momentum itself, for a place that keeps the one mix
  momentum makes, the step up less the step down, times a number. A ladder is even steps with a symmetric place; its bound, and the
  comparison with place moved to the left of the overlap (`Ladder.gap`), still ask for that.
- `Ladder`'s fields `back`, `up` and `down` now come from `EvenSteps`: `L.back` still works, but the full name `Ladder.back` and the old
  order of its parts don't.
- **The bound with its roots taken** (`lengths_bound`), wherever the lengths have roots, as they do on the constructive reals.
- **The points may carry any names**, by listing them; said where the finite rule is ruled out.

No goal, window or score changed.

## Dec 28, 2026: a wave with its areas worked out, without choice

`RealityCheck/BumpWave.lean` hands the uncertainty bound its first wave with all three areas: the square of the bump 1 − x², nought
outside −1 to 1.

- **No corner**: what is left of a number above 0 has a corner, and its square has none, by one inequality for both sides.
- **Its areas are fractions** (`wave_areas`): size 256/315, squared spread in place 256/3465 and in momentum 256/105. Each power of the
  bump has a fixed share of the area of the one before, since x·Bⁿ is 0 at both ends.
- **It meets the bound and comes near the limit** (`wave_bound`, `near_bound`): four times the two squared spreads multiplied is twelve
  elevenths of the squared size.

No goal, window or score changed.

## Dec 28, 2026: a curve whose slope rises bends up, without choice

`RealityCheck/Area.lean` gains `EvenSlope.bends_up`: a curve whose slope rises bends up, so its height is below the middle of its
neighbours'.

No goal, window or score changed.

## Dec 28, 2026: the rate alone fixes the decay curve, without choice

`RealityCheck/DecayCurve.lean` proves that S′ = −Γ·S has one solution for each start. The picture: run one curve forwards and another
with the same rate backwards at once. What one loses the other gains, so their product is level, and its two ends compare the curves.

- **One curve** (`decay_only`): on the constructive reals, any curve that changes at the rate −Γ times itself is S(0)·e^(−Γt), for decay
  and growth alike, before time 0 and after, by one argument. It takes the place of an earlier statement for a start of 1, a rate not
  below 0 and the time from 0 on, which it gives back.
- **Two curves with the same rate keep their ratio** (`TameCurve.ratio_of_same_rate`): S(b)·T(a) = S(a)·T(b), on numbers with a whole
  number above each.
- **Two curves that start together stay together** (`same_fall`), on the same numbers, for a rate not below 0 and any start: side by
  side in short ticks, each tick keeps the same share of both, so only the ticks' tiny misses can part them.
- **The slope is asked evenly over the stretch**, with one bound for all of it.
- **The rules it needs** are in `RealityCheck/TameCurve.lean`: the slopes of sums, multiples and products, for even slopes.

No goal, window or score changed.

## Dec 28, 2026: a phase as many small straight steps, without choice

`RealityCheck/StraightSteps.lean` builds a turn from the step Schrödinger's equation gives. The picture: a hand that steps along the
tangent ends a little outside the circle each time, by about the step's square; n of those together are as small as you like once the
steps are.

- **The limit** (`turn_limit`): with n·u = T, (1 + iu)ⁿ comes within any margin of e^(iT) from some number of steps on.
- **A number near 1 has powers near 1** (`power_near_one`), the one bound behind it.

No goal, window or score changed.

## Dec 28, 2026: the ring's own root and phase, without choice

`RealityCheck/RingPhase.lean` hands the ring of points its own root of 1. The picture: cut a full turn into N equal ticks; after all of
them the hand is back.

- **The root** (`omega_pow`): the hand after one tick, whose N-th power is 1. Familiar name: e^(2πi/N). (In Lean `omega N` belongs to a
  ring of N + 1 points, so there is always a point.)
- **The phase is the line's at the grid points, exactly** (`phase_grid`, `ring_phase`): with a spacing a whose square is one tick, m·n
  ticks turn the hand as far as the rectangle m·a by n·a does on the line.
- **The line's rule is the limit of the ring's** (`phase_limit`): as the ring gets more points the spacing goes to 0 (`spacing_small`),
  every place on the line has grid points within two steps of it (`near_point`), and the ring's phases there close in on the line's.
  The nearest grid point can't be picked without choice, so the limit is proved for every one that near.

No goal, window or score changed.

## Dec 28, 2026: the quarter turn, without choice

`RealityCheck/QuarterTurn.lean` builds a constructive real where cosine is 0 and sine is 1; its familiar name is π/2. The picture: stand a
little short of the top of the circle and go on by how far the hand still leans to the side. Each step is kept below a bound and
leaves the lean under half of it, so the bound halves every time, the walk settles, and where it settles nothing is left to lean.

- **i, −1 and 1 are one, two and four quarter turns** (`turn_quarter`, `turn_half`, `turn_full`).
- **No zero is searched for by comparing numbers**, which can't be done on constructive reals; every step of the walk is a fraction.
- **The two coupled spins swap completely** (`TwoSpins.z_flip`): the one that started up is all the way down when the exchange's phase
  has gone a quarter round.

No goal, window or score changed.

## Dec 28, 2026: the uncertainty bound for every smooth wave, without choice

`RealityCheck/WaveUncertainty.lean` proves the bound on the line for every smooth wave that dies away, about any two centres:
N² ≤ 4·U·W, with N the wave's size and U and W its squared spreads in place and momentum. It holds on any numbers a theory can bring that
have a whole number above each, as the fractions and the constructive reals do; without that it can fail.

- **One picture, no grids**: a mix of the wave's two spreads never has a size below 0, and the cross term's area is −N because what dies
  away has no area under its slope (`SmoothWave.no_area`).
- **What is asked of the wave** is written out (`SmoothWave`), and its three areas are handed over with it.

The build's list of sample sheets now fails when two rows name the same sheet, and three facts about order moved from `Expansion.lean`
to `Slope.lean`, where any numbers a theory can bring have them (`neg_le_neg`, `pos_of_cube_pos`, `lt_of_cube_lt`).

No sheet uses it yet: it needs a wave with its areas worked out. No goal, window or score changed.

## Dec 28, 2026: the area under a curve, without choice

The first piece of the uncertainty bound for every smooth wave: areas, on any numbers a theory can bring (`RealityCheck/Area.lean`).
The picture: a row of thin boxes under the curve. The area is the one number that no thin enough row misses by more than you allow.

- **A property of a number, not an operation**, so no limit is built and nothing is chosen. Areas add and stretch
  with the heights. On numbers with a whole number above each, a curve has at most one area (`HasArea.unique`) and areas keep their order;
  without that, a stretch too long for any row of thin boxes has every number as its area.
- **A rise is the area under its slope** (`area_of_rise`), when the slope is measured evenly over the stretch.
- **Over the whole line** the areas from −L to L settle on one number (`LineArea`).

No sheet uses it yet. No goal, window or score changed.

## Dec 28, 2026: ripples in step with the universe, without choice

ΛCDM's exact model carries K5 too: from redshift 99 to 3 a small ripple keeps growing, in step with the model's own scale factor. It
was the last goal that a sample sheet proved only on Mathlib's reals. The sheet doesn't count it as met, before or after, because
pieces are written in. The picture: the curve behind the scale factor is a rising part plus a rising part, so it can only rise.

- **The scale factor grows at every time after the start** (`Expansion.scale_rises`), so a ripple that is a fixed share of it does too.
- **The era's two ends are fractions**: the scale factor is 1/100 at one, to within a part in a hundred, and 1/4 at the other, to within
  a part in 250 (`scale_at_start`, `scale_at_end`), from brackets of the exponential at a fraction (`ConstructiveReal.exp_between`).
- **Put in by hand**, as before: that the ripple follows δ = 10⁻⁵·a on this curve. It solves the growth equation for matter alone
  (`MatterEra.growing_mode`); the cosmological constant's small correction is left out.
- **The build** now asks of every sample sheet what it asked of quantum mechanics' alone: each goal that counts as met has a proof
  without choice. A sheet in `Theories/` that isn't on the list of sheets to run fails it.

K5 stays partly derived, so no score changed. No goal or window changed.

## Dec 27, 2026: every ladder of steps has the bound, without choice

Four things the grids still had only on Mathlib's side are proved without choice. The picture: a ladder is a place, a step up and a
step down; whichever way you climb, each link leaves one spacing.

- **Any ladder, not only a grid's** (`InnerProduct.Ladder`): when a step up in one state is a step down in the other, and each step
  moves the place by the same spacing, the two orders differ by how much a state looks like itself one step on, and the bound
  follows (`Ladder.uncertainty`). An even row of points is a ladder (`GridWaves.grid_ladder`), and `grid_uncertainty` is now that one
  proof with nothing added.
- **Position and momentum are symmetric between any two waves** (`place_symmetric`, `momentum_symmetric`), so their averages are plain
  numbers for a reason, not by a sum of their own (`Symmetric.mean_im`).
- **No finite table, over any field of characteristic 0** (`no_finite_rule_charZero`), beside the one for amplitudes: both read down the
  same diagonal (`points_times_rule`). It holds wherever as many ones as there are points don't add up to 0 (`no_finite_rule_field`).
- **The line's rule for spinors too** (`line_rule`): the values at each place are anything amplitudes can scale.

For a sheet that uses these files: `turned` and `line_rule` take a new argument, `scale`, how an amplitude scales a value, and
`line_rule` asks that scaling twice is scaling by the product. For one amplitude at each place `scale` is multiplication, and the
statement is the old one. The lemmas `inner_momentum`, `links_back`, `place_mean` and `momentum_mean` are cases of the new facts and are
gone; `Symmetric.mean_im` gives the two means. Two helpers that nothing uses are gone too: `add_up_same`, which `sumTo_scale` with
`ones_plain` gives, and `sumTo_im_zero` (a sum of amplitudes with no imaginary part has none), which has no replacement.

Still only on Mathlib's reals: the ring's own root and its phase, and the limits as the spacing shrinks. No goal, window or score
changed.

## Dec 27, 2026: the uncertainty bound on every grid, without choice

The exact uncertainty bound for waves on finitely many points, the wave on one point, the rule no table keeps, and the clock and
shift are proved without choice (`RealityCheck/GridWaves.lean`, for Q9): the line's rule on the constructive reals, the rest on any
numbers a theory can bring. The picture: walk along a string of beads link by link; every place cancels between going up and going
down, and one spacing per link is left.

- **The bound is exact on every grid** (`grid_uncertainty`): any number of points, any even spacing, any two centres, and values in
  any inner product space, spinors among them. In place of 1 stands how much the wave looks like itself one step on.
- **A wave on one point** has no spread in place, so the plain bound fails there (`one_point_no_spread`).
- **No finite table keeps xp − px = c** (`no_finite_rule`): on the diagonal the products are trades, and trades add to nothing.
- **Clock and shift**: on a ring the two orders differ by ζⁿ, exactly, for any ζ with ζᴺ = 1 (`ring_rule`), and on the line by e^(ist),
  for waves with one amplitude at each place (`line_rule`).
- **The kit underneath is wider.** `Uncertainty.lean`'s inner products, Cauchy and Schwarz's inequality included, now hold on the
  constructive reals too, where no two numbers can be compared for free, and the bound is proved about any two centres
  (`about_bound`). `robertson` is the case of the two centres ⟨s|xs⟩ and ⟨s|ps⟩, and no longer asks for a unit state; they are the means
  when the state has length 1.
- **Still only on Mathlib's reals**: the ring's own root e^(2πi/N) and its phase, equal to the line's at the grid points; that position
  and momentum are symmetric between two different waves (here only that their averages are plain numbers, which is what the bound
  needs), and the step rule behind them for any ladder of steps, not only a grid's; the line's rule for waves with several amplitudes
  at each place, such as spinors; and every limit as the spacing shrinks (the spreads, the averages, the phases, and the bound as a
  limit).
- **A neutron above a mirror** (`MatterWaves.airy_solves`, for G14) now writes out the wave's own slope, ψ′ = f′(z/ℓ − a)/ℓ, as well
  as the slope of that, so it says all that the fact on Mathlib's reals says.
- **The build** fails if quantum mechanics' sheet is gone, renamed or meets no goal, and the workflow that writes the theory pages
  stops when its script does.

The kits on Mathlib's reals are still here. No goal, window or score changed.

## Dec 27, 2026: the slopes of growth and of turning, without choice

Five facts about slopes that Reality Check had only on Mathlib's reals are proved on the constructive reals too, without choice.
The picture for all: near any place, a curve that grows or turns is its own copy near 0, stretched or turned.

- **Growth and turning** (`RealityCheck/SmoothCurves.lean`): the slope of eʳ is eʳ, and the slopes of cosine and sine are −sin
  and cos. So a decaying sample falls at the rate Γ times what is left (`survival_slope`, for M2), and a plane wave e^(ikx)
  carries momentum k (`wave_momentum`, for C2 and C3).
- **Rising curves** (`RealityCheck/Slope.lean`): where a slope is above zero the curve keeps that rate over a short step, to
  within any share of it (`HasSlope.near_rate`), so it is rising there (`HasSlope.rises`). On any numbers a theory brings.
- **A neutron above a mirror** (`MatterWaves.airy_solves`, for G14): the shifted, stretched solution of Airy's equation solves
  Schrödinger's, slopes included. Quantum mechanics' answer cites this in place of the kit on Mathlib's reals.
- **One thing less put in by hand for decay** (M2): that the chance to survive stays from 0 to 1 follows from the rest
  (`SteadyDecay.share`), so it is no longer asked for.
- **Tidying.** Three order facts of `Expansion` now live only in `Slope`, on any numbers a theory brings. `le_of_eq_add` had a twin
  there; the other two moved, and are renamed: `sq_le` is `mul_self_le_of_within`, and `le_of_sq_le` is `le_of_mul_self_le`.
- **The build** stops when Lean itself fails in a step that also saves its output, and fails if a goal quantum mechanics meets
  loses its proof without choice, or is newly met with choice alone.

The kits on Mathlib's reals are still here. No goal, window or score changed.

## Dec 27, 2026: quantum mechanics' exact model holds a decay and a turn

Quantum mechanics' exact model moves from the fractions to the constructive reals, so the four goals it still met only with
choice, decay (M2) and the conservation goals (C1 to C3), are met there without it. The picture: the same dial with finer marks.
Every reading stays where it was, and e^(−t) and cos t, which are not fractions, now have a place.

- **One lift, not a second model.** `RealityCheck/Lift.lean` carries any kit on the fractions to numbers that hold a copy of
  them (`FractionEmbedding`), with one proof per goal. Mathlib's reals use the same proofs now, so the copy of each in
  `RealityCheckCalculus/Lift.lean` is gone.
- **Decay is the limit of equal ticks** without choice too (`ExponentialDecay.survival_limit`), and the only chance to survive
  that keeps no memory and starts out at its rate Γ, losing the share Γt over a short tick t to within its square
  (`survival_only`).
- **Still put in by hand:** that the excited atom keeps no memory, and its rate; the two spins' energy with its two
  couplings; that an energy state turns at the rate of its energy; and, for C2 and C3, which two waves the levels are.
- **For outside sheets:** `Quanta.toReals` no longer takes the two forces and the strong coupling as optional inputs; nothing here
  passed them. `Quanta.carry` takes them.
- **The scores.** Every goal quantum mechanics meets is now choice-free: 15 of the 15 on the whole list, up from 12. Its score
  stays 12 of 41, because M2 counts as partly derived and C1 to C3 lie outside its domain.

No goal or window changed.

## Dec 27, 2026: two spins that trade energy, without choice

Energy, momentum and angular momentum passing between two parts while the total stays (C1 to C3), on the constructive reals and
without choice (`RealityCheck/TwoSpins.lean`). The picture: four hands, each turning at its own steady rate. Turning never
changes a hand's length, and every total is made of the lengths, so no total can change.

- **Cosine and sine** (`RealityCheck/Turning.lean`) come from the exponential's own proof: the same series, weighted by 1, i, −1,
  −i, and the same square of terms. Nothing needs π.
- **One proof for both:** the exponential is now one case of a series with weights up to 1 (`ConstructiveReal.ofSeries`), so
  `ExpSeries.sum_sub_le` and `ExpSeries.sum_close` give way to their weighted forms. `Expansion.of_fractions` and
  `lt_of_fractions` moved to `ConstructiveReal`, and `Expansion.share_pos`, a case of the second, is gone.
- **`Complex`** now takes its parts from any commutative ring, so the constructive reals can be amplitudes.
- **The energy is in the file.** Applied to each of the four states it gives that state back, times the state's own energy
  (`energy_states`), and the total the goals read is its average (`energy_is_average`).
- **Put in by hand:** the energy with its two couplings; that an energy state turns at the rate of its energy; and, for the pair
  read as two particles, which two waves their levels are. C2 and C3 rest on the same swing as C1.
- **No sheet uses it yet.** Quantum mechanics proves C1 to C3 on Mathlib's reals; its exact model is on the fractions.

No goal, window or score changed.

## Dec 27, 2026: decay at a steady rate, without choice

The chance e^(−Γt) to survive a time t, on the constructive reals and without choice (`RealityCheck/ExponentialDecay.lean`), for
M2. The picture: whatever the clock says, the next stretch of time costs the same factor. Over a short tick it costs the share
Γt, to within its square. That the rate is steady is put in; a theory has to say why.

- **No sheet uses it yet.** Quantum mechanics proves M2 on Mathlib's reals; its exact model is on the fractions, which can't
  hold this curve.
- **The exponential also rises strictly** (`exp_lt_exp`), and e⁻ᵃ is below 1 for a above zero (`exp_neg_lt_one`).

No goal, window or score changed.

## Dec 27, 2026: ΛCDM's heat radiation is choice-free

ΛCDM's sheet now proves Planck's spectrum (K3) a second time, on the constructive reals and without choice (`k3_exact`). The
picture: multiply the photons per mode by e^(ν/T) and there is one more, n·e^(ν/T) = n + 1. The rest follows from the
exponential turning sums into products.

- **A new kit,** `RealityCheck/HeatRadiation.lean`. Put in by hand, as before: Planck's formula itself, and the afterglow as two
  directions, today's measured 2.72548 K and one part in 10⁵ warmer. The proof on Mathlib's reals stays for the sheet's own
  model.

No goal, window or score changed: Planck's formula is written in, so K3 stays partly derived and outside the count.

## Dec 27, 2026: growing twice multiplies, without Mathlib

The exponential on the constructive reals now has its well-known rule, eᵃ⁺ᵇ = eᵃ·eᵇ, in core Lean and without choice
(`ConstructiveReal.exp_add`), and with it eᵃ is above zero, is at least 1 + a for a not below zero, and rises. The picture:
the terms of the two series fill a square, its diagonals are the terms of eᵃ⁺ᵇ, and the corner past them shrinks away.

- **A new kit,** `RealityCheck/SeriesProduct.lean`. The proof is Root Composition's, from its library
  (`Lean_9_2_5_4_4__SeriesProduct.lean`), carried over to these numbers.
- **What it is for:** the goals that still lean on Mathlib's exponential, a decay that falls by the same factor in every
  equal time (M2) and Planck's spectrum (K3).

No goal, window or score changed.

## Dec 27, 2026: the growing universe is worked out without Mathlib

The reasons behind a ripple growing in step with the universe (K5) now rest on core Lean, on the fractions the combined
Standard Model and gravity sheet uses, and without choice. The picture: in a universe of matter alone the size is a
parabola, η², and a small ripple is the same parabola drawn smaller, so its slope and its bend settle both equations.

- **A new kit,** `RealityCheck/MatterEra.lean`: the size solves Friedmann's equation for matter alone, and any ripple in step
  with it solves the growth equation at every time but 0. Both equations are taken as given, as before. ΛCDM's own K5, with the cosmological
  constant in the expansion, is still proved on Mathlib's reals.
- **`RealityCheck/Slope.lean` now also says how much a curve bends** (`Bends`), moved there from `WaveEquation` since two
  kits use it: `WaveEquation.Bends`, `bends_square` and `eq_zero_of_mul` are now `Slope.Bends` and so on.
- **ΛCDM's answer for K1 also points to its proof without choice** (`k1_exact`), beside the one on Mathlib's reals.
- **`RealityCheckCalculus/Waves.lean` is gone:** the core kit `WaveEquation` took its place in the entry below, and no sheet
  cited it. It stays readable in the release v0.2.0. Its `plane_solves_iff` has the same name in the new kit, where the
  statement `SolvesAt` takes the place of the operator `waveOp`; the forms on Mathlib's `deriv` went with the file. Its
  `waveOp_plane`, the wave operator's value (1/c² − 1/v²)·F″ on a plane wave as one formula, is now two halves,
  `bends_in_time` and `bends_along`. `RealityCheckCalculus/Ripples.lean` stays for now; no sheet cites it.

No goal, window or score changed.

## Dec 27, 2026: general relativity's sheet needs no Mathlib

The last of its reasons on Mathlib, that gravitational waves move at the speed in their equation (G6), now rests on core Lean
too, on the sheet's own fractions and without choice. The picture: a shape sliding along at speed v, watched in one place,
bends in time by F″; walked along at one moment, it bends by F″/v². So it solves the wave equation exactly when v² = c².

- **A new kit,** `RealityCheck/WaveEquation.lean`, for any shape that bends somewhere. That the linearized vacuum equations
  are this wave equation is taken as given, as before. `RealityCheck/Slope.lean` gains the slope read along a straight line.
- **CI compiles the sheet on the core layer alone,** so Mathlib can't come back into it unnoticed.
- **`RealityCheckCalculus/Schwarzschild.lean` is gone:** the core kit `RoundMass` took its place in the entry below, and no
  sheet cited it. It stays readable in the release v0.2.0. `RealityCheckCalculus/Waves.lean` stays for now; no sheet cites it.
- **A sheet of your own that imports the old kit** cites `RoundMass` instead: `radialAccel_eq` is `fall`, and `sqrt_f_place`
  is `rate_unique`. The push that holds a body still (`hold_eq`, `hold_newton_limit`), the weak-field bounds
  (`rate_first_order`, `rate_diff`), `rate_zero`, `place_outside` and the forms on Mathlib's `deriv` and square root have no
  new home, since nothing used them.

No goal, window or score changed.

## Dec 27, 2026: free fall and clocks are worked out without Mathlib

General relativity's reasons for G1, G2 and G5 now rest on core Lean alone, on the sheet's own fractions and without choice.
Outside a round mass they come from one curve, f(r) = 1 − r_s/r: half its steepness is how fast things fall, and its height
is a clock's rate squared.

- **Two new kits.** `RealityCheck/Slope.lean` says what a curve's slope at a point is on any numbers a theory brings, and
  `RealityCheck/RoundMass.lean` reads the fall and the clock's rate off the curve. Schwarzschild's metric and the geodesic
  equation are taken as given, as before.
- **Said in squares.** The fall is stated in ṫ² and ṙ², so it covers a body at rest at every radius, though its ṫ is often
  not a fraction. G2 now cites the metric for every mass, not only for the central one.
- **CI checks** that none of these reasons reaches the axiom of choice.
- **Smaller checks.** CI now also refuses a sheet left off the list in `Theories.lean` and an outside example whose pinned
  packages fall behind the main ones, and tests that the audit turns down a stand-in for a whole theory.
- **The old kit** `RealityCheckCalculus/Schwarzschild.lean` stays for now; no sheet cites it.

No goal, window or score changed.

## Dec 27, 2026: a sheet on Mathlib is tested from outside, and the audit checks stand-ins

- **The outside sheet.** [examples/on-mathlib](examples/on-mathlib) is a small theory in a package of its own, proved on
  Mathlib's reals and using no extra layer of Reality Check's. CI sends it through the public workflow on every pull request
  and expects exactly one target met.
- **Stand-ins are checked for every sheet.** A model on real numbers is run through a stand-in Lean can compute with. That
  the two show the same numbers was checked only for this repo's samples; now `#reality_check_audit` checks it, so the
  public workflow does too. A sheet whose stand-in differs from its model, or that puts one in for a whole theory, fails.
  The audit doesn't see a stand-in on a helper function, which the old check refused in `Theories/`. It catches honest
  slips and isn't a guard against someone set on getting round it.
- **The public workflow** takes `publish: false`, for a sheet that is only a test, and hands back how many targets were met.

No goal, window or score changed.

## Dec 27, 2026: PhysLean is no longer a dependency

The layer `RealityCheckPhyslib` restated two PhysLean theorems with credit. No answer sheet used it and no score rested
on it, but it tied every build, and the repo's Lean version, to one more library. It is gone; the credit, with both
theorem names, is in [README.md](README.md#shared-kits). No goal, window or score changed.

- **A sheet that imports `RealityCheckPhyslib`, or passes `layers: physlib`,** cites PhysLean's own theorems instead
  from its own copy of PhysLean: at release v4.36.0,
  `QuantumMechanics.position_commutation_momentum_apply` in `Physlib/QuantumMechanics/Operators/Commutation.lean`, and
  `Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor` in `Physlib/Cosmology/FLRW/DeSitter.lean`. The two
  files stay in the release v0.2.0.
- **The calculus layer is unchanged.**

## Dec 22, 2026: the goals accept real numbers built without choice

A theory can now bring real numbers built without the axiom of choice, and the goals are worded so that such numbers can meet
them. [docs/NUMBERS.md](docs/NUMBERS.md) has the reason, the interface, each goal's wording before and after, and what a
sheet has to change.

- **Same physics.** Each reworded goal is proved to hold exactly when its old wording does, on any ordered field whose order
  can be decided, the fractions and Mathlib's reals included (`RealityCheck/Agreement.lean`). No window moved. Every sample
  theory meets the targets it met before.
- **The goals reworded:** M1, M2, M4, M7, M8, M9, M10, F1, F2, F3, F4, F5, G1, G2, G5, L5, Q1, Q3, Q6, Q7, C1, C2, C3, C4, K1, K3, K5, K6. Three habits went: asking for numbers to be *not
  equal* (now *apart*: one above the other), dividing inside a goal (now multiplied out), and asking for a piece where it
  blows up (the pull at distance zero, the state after an outcome that can't occur).
- **One interface for numbers**, `ConstructiveOrderedField`, in place of an ordered field with 1/0 = 0. Every ordered field
  with a decided order is one without further work.
- **Constructive reals in the library:** `constructiveRealScalars`, with the exponential and roots.
- **Two more targets proved without choice:** K1 on ΛCDM's sheet, on the constructive reals with ΛCDM's own expansion curve,
  and Q9 on quantum mechanics' sheet, on exact fractions, with spin and motion on the same states. Both were met before, with
  choice.
- **What a sheet has to change:** pieces that blow up take a proof as one more argument, and a sheet's own number system
  needs a decided order or its own `ConstructiveOrderedField`.

## Dec 22, 2026: choice-free library, and a second figure on every score

The library now proves everything it needs without the axiom of choice, and every score page says how many of its met
targets are proved without it ([README.md](README.md#proofs-without-choice) has the rule and the reason).

- **No goal asks for anything different**, no window moved, and "met" means what it meant. Every sample theory meets
  what it met before.
- **The same goals, written so that Lean's compiler doesn't bring choice in.** `Statement` looked at two pieces at
  once for thirteen targets (M1, F1, G5, G6, L1 to L5, L7, Q9, T3 and K6); it now looks at one and then the other. The
  table of windows lists the targets that have none instead of using a catch-all. Both say what they said.
- **The default numbers are the library's own fractions** (`fractionScalars`), not core Lean's `Rat`, whose built-in
  proofs use choice. They are the same numbers.
- **The kits are stated over any ordered field**, not only over `Rat`.
- **What a sheet may need to change.** A model that left `sc` out and used `Rat` for its pieces adds
  `sc := ratScalars` and runs as before, with no target choice-free, or writes `Fraction` for `Rat`. A sheet that builds
  on the kits' own types now says over which numbers (`LC Rat`, `Cx Rat`, `Light.Pulse Rat`), may have to give a bare
  numeral its type (`(1 : Rat)`), and finds the arithmetic helpers that sat inside some kits (`sq_nn`, `cancel`) under
  `OrderedField` instead. A sheet with its own number system and pieces needs no change.
- **New on a sheet:** `logic := .constructive` asks the audit to turn down any use of choice; `exactModel`,
  `exactMet` and `exactDerived` hand over the exact part of a model that lives on the reals.
- **New on a score page:** the second figure, a mark on each met target, and the same fields in the results file.

## Dec 18, 2026: fourteen more observations, and the rule for what goes in

After a review of the list, the owner set two aims: cover as much of the natural world as possible, leaning toward too
much data rather than too little, and leave no assumption hidden. So a strong observation read through another theory now goes in,
and the target names that theory in its `via` line; [docs/CURATION.md](docs/CURATION.md) has the rule and re-weighs
everything it had left out. Each new target is a derived-number goal with a measured window (±2σ rounded outward, or
the stated tolerance or hull the target names), was read in the source named on it, and has its history row in
[docs/PREDICTIONS.md](docs/PREDICTIONS.md). No existing goal changed.

- **Matter:** M28 (graphene's breaking strength, provisional), M29 (water's critical point).
- **Quantum:** Q20 (the Josephson voltage is the same in every junction, provisional), Q21 (Franck and Hertz,
  provisional), Q22 (Davisson and Germer, provisional).
- **Gravity:** G26 (the Trojans' 60° points, provisional), G27 (the Sun's Nordtvedt η from MESSENGER, provisional),
  G28 (no drift in G, from MESSENGER, provisional), G29 (the double pulsar's shrinking orbit), G30 and G31
  (GW150914's chirp mass and radiated energy), G32 (the Bullet Cluster, provisional).
- **Cosmos:** K9 (α unchanged in JWST galaxies at redshift 2.5 to 9.5), K10 (DESI's D_M/D_H at redshift 0.934).

Cleanups with it:

- docs/CURATION.md: M25 is called stiffness, not strength (M28 is the strength target); the Trojans' equivalence
  principle use is weighed against G15's far tighter limit; K8 is noted as already using JWST data; the flyby anomaly
  is described as not reproducible, with the passes that showed none.
- The history page's "Other" theory group now names Newton's mechanics, which G26 belongs to.
- `scripts/predictions.py`: the source list's closing brace sat on the last entry's line, which led a patch to add
  sources to the wrong dictionary; it now has a line of its own.
- [docs/REGIMES.md](docs/REGIMES.md)'s list of results looked at and not added no longer lists the Bullet Cluster,
  GW150914 or the double pulsar, which are targets now, and its acoustic-peak row points to K10.

## Dec 17, 2026: thirty-nine observations added

The aim: any strong observation that physicists actually use to check their theories belongs on the list. The owner
approved each one. Each new target is a derived-number goal
with a measured window (±2σ, rounded outward); [docs/CURATION.md](docs/CURATION.md) says what each lets a theory prove
and lists what was left out. No existing goal changed, so every sample theory meets what it met before; only the
number of targets grew.

- **Matter and chemistry:** M13 (three light neutrinos), M15 (neutron lifetime), M16 (nickel-62 binds hardest), M17
  (gold foil), M18 (Moseley), M19 (the periods), M20 (Gay-Lussac's volumes), M21 (helium's ionization energy), M22
  (the hydrogen molecule's bond), M23 (water's triple point), M24 (silicon's lattice), M25 (silicon's bulk modulus),
  M26 (silicon's cohesive energy), M27 (one gas constant).
- **Forces:** F7 (no neutron dipole), F8 (no electron dipole), F9 (Casimir).
- **Gravity:** G12 (Gravity Probe B's geodetic turn), G15 (the Earth and Moon fall alike), G16 (the same for a neutron
  star), G17 and G18 (S2's precession and redshift), G19 (M87's ring), G20 (no surface on Sgr A*), G21 (no extra
  tide), G22 to G24 (GW250114's ringdown: cycle count, tone, fading time), G25 (one curve for disc galaxies).
- **Light:** L8 (light's speed the same every way). **Quantum:** Q13 (photoelectric), Q14 (Compton), Q15
  (Stern–Gerlach), Q16 (one photon goes one way), Q17 (Lamb shift), Q18 (hydrogen 1S–2S), Q19 (quantum Hall in every
  material). **Heat:** T6 (Stefan–Boltzmann). **Cosmos:** K8 (the local expansion rate).

Cleanups with it:

- `RealityCheck/Ids.lean` (new): a target id is written in four places (the id list, the target, its goal and its
  window); three theorems now fail the build if one is left behind or a window differs.
- The README and [docs/DOMAINS.md](docs/DOMAINS.md) no longer copy counts or score tables that go stale; they link to
  the generated pages.
- `scripts/predictions.py` reads the target list itself, so the history page lists the targets still without a
  history instead of a hand-kept list. The proposals sections of TARGETS.md and REGIMES.md were updated to match.
- Later the same day every new target got its history in [docs/PREDICTIONS.md](docs/PREDICTIONS.md), each row
  written from a source that was read. The page's measured-first, mixed and still-unconfirmed lists are now worked out
  from the rows, and `predictions.py --check` fails if the list of what explains each measured-first result names a
  different set of targets than the rows do.
- **M18.** Its statement said Moseley's steps left three gaps; they left four, at 43, 61, 72 and 75 (hafnium, 72,
  was found in 1923). The text is corrected; the goal itself is unchanged.

## Dec 17, 2026: nine goals ask only for what was measured

Some goals were still phrased in one theory's terms, and the owner decided to reword them. Each goal below
now asks only for what the experiments measured; what it used to ask for beyond that moved to the theory column of
docs/PREDICTIONS.md. Every sample theory that met one of these goals still meets it, so no score changes.

- **Q9.** No longer asks for the canonical rule x p − p x = iħ. The spreads are still worked out from the theory's
  own position and momentum, and must still multiply to at least ħ/2 in every unit state.
- **L2.** No longer fixes the interval as distance² − c²·time², or asks that boosts keep it and change a time. It
  asks that light's path stays light's path after any boost below light, which is what Michelson and Morley's kind
  of experiment measures; the clauses on undoing boosts and on allowed histories stay.
- **L3.** No longer asks for the interval −a₀² + a₁² + a₂² + a₃², or that boosts keep it and change times. Three
  directions of distance, one of time, and boosts that don't commute stay.
- **G6.** No longer asks for exactly two modes turning by twice the angle (spin 2). It asks that the waves are
  neither purely scalar (some turn changes some mode) nor purely vector (some mode isn't reversed by a half
  turn), which is what the detectors measured.
- **Q5.** No longer asks that the CHSH sum never pass 2√2 at any settings (Tsirelson's bound, quantum theory's
  cap). The floor of 2.8266 at some settings, and no signal, stay.
- **M10.** No longer asks for quark kinds with charges in thirds. It asks that every kind found alone carries a
  whole number of some free charged kind's charge, as the searches measure.
- **F2.** No longer asks for the V − A form (antikinds with the strengths exchanged, no kind feeling both
  handednesses). It asks that some massive kind feels the charged weak force differently by handedness.
- **F4.** No longer asks which kinds are force carriers. It asks for the photon's spin 1 and two massive spin-1
  kinds, a charged one and a heavier neutral one.
- **G7.** The number is now the bright ring's diameter, 51.8 ± 2.3 µas from geometric model fits (window 47 to
  57 µas), not the shadow read from it through general-relativistic simulations (48.7 ± 7.0 µas, window 34 to
  63). Its source label is now raw. No sample theory met G7 before or after.
- **G4 unchanged.** The 43″ per century is a residual that only exists inside the ephemeris fit, after the other
  planets' pulls are subtracted; the total turn, 575.31″ per century, is the measured number, but no sample
  theory can work out the planets' share yet. G4 stays labelled as inferred, with its raw data named.

- RealityCheck/Goals.lean: the nine goals, and `L2_light_of_interval`, a helper for sheets whose interval is
  distance² − c²·time²; the sample sheets, the Cheater and the empty-model check follow.

## Dec 17, 2026: targets state observations only

Targets should state observations only. The observed and measured columns of 25 targets
said what a theory predicts, or compared the measurement with one. They now say only what was seen and measured,
with the same values, uncertainties and sources. No goal, window, range, form or source label changed, so no score
changes.

- Restated as observations: M2, M10, F1, F2, F4, F6, G2, G3, G4, G6, G7, G9, G10, G11, G13, G14, L5, Q7, Q9, Q10,
  Q12, T5, K4, K5, K7.
- The comparisons that came out (Newton's and Einstein's values, quantum theory's 6, the V − A shape, 3R, the
  1 + z scaling and others) moved to the theory column of docs/PREDICTIONS.md, which is not scored.
- A few goals are still phrased in a theory's own terms (for example Q9's x p − p x = iħ and L2's interval form).
  Rewording a goal can change which sample theories pass, so those wait for the owner's decision.
- New: CONTRIBUTING.md, with the rule and an example.

## Dec 8, 2026: weak goals marked, and a written-in answer no longer counts

Two outside reviews of Reality Check, read the same day, found that many goals pass if the known answer is typed
into a piece only that goal reads, so "Derived" overstated those passes. They were taken as
findings to fix. No goal's statement changes except M1's (below); what changes
is how a proof of a weak goal is counted.

- **Weak targets.** 19 targets carry a `weak` note saying how the answer can be written in: M1, M2, M5, F1, F3, F5,
  G1, G2, G5, L7, Q5, Q7, Q10, T3, K1, K2, K3, K5 and K6 (the review's 18, and F5, already on the audit's weak list).
- **Built, or written in.** On a weak target or a derived number (`Target.writable`), a proof counts as Derived only
  when the answer says where its pieces are built from the theory's own starting points (`Answer.built`). Without it
  the target shows as "met in Lean, pieces written in", labelled Partly derived (Adapted for a number), and doesn't
  count. Lean can't check the sentence; the score page prints it. The labels themselves are unchanged, and only
  Derived counts.
- **A lookup table in CI.** [examples/Cheater.lean](examples/Cheater.lean) hands over the answers as tables with no
  physics behind them and meets nine goals in Lean (G1, L7, T3, Q5, Q7, Q10, F3, K5, K6). CI checks that every goal it
  meets is marked weak, and that it scores 0.
- **M1.** Every kind's survival chance must start at 1. A survival of 0 at time 0 used to pass. The Standard Model
  sheet now hands over 1 at time 0 and 0 after it for decaying kinds (lifetimes aren't modelled there).
- **Sample scores dropped.** Each sample sheet's answers on weak targets and derived numbers were read against their
  own notes, and a `built` sentence was added only where the note says the piece is worked out in Lean from the
  theory's starting points. Answers whose notes say the piece is written in (the force laws in F1, fitted couplings,
  formulas typed in for numbers) were left without one, so they no longer count.

- RealityCheck/Basic.lean: `Target.weak`, `Target.writable`, `Answer.built`; the label texts.
- RealityCheck/Run.lean: the count (`writtenIn`, `goalMet`) and the JSON fields `goalMet`, `piecesWrittenIn`, `weak`,
  `writable` and `built`.
- RealityCheck/Targets.lean and TARGETS.md: the weak notes and M1's words; RealityCheck/Goals.lean: M1.
- examples/Cheater.lean (new), examples/DerivedNumber.lean and examples/Degenerate.lean; the CI checks for both.
- Theories/: `built` sentences; Theories/StandardModel.lean: survival and the M1 proof.
- README.md, docs/TARGET-AUDIT.md, scripts/report.py, scripts/theory_pages.py and scripts/targets_md.py: the rule
  in words.

## Dec 7, 2026: Q9's spreads are worked out from position and momentum

Asked whether to tighten the uncertainty target so a theory has to work its spreads out from the wave, instead of
handing over spreads chosen to fit, the owner chose to tighten it. Until now a theory gave two numbers per state,
`spreadX` and `spreadP`, tied to nothing, so any pair written to fit passed. Those two fields are gone. A theory now
gives position and momentum acting on its states (`xOp`, `pOp`), and the goal asks that both be symmetric, that
they obey the canonical rule x p − p x = i h with |h|² = ħ², that position alone can be made as sharp as you like,
and that in every unit state ħ⁴ ≤ 16 σₓ⁴ σₚ⁴, where each σ⁴ is worked out from the state: with w = op s − ⟨s|op s⟩ s,
σ⁴ = |⟨w|w⟩|² (fourth powers keep square roots out of a theory's numbers). The quantum sheet still meets Q9: its
position multiplies by x and its momentum is −iħ d/dx, and Lean proves both symmetric (momentum by integration by
parts), the canonical rule, and that the worked-out spreads are the ones its bound was already proved for. No other
sheet claimed Q9, so no other score moves. Q9 leaves the weak list. The canonical rule can't hold on finitely many
states, so a theory meets Q9 only with infinitely many: the continuum note on the quantum sheet still stands.

- RealityCheck/Model.lean: `spreadX` and `spreadP` replaced by `xOp` and `pOp` (identity if left out, which fails
  the canonical rule).
- RealityCheck/Goals.lean: the Q9 goal rewritten, with `spread4` working each spread out from the state.
- RealityCheck/Targets.lean and TARGETS.md: the goal in words.
- RealityCheckCalculus/Uncertainty.lean: position and momentum on waves and what Q9 needs of them (`ip_xOp`,
  `ip_pOp`, `cparts`, `canonical`, `ip_xOp_self`, `ip_pOp_self`, `xOp_center`, `pOp_center`).
- RealityCheckCalculus/Lift.lean, examples/Degenerate.lean and every sheet that built a quantum kit: the two old
  fields removed.
- Theories/QuantumMechanics.lean: the Q9 proof and note; README.md and docs/TARGET-AUDIT.md: the weak list.

## Dec 7, 2026: Q7's window tightened to 2 parts in a million

The owner chose to tighten hydrogen's window once the quantum sheet was done with
it. The sheet now meets Q7 on the reals, so the window moved from 1 part in 10⁴ to 2 parts in 10⁶, the rule's
figure from the confirmed 1S–3S line (Grinin et al., Science 370, 1061, 2020) with Parthey et al.'s 1S–2S: the
measured ratio sits 1.31 parts in 10⁶ above the series' 32/27. Q7 is no longer provisional, which leaves seven.
The exact series still lands inside, so every sheet that met Q7 still meets it.

- RealityCheck/Goals.lean: the Q7 goal's tolerance and its doc line.
- RealityCheck/Hydrogen.lean (`level_ratio`) and RealityCheckCalculus/Lift.lean (`q7_toReals`): the same figure.
- RealityCheck/Targets.lean and TARGETS.md: the window, the 1S–3S source and the reason; the provisional note removed.
- README.md and docs/TARGET-AUDIT.md: the provisional list.

## Dec 7, 2026: the provisional targets taken back to their sources; G7 gets a goal

The owner asked for the targets still marked provisional to be checked against their original sources, starting
with G7. Each source was opened itself (the journal page, the arXiv paper or the official data page) and the number
read off it. A window is the published value ± 2 standard deviations, rounded outward, or the published bound.

| Id | Source checked | Window before | Window now | Still provisional? |
|---|---|---|---|---|
| G7 | Event Horizon Telescope 2022, Paper I (Astrophys. J. Lett. 930, L12): shadow 48.7 ± 7.0 µas; Paper VI (L17): δ and the θ_g priors; GRAVITY Collaboration, Astron. Astrophys. 657, L12 (2022): M = (4.297 ± 0.012) × 10⁶ solar masses, R₀ = 8277 ± 9 pc, systematics about 0.04 × 10⁶ and 30 pc | none (no goal) | **34 to 63 µas**, a derived number | no |
| G4 | Park et al., Astron. J. 153, 121 (2017), Table 3: the relativistic term of Mercury's perihelion turn, 42.9799 ± 0.0009″ per century, from ranging to MESSENGER | 4290 to 4306 (0.01″ per century, an inherited round figure) | **4297 to 4299** | no |
| Q12 | Deaver and Fairbank, Phys. Rev. Lett. 7, 43 (1961), read in full: hc/2e ± 20% "considering all sources of error", and 11% or 17% more if the copper correction fails | 1240 to 2895 | unchanged: the ± 20% with the further 17%, rounded outward to ± 40% | no |
| Q7 | Grinin et al., Science 370, 1061 (2020): 1S–3S = 2 922 743 278 665.79 (72) kHz; Parthey et al. 2011 (arXiv:1107.3101): 1S–2S = 2 466 061 413 187 035 (10) Hz | 1 part in 10⁴ | unchanged | yes: the ratio sits 1.31 × 10⁻⁶ above 32/27, so the rule gives 2 parts in 10⁶; left until the quantum sheet, being reworked in another branch, can be checked against it |
| F1 | Williams, Faller and Hill, Phys. Rev. Lett. 26, 721 (1971): q = (2.7 ± 3.1) × 10⁻¹⁶; Rosa and Dorsey, Bull. Bur. Stand. 3, 433 (1907): 2.9971 × 10¹⁰ cm/s, "within 1 part in 10,000, barring any uncertainty in the value of the international ohm" | 3 × 10⁻¹⁵; 10⁻⁴ | unchanged | yes, for the 10⁻⁴ only. The 3 × 10⁻¹⁵ is confirmed. **Rosa and Dorsey's value is 2.7 parts in 10⁴ below today's c**, more than the 1 part in 10⁴ they claim, so the 10⁻⁴ waits on a corrected figure |
| M2 | Norman et al., the Berkeley preprint LBL-24562 of Phys. Rev. Lett. 60, 2246 (1988): Table II bounds of 0.0068 to 0.035 over 0.3 to 45 half-lives | 1/20 | unchanged | yes: looser than every bound, as the note said, but the scan loses Eq. 2 and the published letter was not opened |
| G2 | Lee et al., Phys. Rev. Lett. 124, 101101 (2020), abstract: a Yukawa force as strong as gravity excluded for ranges above 38.6 µm (95%), from 52 µm to 3 mm | 1 part in 100 | unchanged | yes: the bounds over the whole band (Adelberger et al. 2003) not opened. The measured text no longer says "no departure from 1/r² down to 52 µm", which claimed more than the paper does |
| L1 | Michelson and Morley, Am. J. Sci. 31, 377 (1886), found (Wikisource and the Zenodo scan) | not in the goal | unchanged | yes: the final drag figure could not be read in the copies reached |
| T5 | NIST Chemistry WebBook (diamond, Cp near 298 K: 6.081 to 6.61 J/(mol·K), no uncertainties); DeSorbo, J. Chem. Phys. 21, 876 (1953), abstract only | 5900 to 6700 mJ/(mol·K) | unchanged | yes: the papers' own uncertainties not opened |
| K3 | not re-opened in this pass (the check is against the Planck map itself) | 1 part in 10³ | unchanged | yes |
| K5 | not re-opened in this pass | 10% | unchanged | yes |

What changed in Lean: G7's goal is now `NumGoal .G7` with the range 34 to 63 µas (Goals.lean), so a theory can
meet it by deriving 6√3·GM/(c²D), or its own formula, from declared inputs. The mass and distance are inputs; the
shadow and the ring are its own measurement and can't be. General relativity's value with GRAVITY's mass and
distance is about 53 µas, inside the window; no sheet works it out in Lean yet, so no score moved. G4's range
narrowed to 4297 to 4299: general relativity's formula gives 4298.07 from its declared inputs, so its proof
needed only the new range written in (Theories/GeneralRelativity.lean), and so did the scorer check in
examples/DerivedNumber.lean. examples/Degenerate.lean no longer lists G7 among the goals that don't exist.

The provisional count went from eleven to eight. Ids did not change.

## Dec 7, 2026: a sheet may hand over more than one conservation model (C1 to C3)

The goals did not change. A model may now list more conservation models besides
its main one (`moreConserved`), and each of C1 to C3 is met if any one of them meets it; each must still meet the
whole goal on its own. The reason: quantum spins carry no momentum, so one model could not show all three. The
fairness check still holds: a model with none meets none. No sample theory's score changed except quantum
mechanics, which now also meets C2 and C3 (outside its declared domain).

## Dec 6, 2026: six loose goals tightened (C1 to C3, T4, M1, M10)

The owner chose to tighten the targets that a thin model could pass. The measured results and
their windows did not change; only what a model has to show did.

- **C1 to C3 (energy, momentum, angular momentum).** A model now hands over two parts as things, each with its own
  state and its own motion when alone, not two regions of space. The goal asks that each part moves as if alone
  until they meet, that a part alone keeps its share, that the total is kept while one part's share changes, and,
  for energy, that what is held between the parts is zero before and after. Before, any split of a kept total into
  two pieces passed, so the halves of space around two crossing pulses did.
- **T4 (no information lost).** An echo: an ordered start (every listed state in one coarse cell) spreads among
  cells, and the step can still be undone exactly. Before, any invertible step that moved one state passed.
- **M1 (ordinary matter lasts).** Adds that every kind with a decay is at some time less than certain to survive,
  so "nothing ever decays" no longer passes.
- **M10 (quarks never alone).** Asks only for what is seen: free charges are whole multiples of a unit, quarks
  exist and are never free, and some quark's charge is not a whole multiple. Before, it asked that every free kind
  be "colourless" and no quark be, the theory's own word, which a model could meet by labels alone, and it never
  asked that free charges be whole multiples.

What it did to the scores: none of the sample theories' in-domain scores moved. Newton and special relativity now
meet C1 to C3 with a real collision; Maxwell's two conservation passes, which used the halves of space as parts,
became "Not yet in Lean" (outside his domain); the toy example passes T4 with a two-bit echo.

## Dec 6, 2026: seven targets added for the gaps, and the list is 69

The regime grid and its review showed gaps, so measured results were added
for them before any other work. The standing rule held: a target is an experimental result.

The rule used to choose: keep the list one idea, not a catalog. A result was added if it fills an empty or thin
regime, or is a major experimental fact no target covered. Near-duplicates of existing targets were skipped.

Met still needs a typed Lean proof, and the audit still allows only propext, Classical.choice and Quot.sound. No
existing target's wording, goal or window changed.

### The seven

Every one is a derived number: the theory works the number out from measured inputs it declares, and the target's
own measurement is barred as an input. Every number below was read in the source named. A window is the value ±
two standard deviations (statistical and systematic added in quadrature), rounded outward, unless the row says
otherwise.

| Id | Section | Domains | Regime cell | What it asks | Window | Source read |
|---|---|---|---|---|---|---|
| G13 | Gravity | gravity; quantum and atomic | ħ G | Earth's gravity shifts the phase of a neutron's wave: the phase for a silicon interferometer of given wavelength (1.8796 Å) and area (30.26 cm²). | 22125 to 22398, in units of 0.01 rad: the hull of two analyses of the same runs, 223.38 ± 0.30 and 221.85 ± 0.30 rad, each ± 2σ. The formula 2π·λ·m²·g·A/h² gives 223.80 | Littrell, Allman and Werner, Phys. Rev. A 56, 1767 (1997), read in the table of Abele and Leeb, New J. Phys. 14, 055010 (2012); the paper's own abstract was read too |
| G14 | Gravity | gravity; quantum and atomic | ħ G | A neutron above a mirror in Earth's gravity has discrete states: the height of the lowest one. | 83 to 161, in units of 0.1 µm: 12.2 ± 1.8 (systematic) ± 0.7 (statistical) µm. Quantum mechanics gives 13.7 | Nesvizhevsky et al., Eur. Phys. J. C 40, 479 (2005), section 3.3 |
| M14 | Matter and particles | particles and nuclei | c ħ | Neutrinos change kind in flight: the share of the Sun's boron-8 neutrinos that arrive as electron neutrinos. | 262 to 415, in units of 10⁻³: SNO's charged-current flux over its neutral-current flux, 0.340 ± 0.023 +0.029/−0.031 | SNO Collaboration, Phys. Rev. C 72, 055502 (2005) |
| F6 | Forces | particles and nuclei | c ħ | The weak force tells matter from antimatter: the size of the symmetry-breaking mixing of the neutral kaons, \|ε\|. | 2206 to 2250, in units of 10⁻⁶: (2.228 ± 0.011) × 10⁻³ | Particle Data Group 2024, review of CP violation in K_L decays |
| Q12 | Quantum behaviour | quantum and atomic | ħ, many | Magnetic flux through a superconducting ring comes in steps of h/2e. | 1240 to 2895, in units of 10⁻¹⁸ Wb: h/2e ± 40%. Provisional in its width | Deaver and Fairbank, Phys. Rev. Lett. 7, 43 (1961) |
| T5 | Time, heat and information | heat and information; quantum and atomic | many, ħ | A solid's heat capacity falls below the classical value: diamond's at 298 K. | 5900 to 6700 mJ/(mol·K), against the classical 24,940. Provisional in its width | DeSorbo (1953) and Victor (1962), as listed in the NIST Chemistry WebBook |
| K7 | The universe as a whole | cosmology | cosmos | The afterglow was hotter in the past: its temperature at redshift 0.89. | 4880 to 5280 mK: 5.08 ± 0.10 K. Inferred through a model of how the molecules are excited, and marked so | Muller et al., Astron. Astrophys. 551, A109 (2013) |

Each has a history row in [docs/PREDICTIONS.md](docs/PREDICTIONS.md) and a cell in
[docs/REGIMES.md](docs/REGIMES.md). G13, G14 and K7 were predicted first, F6 and T5 were measured first, and M14
and Q12 are mixed. Dates that were not checked against a source are marked unconfirmed there.

Choices made in writing them, each open to correction:

- **The ids skip M13 and G12.** Those two are still proposed, so their ids stay held for them.
- **No new domain.** Quantum matter in bulk has no box on the regime grid and no domain. Q12 and T5 fit the
  existing tags (quantum; heat and quantum), and each sits in two regime cells, ħ and many. A new domain needs the
  owner's yes ([docs/DOMAINS.md](docs/DOMAINS.md), rule 4), so none was added and the count of domains is still
  seven.
- **G13 and G14 carry the gravity tag and the quantum tag.** They are gravity measurements made on a quantum wave.
  So every sheet that declares either domain is graded on them, Newton's and general relativity's included.
  Newton's answers there are ruled out (a particle has no phase, and a bouncing ball can have any height), which
  raises his ruled-out count from 14 to 16.
- **G13's window is wide on purpose.** The two published analyses of the best runs differ by more than their
  errors, and both sit below the formula, one by 0.2% and one by 0.9%. The shortfall is known and not explained.
  The window covers both analyses and says so; it does not pick one.
- **G14 uses the first state only.** The second state's height (21.6 ± 2.2 ± 0.7 µm against 24.0) is in the
  measured text and not in the goal.
- **M14 is a raw ratio, not a mixing angle.** The angle is inferred through a model of the Sun; the ratio of two
  measured fluxes is not. The angle fitted from the Sun's neutrinos is barred as an input.
- **F6 is the modern number for the 1964 discovery.** The first measurement's own number was not opened.
- **Q12's window is loose.** The paper says ± 20% and not what kind of error that is, so it is taken as one standard
  deviation and doubled. That still shuts out the step h/e that London had predicted. Later, far tighter
  measurements were not opened.
- **T5's window is a spread, not an uncertainty.** It is the range of the samples the NIST WebBook lists between
  295 and 300 K (6.08 to 6.61 J/(mol·K)), rounded outward. The original papers were not opened.
- **K7 gives the redshift as data, 0.89, as the paper rounds it.**

### What was not added, and why

All of these stay proposed, with the reason beside each, in
[docs/REGIMES.md](docs/REGIMES.md#still-proposed-with-the-reason-each-was-not-added):

- **No measured number could be verified, so no honest window:** Bertozzi's electrons (the speed against the
  energy; the paper's table was not found), Gundlach's test of F = ma (the abstract gives no tolerance),
  the Aharonov–Bohm effect (no number in the abstract). Bertozzi's is first in line once the paper is opened.
- **The quantum part is not what is measured:** atom gravimeters and the rubidium-85 against rubidium-87 fall. The
  number read holds no ħ.
- **Near-duplicates:** Overstreet 2022 (G13's question), Jenke 2011 (G14's), clocks at 33 cm and at 1 mm and
  Pound and Rebka (G5), GW150914 (G6), the star S2 (G7), the double pulsar (G10), Joule's paddle wheel (C1), the
  acoustic peaks (the raw data behind K6 and M12), the Bullet cluster (G9's question), photon antibunching (M6, M7,
  Q3).
- **A full cell, or pieces no kit has:** the Casimir force, the quantum Hall effect, the lambda-point exponent of
  helium, Perrin's grains.
- So the c G cell, the c cell and the everyday cell gained nothing. The c G and c cells were not thin. The
  everyday cell still holds one target.

### How each sample theory answers the seven

Only one answer is a Lean proof. **ΛCDM meets K7**: its sheet declares today's temperature and the redshift as
inputs, writes T₀·(1 + z), and proves in Lean that the value, 5.151 K, lies in the window. The formula is the
model's own result for light in an expanding universe, written in and not derived in Lean. It is one
multiplication, so this is a thin pass, and README.md's list of weak goals says so.

Nothing else was proved, on purpose:

- **Quantum mechanics** answers G13, G14, Q12 and T5 as true but not yet in Lean. G13 needs a checked value of g at
  the reactor, G14 a cube root and a zero of the Airy function, T5 an integral. Q12's value is one line of
  arithmetic from two defined constants, but the 2 in h/2e rests on the pairing theory of superconductors, which
  the sheet's two-level model does not hold, so it is not claimed.
- **The Standard Model** answers M14 and F6 as inputs: it holds neutrino mixing (once neutrino masses are added)
  and the matter-antimatter difference, and predicts the size of neither.
- **Newton** is ruled out on G13 and G14. **General relativity** says nothing on them: it has no quanta.

### What moved in the scores

| Theory | Before | After |
|---|---|---|
| Newton | 2 of 22, ruled out 14 | 2 of 24, ruled out 16 |
| Maxwell | 0 of 5 | 0 of 5 |
| Special relativity | 4 of 14 | 4 of 14 |
| Bohr's atom | 0 of 16 | 0 of 20 |
| General relativity | 2 of 22 | 2 of 24 |
| Quantum mechanics | 7 of 16, not yet in Lean 5 | 7 of 20, not yet in Lean 9 |
| The Standard Model | 0 of 43, not yet in Lean 30, inputs 4 | 0 of 49, not yet in Lean 32, inputs 6 |
| ΛCDM | 0 of 9, inputs 3 | 1 of 10, inputs 5 (two are the declared inputs for K7) |
| Standard Model + general relativity | 0 of 62, not yet in Lean 42, inputs 5 | 0 of 69, not yet in Lean 47, inputs 7 |
| String theory | 0 of 62, not yet in Lean 34 | 0 of 69, not yet in Lean 38 |
| Loop quantum gravity | 0 of 62 | 0 of 69 |

### The regime grid after this

Of the ten boxes: five have targets some sample theory has met in Lean (c, c G, ħ, c ħ, and now the cosmic box
through K7), four have measured checks that no sheet has met (the everyday cell, slow gravity, ħ G, heat), one
holds only consistency requirements (c ħ G), and none is empty. Counts of measured checks: none 1, c 6, G 4, c G 8,
ħ 17, c ħ 22, ħ G 2, c ħ G 0, many 5, cosmos 9.

### Where each change is

- `RealityCheck/Targets.lean`, `Goals.lean` (ids, names, windows, statements) and `Derive.lean` (the id list).
- Every sheet in `Theories/` answers the seven; `Theories/LambdaCDM.lean` holds the one proof.
- `scripts/regimes.py` (placements, the gaps text, the list of what was not added), `scripts/predictions.py`
  (history rows and sources), `scripts/targets_md.py` (one note) and `scripts/theory_pages.py` (one sentence).
  TARGETS.md, docs/REGIMES.md, docs/PREDICTIONS.md, their pictures and theory-pages/ are written by those scripts.
- README.md, docs/DOMAINS.md and docs/TARGET-AUDIT.md: the counts, the score table, the weak and provisional lists.
- The statement goals did not change, so `examples/Degenerate.lean` still covers all 44 of them.

## Dec 5, 2026: the checks on a regime grid

The checks are now mapped onto a grid of regimes, so that the gaps show. Special relativity is a
theory and not a domain.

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

The owner approved the six proposals the audit recommended. They are counted targets now, with ids G10,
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

A theory should not be marked down for what it never claimed: most theories cover their own ground, and don't always
agree where they meet. The standing rule is that the targets are mostly experimental results.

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

Which results did a theory predict before they were measured, and which theory? [docs/PREDICTIONS.md](docs/PREDICTIONS.md) is that record: one row for each of
the 56 counted targets and each of the 8 proposals, with the theory and year, the first measurement and year, and the
sources read. Of the counted targets, 22 were predicted first, 22 were measured first and 12 are mixed. A timeline
figure, docs/predictions-timeline.svg, sits at the top of the page. Both files are written by `scripts/predictions.py`.
Dates that could not be checked against a source are marked unconfirmed. Documentation only: no target's wording,
goal, score or Lean file changed.

## Dec 5, 2026: proposed L7 reworded as a measurement

A formula is not an experimental result; the 2005 study's measurement is.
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
