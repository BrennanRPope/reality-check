# Domains: grading a theory on what it claims to cover

Added Dec 5, 2026. The owner's reason, in his words: "these theories aren't claiming to cover everything on their
own"; "they're claiming to cover what they cover, but then they don't agree with each other in certain areas."

So a theory is graded on the targets in the domains it claims, the places where theories meet get their own
tier, and a theory that claims to unify everything is graded on all of it.

Adding domains changed no target: no wording, window or goal moved. This page is about grouping and scoring only.
The counts below include the six targets added later on Dec 5, 2026 (G10, G11, L7, Q10, Q11, N6) and the seven
added on Dec 6, 2026 (M14, F6, G13, G14, Q12, T5, K7), each tagged by the same rule.

## The domains

Seven domains, defined in Lean as `Domain` ([RealityCheck/Basic.lean](../RealityCheck/Basic.lean)). Every target
carries one or more of them, written on the target in [RealityCheck/Targets.lean](../RealityCheck/Targets.lean)
and shown as a column in [TARGETS.md](../TARGETS.md).

| Domain | In Lean | Targets | What belongs in it |
|---|---|---|---|
| Gravity | `.gravity` | 14 | how masses attract, fall and bend light and time: G1 to G11, the two neutron results in Earth's gravity (G13, G14), and the strength of gravity (N4) |
| Light and electromagnetism | `.light` | 5 | electric and magnetic forces, light as their wave, electric charge, the spectrum of heat radiation, the strength of the electric force: F1, L1, C4, K3, N1 |
| Quantum and atomic | `.quantum` | 20 | chance, interference, entanglement, contextuality, spin, identical particles, atoms, and quantum matter in bulk: Q1 to Q10, Q12, M2, M5, M6, M7, M11, G13, G14, T4, T5, N1 |
| Particles and nuclei | `.particles` | 25 | which particles exist, their charges and masses, how they decay and change kind, and the weak and strong forces: M1 to M12, M14, F2 to F6, L7, Q8, Q11, C4, N2, N3, N4, N6 |
| Heat and information | `.thermal` | 5 | entropy, the cost of erasing, whether information is kept, heat radiation, heat capacity: T2, T3, T4, T5, K3 |
| Cosmology | `.cosmology` | 10 | the universe as a whole: K1 to K7, the matter excess (M12), galaxy rotation (G9), dark energy (N5) |
| Spacetime and motion | `.motion` | 10 | moving frames, the speed limit, what motion conserves, whether motion can be undone: L1 to L5, L7, C1, C2, C3, T4 |

The counts add up to more than 69 because 18 targets sit in more than one domain. TARGETS.md has the same table,
written from the Lean file, so it can't drift.

## The rule for choosing a target's domains

1. **Tag by what was measured and what the statement is about, not by which theory explains it.** A target gets a
   domain when the experiment behind it is an experiment of that field, or when the statement is about that
   field's subject. Light bending past the Sun (G3) is a gravity measurement, so it is tagged gravity and not
   light, though light is what bends.
2. **If a target really belongs to two domains, tag it with both.** The electron's magnetic moment (Q8) is a
   single trapped electron (quantum and atomic) and a test of particle theory (particles and nuclei). The
   afterglow of the big bang (K3) is the sky as a whole (cosmology), a blackbody (heat and information) and a
   spectrum of light (light and electromagnetism). Information being kept (T4) is about heat and information,
   was measured in quantum systems, and is a statement about whether motion can be undone. Mass lost against
   energy given off (L7) is a statement about mass, energy and c (spacetime and motion), measured on nuclei
   (particles and nuclei). The muon's magnetic anomaly (Q11) is listed with the quantum targets beside the
   electron's (Q8), but it is a storage-ring measurement of a particle and not of an atom or a single trapped
   system, so it is tagged particles and nuclei only. The two neutron results in Earth's gravity (G13, G14) are
   gravity measurements made on a quantum wave, so they carry both tags, and every sheet that declares either is
   graded on them: Newton's and general relativity's as well as the quantum ones. Diamond's heat capacity (T5) is
   a heat measurement whose result needs quanta. The flux step in a superconductor (Q12) is tagged quantum only:
   it is matter in bulk, but nothing in it is about heat. No domain was added for quantum matter in bulk; a new
   domain needs the owner's yes (rule 4), and these two fit the existing tags.
3. **Never tag to help or hurt a theory.** A tag is not removed because a theory fails there, and not added to
   give a theory an easy target. Maxwell's electromagnetism keeps its failure on the blackbody curve (K3)
   because K3 is a spectrum of light.
4. **Keep the set small.** A new domain needs the owner's yes, and it needs targets: Lean proves that every
   target has at least one domain and that every domain has at least one target
   (`every_target_has_a_domain`, `every_domain_has_a_target`).

The nine sections in TARGETS.md (matter, forces, gravity, and so on) are the list's own grouping and are kept as
they were. A section says where a target is listed. A domain decides which theories are graded on it.

## How a theory is scored

A sheet declares the domains it claims to cover:

```lean
def theory : Theory := {
  name := "General relativity (1915)",
  domains := [.gravity, .motion],
  ... }
```

- **The score is met out of the targets in its own domains.** General relativity's headline reads
  `Met 2 of 24 in its own domains`, and its page names the domains: gravity; spacetime and motion (2 of 7).
- **The four figures stay, counted within the domain:** met, true but not yet in Lean, inputs needed, ruled out.
- **Targets outside its domains are shown as "outside its domain".** They count neither for nor against it. The
  sheet's own answer is still printed beside each, so nothing is removed from view. Newton's ruled-out answers
  on quantum targets no longer show as failures. His ruled-out answers on light bending, Mercury, clocks and the
  speed limit still do, because those are in his own domains.
- **The whole-list figure is always shown too**, labelled "Whole list": the same sheet against all 69 targets.
- **Met still needs a typed Lean proof**, and the axiom audit is unchanged. Domains change what is counted, never
  what counts as met.

### Why this can't be gamed

- **An empty declaration is the whole list.** A sheet that declares no domain is graded on every target, so
  leaving `domains` out can't shrink the test. A new theory's blank sheet starts at 0 of 69.
- **A small domain shows as a small test.** The number of targets is in the headline (`0 of 5`), the page says
  how many of the seven domains are declared, and the comparison table has a column for it.
- **A domain has to be a real tag.** `domains` is a list of `Domain`, so a made-up domain does not compile. CI
  also checks every sample sheet (`scripts/targets_md.py --check`): its domains are real, the list is not empty,
  and it holds targets.
- **A theory can't pick its targets one by one.** It declares whole domains, and is graded on every target in
  them, the ones it fails included.
- **Declaring less is visible and honest.** A theory that declares only what it is good at shows a small domain
  count and is not asked about the rest. That is the point: it is claiming less.

## The overlap tier

Some of the hardest questions sit where domains meet and there is little or no data: inside black holes, at the
first moments of the universe, in the entropy of a black hole. The theories that cover each side disagree there
or stop giving answers. These are **consistency requirements, not measurements**, so they are kept apart:

- They have their own ids (`O1`, `O2`, `O3`) and their own list,
  [RealityCheck/Overlap.lean](../RealityCheck/Overlap.lean).
- They are not experimental targets and are **never counted in the experimental score**.
- Each one says plainly that it is a consistency requirement and what it is grounded in.
- Only a theory that claims to unify everything is asked for them.
- None has a Lean goal yet, so none can be shown as met. A theory's answer says where it stands (in the
  literature, partly, adapted, unproven, not yet, ruled out), and nothing in this tier can be labelled Derived.

| Id | Where domains meet | The requirement, in short | Grounded in |
|---|---|---|---|
| O1 | Black hole interiors (gravity, quantum) | the theory's equations keep giving finite answers for what falls in | Penrose's singularity theorem (1965): general relativity predicts that its own description stops. Nothing inside a horizon has been observed |
| O2 | The very early universe (cosmology, gravity, quantum, particles) | the theory's history can be followed back past the first minutes with finite answers | the Hawking and Penrose theorems (1970) and Borde, Guth and Vilenkin (2003). Nothing before the first minutes has been measured |
| O3 | Black hole entropy (gravity, quantum, heat and information) | counting the theory's own states gives a quarter of the horizon area in Planck units, with the ¼ not put in | the Bekenstein–Hawking area formula (1973, 1975), **a theoretical result, not a measurement**: Hawking radiation has never been detected and no black hole's entropy has been measured |

The full wording and sources are in [TARGETS.md](../TARGETS.md#overlap-tier-consistency-requirements-not-measurements).
The tier starts with these three, the owner's examples. Further candidates are listed there under "Proposed for
the overlap tier, awaiting approval" and are not in the tier.

## A theory that claims to unify everything

```lean
def theory : Theory := {
  name := "String theory",
  unifies := true,
  overlap := [ { id := "O1", evidence := .partly, note := "..." }, ... ],
  ... }
```

It is graded on every domain, whatever else it declares. Its headline is the full experimental score across all
seven domains, and the overlap tier is shown separately beside it.

Which sample sheets claim it, and why:

| Sheet | Claims to unify? | Why |
|---|---|---|
| String theory | yes | it presents itself as one quantum theory of gravity, the forces and matter |
| Loop quantum gravity | yes, for this purpose | it does not claim to unify the forces, and its sheet says so. It claims a quantum theory of gravity with the Standard Model's matter put on it, so it claims every domain, and its headline results are exactly the places where domains meet (black hole interiors, the first moments, black hole entropy) |
| Standard Model + general relativity | no | it declares all seven domains, because the two theories side by side speak to all of them, and is graded on all 69 targets. But it is two theories, known not to fit together where gravity and quanta meet, and nobody presents the pair as one theory. It is not asked for the overlap tier |
| Every other sample sheet | no | each declares the domains it covers |

[Root Composition](https://github.com/BrennanRPope/root-composition) claims to unify, so its sheet, in its own
repo, sets `unifies := true` and answers the overlap tier.

## Each sample theory's domains

| Theory | Declares | Targets in them |
|---|---|---|
| Newton's mechanics and gravity | gravity; spacetime and motion | 24 |
| Maxwell's electromagnetism | light and electromagnetism | 5 |
| Special relativity with Maxwell's electromagnetism | spacetime and motion; light and electromagnetism | 14 |
| Bohr's atom | quantum and atomic | 20 |
| General relativity | gravity; spacetime and motion | 24 |
| Quantum mechanics | quantum and atomic | 20 |
| The Standard Model | particles and nuclei; quantum and atomic; light and electromagnetism; spacetime and motion | 49 |
| ΛCDM | cosmology | 10 |
| Standard Model + general relativity | all seven | 69 |
| String theory | all seven (claims to unify) | 69 |
| Loop quantum gravity | all seven (claims to unify) | 69 |

The scores are on [theory-pages/README.md](../theory-pages/README.md).

## What is not done

- **The overlap requirements are words, not Lean goals.** Writing a fair Lean goal for "no singularity" or for a
  count of black hole states needs new pieces in the model, and a goal a thin model could pass would be worse
  than none. Until then the tier reports labels and never a score.
- **The tags are a first pass**, made by one rule and one reader. A correction to a tag changes scores, so it goes
  through CHANGELOG.md like any other change.
