import RealityCheck.Basic
import RealityCheck.Complex
import RealityCheck.Hydrogen
import RealityCheck.FourMomentum
import RealityCheck.Light
import Theories.SpecialRelativity
import Theories.QuantumMechanics

/-!
# The Standard Model (quantum field theory)

The Standard Model of particle physics on its own: a relativistic quantum field theory in flat spacetime with gauge
group SU(3) × SU(2) × U(1), three generations of quarks and leptons and one Higgs field. No gravity. The sheet
"Standard Model + general relativity" adds gravity and cosmology. Sources: Weinberg, The Quantum Theory of Fields
(1995–96); Peskin and Schroeder, An Introduction to Quantum Field Theory (1995); the Particle Data Group's Review
of Particle Physics (2024).

A first pass written Dec 5, 2026; the proofs added Dec 6, 2026. Corrections welcome.

An interacting quantum field theory in four dimensions has not been built with full mathematical rigour by anyone
(the Yang–Mills existence and mass-gap problem), let alone in core Lean, so what this sheet proves is the theory's
structure, not its dynamics. It hands over:

* **The particle kinds** of the first generation, the muon and its neutrino, the gauge bosons, the Higgs boson
  and the nucleons, with charge, quark number, spin and mass. Masses come from the Higgs mechanism (m_W = g·v/2,
  m_Z = m_W/cos θ_W, a fermion's mass its Yukawa coupling times v); v, g, cos θ_W, the Yukawa couplings, m_H and
  the nucleon masses are measured inputs the theory takes as given.
* **The interaction terms** of the Lagrangian (QED, QCD, the charged and neutral weak currents, the Higgs
  couplings), each written with all its lines incoming. A vertex is a term read with some lines crossed to the
  out side, and what a group of particles can turn into is a chain of vertices, as in a Feynman diagram. Lean
  checks that every term is neutral and has as many quark lines in as out, so charge and baryon number are kept by
  every chain, and that the Lagrangian is Hermitian, so every process has its CP-conjugate.
* **One-particle states** (a kind and two spin amplitudes) and **two-particle Fock states** with the exchange
  sign: −1 for two half-odd spins (anticommuting fields), +1 otherwise.
* **A relativistic elastic collision** of two bodies in one dimension (a reflection in the frame where the pair
  is at rest), for the conservation laws and reversibility.

Where the Standard Model gives the same result as a smaller theory it reuses that theory's kit and proof, and says
so: special relativity's (the Standard Model's spacetime is Minkowski's; light is QED's wave at low energy) for
L1, L2, L4, L5, L7 and F1, and quantum mechanics' (its non-relativistic limit, the spin of one electron or a pair)
for Q5, Q7 and Q10, with Q1 to Q3 proved again for this sheet's electron states. The spin–statistics and CPT
theorems are not in Lean: the exchange sign and the equal masses of particle and antiparticle are written into the
kit, as the field theory's construction gives them. Inputs it doesn't explain (masses, couplings, three
generations, which fields feel the weak force) are forced fits. Physlib (formerly HepLean, on Mathlib) formalizes
anomaly cancellation, the CKM matrix and the Higgs potential's minimum; none of that proves a target here and this
sheet imports nothing from it.

Domains: particles and nuclei, quantum and atomic, light and electromagnetism, and spacetime and motion.
It is a relativistic quantum field theory in flat spacetime, with electromagnetism as one of its forces. It
claims no gravity, no cosmology and no thermodynamics of its own.
-/

namespace Theories

open RealityCheck

namespace SM

open RealityCheck.Cx

/-! ## The particle kinds -/

/-- The kinds the sheet hands over: the first generation of quarks and leptons, the muon and its neutrino, their
antiparticles, the photon, the W and Z, the Higgs boson, the gluon, and the proton and neutron (and their
antiparticles) as composite kinds. A gluon or a quark stands for all its colours. -/
inductive Kind where
  | eM | eP | muM | muP | nuE | nuEbar | nuMu | nuMubar
  | u | ubar | d | dbar | p | pbar | n | nbar
  | photon | Wm | Wp | Z | H | gluon
  deriving DecidableEq, Repr, Inhabited

open Kind

/-- The antiparticle: the other half of the same field. -/
def anti : Kind → Kind
  | eM => eP | eP => eM | muM => muP | muP => muM | nuE => nuEbar | nuEbar => nuE | nuMu => nuMubar
  | nuMubar => nuMu | u => ubar | ubar => u | d => dbar | dbar => d | p => pbar | pbar => p | n => nbar
  | nbar => n | photon => photon | Wm => Wp | Wp => Wm | Z => Z | H => H | gluon => gluon

/-- Electric charge, in units of the positron's. -/
def charge : Kind → Rat
  | eM => -1 | eP => 1 | muM => -1 | muP => 1 | nuE => 0 | nuEbar => 0 | nuMu => 0 | nuMubar => 0
  | u => 2 / 3 | ubar => -2 / 3 | d => -1 / 3 | dbar => 1 / 3 | p => 1 | pbar => -1 | n => 0 | nbar => 0
  | photon => 0 | Wm => -1 | Wp => 1 | Z => 0 | H => 0 | gluon => 0

/-- Quark number: three times the baryon number, so that it is a whole number for a quark. -/
def quarkNum : Kind → Int
  | u => 1 | ubar => -1 | d => 1 | dbar => -1 | p => 3 | pbar => -3 | n => 3 | nbar => -3
  | _ => 0

/-- Twice the spin: ½ for the quarks, the leptons and the nucleons, 1 for the gauge fields, 0 for the Higgs. -/
def spin2 : Kind → Nat
  | photon => 2 | Wm => 2 | Wp => 2 | Z => 2 | gluon => 2 | H => 0
  | _ => 1

def isQuark : Kind → Bool
  | u | ubar | d | dbar => true
  | _ => false

/-- The gauge fields' quanta. -/
def isCarrier : Kind → Bool
  | photon | Wm | Wp | Z | gluon => true
  | _ => false

def isComposite : Kind → Bool
  | p | pbar | n | nbar => true
  | _ => false

/-- Colour singlets: everything but the quarks and the gluon. -/
def isColourless (k : Kind) : Bool := !(isQuark k || k == gluon)

/-- The kinds written as antiparticles (the CP-conjugate half of each field; self-conjugate kinds are not). -/
def isAnti : Kind → Bool
  | eP | muP | nuEbar | nuMubar | ubar | dbar | pbar | nbar | Wp => true
  | _ => false

/-! ## Measured inputs and the masses they give (GeV, with c = ħ = 1) -/

/-- The Higgs field's vacuum value v = (√2·G_F)^(−1/2), in GeV (from the muon's lifetime). -/
def vev : Rat := 24622 / 100
/-- The SU(2) gauge coupling g. -/
def gW : Rat := 6528 / 10000
/-- cos θ_W, the weak mixing angle's cosine: g/√(g² + g′²). -/
def cosW : Rat := 88136 / 100000
/-- The Higgs boson's mass (it fixes the Higgs self-coupling λ, m_H² = 2λv²). -/
def mH : Rat := 12520 / 100
/-- The proton's and neutron's masses (lattice QCD gives them to about a per cent from the quark masses and the
strong coupling; here they are measured inputs). -/
def mProton : Rat := 93827208816 / 10 ^ 11
def mNeutron : Rat := 93956542052 / 10 ^ 11

/-- The Higgs mechanism: the W's mass is g·v/2, and the Z's is the W's over cos θ_W. -/
def mW : Rat := gW * vev / 2
def mZ : Rat := mW / cosW

/-- The Yukawa couplings, in the kit's normalization y/√2, so that a fermion's mass is its coupling times v. They
are measured inputs, in practice read off the masses (PDG 2024: m_e = 0.51099895 MeV, m_μ = 105.6583755 MeV, and
the MS-bar masses m_u = 2.16 MeV, m_d = 4.70 MeV at 2 GeV). The neutrinos have none: as first written, the
theory's neutrinos are massless. -/
def yukawa : Kind → Rat
  | eM | eP => 51099895 / (24622 * 10 ^ 9)
  | muM | muP => 1056583755 / (24622 * 10 ^ 8)
  | u | ubar => 216 / (24622 * 10 ^ 3)
  | d | dbar => 470 / (24622 * 10 ^ 3)
  | _ => 0

/-- Each kind's mass. Particle and antiparticle are quanta of one field and share its mass term. -/
def mass : Kind → Rat
  | p | pbar => mProton
  | n | nbar => mNeutron
  | Wm | Wp => mW
  | Z => mZ
  | H => mH
  | photon | gluon => 0
  | k => yukawa k * vev

theorem anti_anti : ∀ k, anti (anti k) = k := by intro k; cases k <;> rfl
theorem charge_anti : ∀ k, charge (anti k) = -charge k := by intro k; cases k <;> decide +kernel
theorem quarkNum_anti : ∀ k, quarkNum (anti k) = -quarkNum k := by intro k; cases k <;> decide +kernel
theorem spin2_anti : ∀ k, spin2 (anti k) = spin2 k := by intro k; cases k <;> rfl
theorem mass_anti : ∀ k, mass (anti k) = mass k := by intro k; cases k <;> rfl
theorem mass_nn : ∀ k, (0 : Rat) ≤ mass k := by intro k; cases k <;> decide +kernel

/-! ## The interaction terms and what turns into what

Each interaction term of the Lagrangian, written as the kinds its fields bring in (all lines incoming). A term
gives a vertex for every way of reading some of its lines as outgoing: an outgoing kind is an incoming
antikind ("crossing"). The terms are the SM's tree-level vertices among these kinds: QED, QCD, the charged and
neutral weak currents, and the Higgs couplings; the nucleons' weak and electromagnetic vertices are the quark
vertices with the two spectator quarks (n → p W⁻ is d → u W⁻ inside the neutron). -/
def terms : List (List Kind) := [
  [eM, eP, photon], [muM, muP, photon], [u, ubar, photon], [d, dbar, photon], [p, pbar, photon],
  [Wp, Wm, photon],
  [u, ubar, gluon], [d, dbar, gluon], [gluon, gluon, gluon],
  [eM, nuEbar, Wp], [eP, nuE, Wm], [muM, nuMubar, Wp], [muP, nuMu, Wm], [d, ubar, Wp], [dbar, u, Wm],
  [n, pbar, Wp], [nbar, p, Wm],
  [eM, eP, Z], [muM, muP, Z], [nuE, nuEbar, Z], [nuMu, nuMubar, Z], [u, ubar, Z], [d, dbar, Z], [Wp, Wm, Z],
  [H, eM, eP], [H, muM, muP], [H, u, ubar], [H, d, dbar], [H, Wp, Wm], [H, Z, Z], [H, H, H] ]

/-- A vertex: kinds `a` come in and kinds `b` go out, and `a` with the antikinds of `b` are the lines of a term. -/
def Vertex (a b : List Kind) : Prop := a ≠ [] ∧ b ≠ [] ∧ ∃ t ∈ terms, (a ++ b.map anti).Perm t

/-- One vertex acting on some of the particles present, the rest looking on. -/
def Step (x y : List Kind) : Prop :=
  ∃ a b rest, Vertex a b ∧ x.Perm (a ++ rest) ∧ y.Perm (b ++ rest)

/-- What a group of particles can turn into: chains of vertices, as in a Feynman diagram. Whether the energy is
there for it to happen is a separate question (decays, below, go downhill in mass). -/
inductive Becomes : List Kind → List Kind → Prop
  | refl (x) : Becomes x x
  | step {x y z} : Step x y → Becomes y z → Becomes x z

/-! ### Every term is neutral, so charge is kept -/

def sumQ (f : Kind → Rat) (l : List Kind) : Rat := (l.map f).sum

theorem sumQ_cons (f : Kind → Rat) (k : Kind) (l : List Kind) : sumQ f (k :: l) = f k + sumQ f l := rfl
theorem sumQ_nil (f : Kind → Rat) : sumQ f [] = 0 := rfl

theorem sumQ_append (f : Kind → Rat) (l m : List Kind) : sumQ f (l ++ m) = sumQ f l + sumQ f m := by
  induction l with
  | nil => simp [sumQ_nil]; show sumQ f m = 0 + sumQ f m; grind
  | cons k l ih => rw [List.cons_append, sumQ_cons, sumQ_cons, ih]; grind

theorem sumQ_perm (f : Kind → Rat) {l m : List Kind} (h : l.Perm m) : sumQ f l = sumQ f m := by
  induction h with
  | nil => rfl
  | cons k _ ih => rw [sumQ_cons, sumQ_cons, ih]
  | swap a b l => rw [sumQ_cons, sumQ_cons, sumQ_cons, sumQ_cons]; grind
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem sumQ_anti (f : Kind → Rat) (hf : ∀ k, f (anti k) = -f k) (l : List Kind) :
    sumQ f (l.map anti) = -sumQ f l := by
  induction l with
  | nil => show (0 : Rat) = -0; grind
  | cons k l ih => rw [List.map_cons, sumQ_cons, sumQ_cons, ih, hf]; grind

/-- Every term is gauge invariant: its charges add to zero (the U(1) of electromagnetism). -/
theorem terms_neutral : ∀ t ∈ terms, sumQ charge t = 0 := by decide +kernel

theorem vertex_keeps (f : Kind → Rat) (hf : ∀ k, f (anti k) = -f k) (ht : ∀ t ∈ terms, sumQ f t = 0)
    {a b : List Kind} (h : Vertex a b) : sumQ f a = sumQ f b := by
  obtain ⟨_, _, t, ht', hp⟩ := h
  have h1 := sumQ_perm f hp
  rw [sumQ_append, sumQ_anti f hf, ht t ht'] at h1
  grind

theorem becomes_keeps (f : Kind → Rat) (hf : ∀ k, f (anti k) = -f k) (ht : ∀ t ∈ terms, sumQ f t = 0)
    {x y : List Kind} (h : Becomes x y) : sumQ f x = sumQ f y := by
  induction h with
  | refl => rfl
  | step hs _ ih =>
    obtain ⟨a, b, rest, hv, hx, hy⟩ := hs
    rw [← ih, sumQ_perm f hx, sumQ_perm f hy, sumQ_append, sumQ_append, vertex_keeps f hf ht hv]

/-- Electric charge is kept by everything that happens. -/
theorem becomes_charge {x y : List Kind} (h : Becomes x y) : sumQ charge x = sumQ charge y :=
  becomes_keeps charge charge_anti terms_neutral h

/-- Quark number (baryon number) is kept too: every term has as many quark lines in as out. It is not a gauge
charge; it is kept because no allowed term breaks it (an accidental symmetry). -/
def quarkQ (k : Kind) : Rat := ((quarkNum k : Int) : Rat)

theorem quarkQ_anti : ∀ k, quarkQ (anti k) = -quarkQ k := by intro k; cases k <;> decide +kernel
theorem terms_quark : ∀ t ∈ terms, sumQ quarkQ t = 0 := by decide +kernel

theorem becomes_quark {x y : List Kind} (h : Becomes x y) : sumQ quarkQ x = sumQ quarkQ y :=
  becomes_keeps quarkQ quarkQ_anti terms_quark h

/-! ### The Lagrangian is Hermitian: the conjugate of a term is a term -/

theorem terms_conj : ∀ t ∈ terms, ∃ t' ∈ terms, (t.map anti).Perm t' := by decide +kernel

theorem map_anti_anti (l : List Kind) : (l.map anti).map anti = l := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [List.map_cons, anti_anti, ih]

theorem vertex_conj {a b : List Kind} (h : Vertex a b) : Vertex (a.map anti) (b.map anti) := by
  obtain ⟨ha, hb, t, ht, hp⟩ := h
  obtain ⟨t', ht', hp'⟩ := terms_conj t ht
  refine ⟨by cases a <;> simp_all, by cases b <;> simp_all, t', ht', ?_⟩
  have := hp.map anti
  rw [List.map_append] at this
  exact this.trans hp'

theorem becomes_conj {x y : List Kind} (h : Becomes x y) : Becomes (x.map anti) (y.map anti) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih =>
    obtain ⟨a, b, rest, hv, hx, hy⟩ := hs
    refine .step ⟨a.map anti, b.map anti, rest.map anti, vertex_conj hv, ?_, ?_⟩ ih
    · have := hx.map anti; rwa [List.map_append] at this
    · have := hy.map anti; rwa [List.map_append] at this

/-! ### Decays

The decay table: for each kind, the channels it can decay into. Each is proved below to be a chain of vertices
(`decays_become`) going downhill in mass (`decays_downhill`); the antiparticles' decays are the CP mirror images. -/

def baseDecays : Kind → List (List Kind)
  | n => [[p, eM, nuEbar]]
  | d => [[u, eM, nuEbar]]
  | muM => [[nuMu, eM, nuEbar]]
  | Wm => [[eM, nuEbar], [muM, nuMubar], [d, ubar]]
  | Z => [[eM, eP], [muM, muP], [nuE, nuEbar], [nuMu, nuMubar], [u, ubar], [d, dbar]]
  | H => [[eM, eP], [muM, muP], [u, ubar], [d, dbar], [photon, photon]]
  | _ => []

def decays (k : Kind) : List (List Kind) :=
  if isAnti k then (baseDecays (anti k)).map (List.map anti) else baseDecays k

theorem decays_downhill : ∀ k, (decays k).all (fun ch => decide (sumQ mass ch < mass k)) = true := by
  intro k; cases k <;> decide +kernel

instance (a b : List Kind) : Decidable (Vertex a b) := by unfold Vertex; infer_instance

/-- A one-vertex step, with the vertex and the permutations checked by computation. -/
theorem step_of (a b rest x y : List Kind) (hv : decide (Vertex a b) = true) (hx : decide (x.Perm (a ++ rest)) = true)
    (hy : decide (y.Perm (b ++ rest)) = true) : Step x y :=
  ⟨a, b, rest, of_decide_eq_true hv, of_decide_eq_true hx, of_decide_eq_true hy⟩

theorem one {x y : List Kind} (h : Step x y) : Becomes x y := .step h (.refl _)

/-- One vertex, k → ch. -/
theorem single (k : Kind) (ch : List Kind) (hv : decide (Vertex [k] ch) = true) : Becomes [k] ch :=
  one ⟨[k], ch, [], of_decide_eq_true hv, by simp, by simp⟩

/-- A decay through a W: k → k' W⁻, then W⁻ → e⁻ ν̄_e. -/
theorem viaW (k k' : Kind) (hv : decide (Vertex [k] [k', Wm]) = true) :
    Becomes [k] [k', eM, nuEbar] :=
  .step ⟨[k], [k', Wm], [], of_decide_eq_true hv, by simp, by simp⟩
    (one ⟨[Wm], [eM, nuEbar], [k'], of_decide_eq_true (by decide +kernel),
      List.perm_append_comm (l₁ := [k']) (l₂ := [Wm]), List.perm_append_comm (l₁ := [k']) (l₂ := [eM, nuEbar])⟩)

theorem base_become : ∀ k, ∀ ch ∈ baseDecays k, Becomes [k] ch := by
  intro k ch hch
  cases k <;> simp only [baseDecays, List.mem_cons, List.not_mem_nil, or_false] at hch
  -- the muon: μ⁻ → ν_μ W⁻ → ν_μ e⁻ ν̄_e
  · subst hch; exact viaW muM nuMu (by decide +kernel)
  -- the d quark: d → u W⁻ → u e⁻ ν̄_e
  · subst hch; exact viaW d u (by decide +kernel)
  -- the neutron: n → p W⁻ → p e⁻ ν̄_e
  · subst hch; exact viaW n p (by decide +kernel)
  -- the W⁻: one vertex each
  · rcases hch with rfl | rfl | rfl <;>
      exact single Wm _ (by decide +kernel)
  -- the Z: one vertex each
  · rcases hch with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact single Z _ (by decide +kernel)
  -- the Higgs: one vertex each, and two photons through a W loop: H → W⁺W⁻ → W⁺W⁻γ → γγ
  · rcases hch with rfl | rfl | rfl | rfl | rfl
    · exact single H _ (by decide +kernel)
    · exact single H _ (by decide +kernel)
    · exact single H _ (by decide +kernel)
    · exact single H _ (by decide +kernel)
    · exact .step (step_of [H] [Wp, Wm] [] [H] [Wp, Wm] (by decide +kernel) (by decide +kernel) (by decide +kernel))
        (.step (step_of [Wp] [Wp, photon] [Wm] [Wp, Wm] [Wp, photon, Wm] (by decide +kernel) (by decide +kernel)
            (by decide +kernel))
          (one (step_of [Wp, Wm] [photon] [photon] [Wp, photon, Wm] [photon, photon] (by decide +kernel)
            (by decide +kernel) (by decide +kernel))))

theorem decays_become : ∀ k, ∀ ch ∈ decays k, Becomes [k] ch := by
  intro k ch hch
  unfold decays at hch
  split at hch
  · obtain ⟨ch0, h0, rfl⟩ := List.mem_map.mp hch
    have := becomes_conj (base_become (anti k) ch0 h0)
    simpa [anti_anti] using this
  · exact base_become k ch hch

/-- Two photons from an electron and a positron: e⁻ → e⁻γ, then e⁻e⁺ → γ. -/
theorem annihilate : Becomes [eM, eP] [photon, photon] :=
  .step (step_of [eM] [eM, photon] [eP] [eM, eP] [eM, photon, eP] (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (one (step_of [eM, eP] [photon] [photon] [eM, photon, eP] [photon, photon] (by decide +kernel) (by decide +kernel)
      (by decide +kernel)))

/-! ### Why the proton and the electron have no decay

A free particle is a colour singlet. Whatever a proton turns into keeps quark number 3, so among free products
something carries quark number, and the only free kinds that do are the nucleons, none lighter than the proton.
Whatever an electron turns into keeps charge −1, so something charged is among the products, and no charged kind
is lighter than the electron. -/

theorem exists_ne_of_sum (f : Kind → Rat) (l : List Kind) (h : sumQ f l ≠ 0) : ∃ k ∈ l, f k ≠ 0 := by
  induction l with
  | nil => exact absurd rfl h
  | cons k l ih =>
    by_cases hk : f k = 0
    · rw [sumQ_cons, hk] at h
      obtain ⟨j, hj, hj'⟩ := ih (by grind)
      exact ⟨j, List.mem_cons_of_mem k hj, hj'⟩
    · exact ⟨k, List.mem_cons_self, hk⟩

theorem le_sum_of_mem (l : List Kind) (k : Kind) (hk : k ∈ l) : mass k ≤ sumQ mass l := by
  induction l with
  | nil => cases hk
  | cons j l ih =>
    rw [sumQ_cons]
    have hnn : ∀ m : List Kind, 0 ≤ sumQ mass m := by
      intro m; induction m with
      | nil => show (0:Rat) ≤ 0; grind
      | cons i m ihm => rw [sumQ_cons]; have := mass_nn i; grind
    rcases List.mem_cons.mp hk with rfl | h
    · have := hnn l; grind
    · have := ih h; have := mass_nn j; grind

def free (k : Kind) : Prop := isColourless k = true

theorem free_quark_heavy : ∀ k, isColourless k = true → quarkQ k ≠ 0 → mProton ≤ mass k := by
  intro k; cases k <;> decide +kernel

theorem free_charged_heavy : ∀ k, isColourless k = true → charge k ≠ 0 → mass eM ≤ mass k := by
  intro k; cases k <;> decide +kernel

theorem proton_stable (ch : List Kind) (h : Becomes [p] ch) (hfree : ∀ k ∈ ch, free k) :
    mass p ≤ sumQ mass ch := by
  have hq := becomes_quark h
  obtain ⟨k, hk, hk'⟩ := exists_ne_of_sum quarkQ ch (by rw [← hq]; decide +kernel)
  exact Rat.le_trans (free_quark_heavy k (hfree k hk) hk') (le_sum_of_mem ch k hk)

theorem electron_stable (ch : List Kind) (h : Becomes [eM] ch) (hfree : ∀ k ∈ ch, free k) :
    mass eM ≤ sumQ mass ch := by
  have hq := becomes_charge h
  obtain ⟨k, hk, hk'⟩ := exists_ne_of_sum charge ch (by rw [← hq]; decide +kernel)
  exact Rat.le_trans (free_charged_heavy k (hfree k hk) hk') (le_sum_of_mem ch k hk)

/-! ## States: one particle of one kind, with two amplitudes

A one-particle state is a kind and two complex amplitudes for its spin along z: m = ±½ for spin ½, the two
helicities ±1 for a gauge boson (the massive ones' m = 0 state is left out), and two copies of m = 0 for the Higgs.
States of different kinds are never superposed: a superposition of half-odd and whole spin, or of different
charges, is not a state (superselection; Wick, Wightman and Wigner 1952). So adding two states of different kinds
is a junk value, as division by zero is in Lean: the amplitudes add and the first state's kind is kept. -/

structure St where
  kind : Kind
  spin : QM.Spinor

theorem St.ext' {s t : St} (h1 : s.kind = t.kind) (h2 : s.spin = t.spin) : s = t := by
  cases s; cases t; simp only at h1 h2; subst h1; subst h2; rfl

def szero : St := ⟨photon, QM.szero⟩
def sadd (s t : St) : St := ⟨s.kind, QM.sadd s.spin t.spin⟩
def ssmul (a : Cx) (s : St) : St := ⟨s.kind, QM.ssmul a s.spin⟩
/-- States of different kinds are orthogonal. -/
def inner (s t : St) : Cx := if s.kind = t.kind then QM.inner s.spin t.spin else 0

/-- A turn by π about z acts on the states m = ±j/2 by e^(∓iπj/2), which is (∓i)^j: so by j mod 4. -/
def halfTurn (j : Nat) (s : QM.Spinor) : QM.Spinor :=
  match j % 4 with
  | 0 => s
  | 1 => ⟨-I * s.up, I * s.down⟩
  | 2 => ⟨-1 * s.up, -1 * s.down⟩
  | _ => ⟨I * s.up, -I * s.down⟩

/-- A full turn: two half turns. -/
def fullTurn (s : St) : St := ⟨s.kind, halfTurn (spin2 s.kind) (halfTurn (spin2 s.kind) s.spin)⟩

theorem fullTurn_odd (s : St) (h : spin2 s.kind % 2 = 1) : fullTurn s = ssmul (-1) s := by
  have hI := I_mul_I
  have h4 : spin2 s.kind % 4 = 1 ∨ spin2 s.kind % 4 = 3 := by omega
  refine St.ext' rfl ?_
  unfold fullTurn halfTurn ssmul QM.ssmul
  rcases h4 with h4 | h4 <;> simp only [h4] <;> apply QM.Spinor.ext' <;> simp only <;> grind

theorem fullTurn_even (s : St) (h : spin2 s.kind % 2 = 0) : fullTurn s = s := by
  have hI := I_mul_I
  have h4 : spin2 s.kind % 4 = 0 ∨ spin2 s.kind % 4 = 2 := by omega
  refine St.ext' rfl ?_
  unfold fullTurn halfTurn
  rcases h4 with h4 | h4 <;> simp only [h4] <;> apply QM.Spinor.ext' <;> simp only <;> grind

/-! ## Two particles: Fock states

A two-particle state gives two amplitudes for each ordered pair of kinds (one block of four for each). The state of
one particle in s and one in t is s ⊗ t in the block (kind s, kind t) plus η·t ⊗ s in the block (kind t, kind s),
with η = −1 when both have half-odd spin and +1 otherwise: the fields of half-odd spin anticommute and the others
commute. That is how the theory's fermion fields are defined (Grassmann fields in the path integral,
anticommutators in canonical quantization); the spin–statistics theorem that forces the choice is not in Lean. -/

def pz : QM.Pair := ⟨0, 0, 0, 0⟩

theorem Pext {x y : QM.Pair} (h1 : x.uu = y.uu) (h2 : x.ud = y.ud) (h3 : x.du = y.du) (h4 : x.dd = y.dd) : x = y := by
  cases x; cases y; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
def padd (x y : QM.Pair) : QM.Pair := ⟨x.uu + y.uu, x.ud + y.ud, x.du + y.du, x.dd + y.dd⟩
def psmul (c : Cx) (x : QM.Pair) : QM.Pair := ⟨c * x.uu, c * x.ud, c * x.du, c * x.dd⟩

abbrev Fock := Kind → Kind → QM.Pair

def fzero : Fock := fun _ _ => pz

/-- The exchange sign. -/
def eta (k l : Kind) : Cx := if spin2 k % 2 = 1 ∧ spin2 l % 2 = 1 then -1 else 1

def both (s t : St) : Fock := fun a b =>
  padd (if a = s.kind ∧ b = t.kind then QM.both s.spin t.spin else pz)
    (psmul (eta s.kind t.kind) (if a = t.kind ∧ b = s.kind then QM.both t.spin s.spin else pz))

/-- Swapping the two particles: blocks trade places and each block is swapped. -/
def fswap (P : Fock) : Fock := fun a b => QM.pswap (P b a)

theorem pswap_padd (x y : QM.Pair) : QM.pswap (padd x y) = padd (QM.pswap x) (QM.pswap y) := rfl
theorem pswap_psmul (c : Cx) (x : QM.Pair) : QM.pswap (psmul c x) = psmul c (QM.pswap x) := rfl
theorem pswap_pz : QM.pswap pz = pz := rfl
theorem eta_comm (k l : Kind) : eta k l = eta l k := by unfold eta; by_cases h : spin2 k % 2 = 1 <;> simp [h, and_comm]

theorem pswap_ite (c : Prop) [Decidable c] (x : QM.Pair) :
    QM.pswap (if c then x else pz) = if c then QM.pswap x else pz := by by_cases h : c <;> simp [h, pswap_pz]

theorem fswap_both (s t : St) : fswap (both s t) = both t s := by
  funext a b
  show QM.pswap (both s t b a) = both t s a b
  unfold both
  rw [pswap_padd, pswap_psmul, pswap_ite, pswap_ite, QM.swap_both, QM.swap_both, eta_comm]
  have e1 : (b = s.kind ∧ a = t.kind) ↔ (a = t.kind ∧ b = s.kind) := and_comm
  have e2 : (b = t.kind ∧ a = s.kind) ↔ (a = s.kind ∧ b = t.kind) := and_comm
  simp only [e1, e2]

theorem both_self_fermion (s : St) (h : spin2 s.kind % 2 = 1) : both s s = fzero := by
  funext a b
  unfold both fzero eta
  simp only [h, and_self, ite_true]
  by_cases hc : a = s.kind ∧ b = s.kind
  · simp only [hc, and_self, ite_true]
    unfold padd psmul pz
    apply Pext <;> simp only <;> grind
  · simp only [hc, ite_false]
    unfold padd psmul pz
    apply Pext <;> simp only <;> grind

theorem both_comm_boson (s t : St) (hk : s.kind = t.kind) (h : spin2 s.kind % 2 = 0) : both t s = both s t := by
  funext a b
  unfold both eta
  have hn : ¬ (spin2 t.kind % 2 = 1 ∧ spin2 s.kind % 2 = 1) := by omega
  have hn' : ¬ (spin2 s.kind % 2 = 1 ∧ spin2 t.kind % 2 = 1) := by omega
  simp only [hn, hn', ite_false]
  rw [hk]
  unfold padd psmul
  apply Pext <;> simp only <;> grind

/-! ## A collision: two bodies meet head-on and bounce (C1 to C3, T4)

Two bodies of masses m₁, m₂ move along a line at height y, the first (on the left, Doppler factor D₁) catching up
with the second (D₂ < D₁); they meet at time T. Their energies and momenta are light-cone pairs (u, w) = (m·D, m/D)
(the kit RealityCheck.FourMomentum). An elastic collision on a line reverses each body's momentum in the frame
where the two together are at rest, and in light-cone pairs that is (u, w) ↦ (w·U/W, u·W/U), where (U, W) is the
pair's total (`out_is_reflection`). So the collision is the interaction; that the totals stay through it is proved
below, not put in. The state is the incoming motion and the time now, so evolving is moving the time on. -/

open RealityCheck.Lorentz

structure Sys where
  m1 : Rat
  m2 : Rat
  D1 : Rat
  D2 : Rat
  y : Rat
  T : Rat
  τ : Rat
  m1_pos : 0 < m1
  m2_pos : 0 < m2
  D2_pos : 0 < D2
  approach : D2 < D1

def Sys.inMom (s : Sys) : Fin 2 → LC
  | 0 => FourMomentum.body s.m1 s.D1
  | 1 => FourMomentum.body s.m2 s.D2
def Sys.U (s : Sys) : Rat := (s.inMom 0).u + (s.inMom 1).u
def Sys.W (s : Sys) : Rat := (s.inMom 0).w + (s.inMom 1).w
/-- After the collision. -/
def Sys.outMom (s : Sys) (i : Fin 2) : LC := ⟨(s.inMom i).w * s.U / s.W, (s.inMom i).u * s.W / s.U⟩
/-- Each body's energy and momentum now: the incoming ones before the meeting, the outgoing ones after. -/
def Sys.mom (s : Sys) (i : Fin 2) : LC := if s.T ≤ s.τ then s.outMom i else s.inMom i

def Sys.evolve (t : Rat) (s : Sys) : Sys := { s with τ := s.τ + t }

theorem Sys.D1_pos (s : Sys) : 0 < s.D1 := by have := s.D2_pos; have := s.approach; grind

theorem Sys.U_pos (s : Sys) : 0 < s.U := by
  show 0 < s.m1 * s.D1 + s.m2 * s.D2
  have := Rat.mul_pos s.m1_pos s.D1_pos; have := Rat.mul_pos s.m2_pos s.D2_pos; grind

theorem pos_div {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem Sys.W_pos (s : Sys) : 0 < s.W := by
  show 0 < s.m1 / s.D1 + s.m2 / s.D2
  have := pos_div s.m1_pos s.D1_pos; have := pos_div s.m2_pos s.D2_pos; grind

/-- The outgoing pairs add up to the incoming total (U, W). -/
theorem Sys.out_u (s : Sys) : (s.outMom 0).u + (s.outMom 1).u = s.U := by
  have hW := s.W_pos
  show (s.inMom 0).w * s.U / s.W + (s.inMom 1).w * s.U / s.W = s.U
  have hw : (s.inMom 0).w + (s.inMom 1).w = s.W := rfl
  have e : ((s.inMom 0).w * s.U / s.W + (s.inMom 1).w * s.U / s.W) * s.W = s.U * s.W := by
    rw [Rat.add_mul, Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)]; rw [← hw]; grind
  exact cancelR e (by grind)
where
  cancelR {x y d : Rat} (h : x * d = y * d) (hd : d ≠ 0) : x = y := by
    have := congrArg (fun z => z / d) h
    simp only [Rat.mul_div_cancel hd] at this
    exact this

theorem Sys.out_w (s : Sys) : (s.outMom 0).w + (s.outMom 1).w = s.W := by
  have hU := s.U_pos
  show (s.inMom 0).u * s.W / s.U + (s.inMom 1).u * s.W / s.U = s.W
  have hu : (s.inMom 0).u + (s.inMom 1).u = s.U := rfl
  have e : ((s.inMom 0).u * s.W / s.U + (s.inMom 1).u * s.W / s.U) * s.U = s.W * s.U := by
    rw [Rat.add_mul, Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)]; rw [← hu]; grind
  exact Sys.out_u.cancelR e (by grind)

/-- Each body keeps its mass through the collision: (u·W/U)·(w·U/W) = u·w. -/
theorem Sys.out_massSq (s : Sys) (i : Fin 2) : FourMomentum.massSq (s.outMom i) = FourMomentum.massSq (s.inMom i) := by
  have hU := s.U_pos; have hW := s.W_pos
  show (s.inMom i).w * s.U / s.W * ((s.inMom i).u * s.W / s.U) = (s.inMom i).u * (s.inMom i).w
  generalize (s.inMom i).u = a; generalize (s.inMom i).w = b
  rw [Rat.div_def, Rat.div_def]
  have h1 : s.U * s.U⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have h2 : s.W * s.W⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  grind

/-- The collision is a reflection in the frame where the pair is at rest: boost by D (with D²·U = W, so that the
total has u = w and no momentum), swap u and w, boost back. -/
theorem out_is_reflection (s : Sys) (D : Rat) (hD : 0 < D) (hcm : D * D * s.U = s.W) (i : Fin 2) :
    s.outMom i = LC.boost (1 / D) (let q := LC.boost D (s.inMom i); ⟨q.w, q.u⟩) := by
  have hU := s.U_pos
  show (⟨(s.inMom i).w * s.U / s.W, (s.inMom i).u * s.W / s.U⟩ : LC)
    = ⟨1 / D * ((s.inMom i).w / D), D * (s.inMom i).u / (1 / D)⟩
  generalize (s.inMom i).u = a; generalize (s.inMom i).w = b
  rw [← hcm]
  have hD0 : D ≠ 0 := by grind
  have hU0 : s.U ≠ 0 := by grind
  have h1 : D * D⁻¹ = 1 := Rat.mul_inv_cancel _ hD0
  have h2 : s.U * s.U⁻¹ = 1 := Rat.mul_inv_cancel _ hU0
  have h3 : (D * D * s.U)⁻¹ = s.U⁻¹ * (D⁻¹ * D⁻¹) := by rw [Rat.inv_mul_rev, Rat.inv_mul_rev]
  have h4 : (1 / D)⁻¹ = D := by rw [Rat.div_def, Rat.one_mul, Rat.inv_inv]
  congr 1
  · rw [Rat.div_def, Rat.div_def, Rat.div_def, h3]; grind
  · rw [Rat.div_def, Rat.div_def, h4]; grind

/-- What each body carries: part 0 is the first body, part 1 the second. -/
def conserved : Conserved ratScalars where
  Sys := Sys
  evolve := Sys.evolve
  energyOf i s := FourMomentum.energy (s.mom i)
  momentumOf i s j := if j = 0 then FourMomentum.momentum (s.mom i) else 0
  -- r × p with r = (x, y, 0) and p = (p, 0, 0): only the z part, −y·p, is not zero.
  angMomOf i s j := if j = 2 then -(s.y * FourMomentum.momentum (s.mom i)) else 0

theorem evolve_zero (s : Sys) : Sys.evolve 0 s = s := by
  cases s; simp only [Sys.evolve, Sys.mk.injEq]; grind

theorem evolve_add (a b : Rat) (s : Sys) : Sys.evolve (a + b) s = Sys.evolve a (Sys.evolve b s) := by
  cases s; simp only [Sys.evolve, Sys.mk.injEq]; grind

theorem flow : conserved.flow := ⟨evolve_zero, fun a b s _ _ => evolve_add a b s⟩

/-- The two bodies' light-cone pairs add up to (U, W) before and after the meeting. -/
theorem mom_u (s : Sys) : (s.mom 0).u + (s.mom 1).u = s.U := by
  unfold Sys.mom; split
  · exact s.out_u
  · rfl

theorem mom_w (s : Sys) : (s.mom 0).w + (s.mom 1).w = s.W := by
  unfold Sys.mom; split
  · exact s.out_w
  · rfl

theorem evolve_U (t : Rat) (s : Sys) : (Sys.evolve t s).U = s.U := rfl
theorem evolve_W (t : Rat) (s : Sys) : (Sys.evolve t s).W = s.W := rfl

theorem total_energy (s : Sys) : FourMomentum.energy (s.mom 0) + FourMomentum.energy (s.mom 1) = (s.U + s.W) / 2 := by
  unfold FourMomentum.energy
  rw [← mom_u, ← mom_w]
  rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind

theorem total_momentum (s : Sys) :
    FourMomentum.momentum (s.mom 0) + FourMomentum.momentum (s.mom 1) = (s.U - s.W) / 2 := by
  unfold FourMomentum.momentum
  rw [← mom_u, ← mom_w]
  rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind

/-- A light body (mass 1, D = 2: three fifths of light's speed) catching up with a heavy one at rest (mass 2); they
meet at time 1. And the same with the light one at rest too far behind to matter, for a different total. -/
def sample : Sys := ⟨1, 2, 2, 1, 1, 1, 0, by decide, by decide, by decide, by decide⟩
def sample' : Sys := ⟨1, 2, 3, 1, 1, 1, 0, by decide, by decide, by decide, by decide⟩

theorem sample_energy_before : FourMomentum.energy (sample.mom 0) = 5 / 4 := by decide +kernel
theorem sample_energy_after : FourMomentum.energy ((Sys.evolve 2 sample).mom 0) = 41 / 40 := by decide +kernel
theorem sample_momentum_before : FourMomentum.momentum (sample.mom 0) = 3 / 4 := by decide +kernel
theorem sample_momentum_after : FourMomentum.momentum ((Sys.evolve 2 sample).mom 0) = -9 / 40 := by decide +kernel

theorem energy_kept : Goals.C1 conserved := by
  refine ⟨flow, fun (t : Rat) (s : Sys) => ?_, ⟨sample, sample', ?_⟩, ⟨2, sample, ?_⟩⟩
  · show FourMomentum.energy ((Sys.evolve t s).mom 0) + FourMomentum.energy ((Sys.evolve t s).mom 1)
      = FourMomentum.energy (s.mom 0) + FourMomentum.energy (s.mom 1)
    rw [total_energy, total_energy]; rfl
  · show FourMomentum.energy (sample.mom 0) + FourMomentum.energy (sample.mom 1)
      ≠ FourMomentum.energy (sample'.mom 0) + FourMomentum.energy (sample'.mom 1)
    rw [total_energy, total_energy]; decide +kernel
  · show FourMomentum.energy ((Sys.evolve 2 sample).mom 0) ≠ FourMomentum.energy (sample.mom 0)
    rw [sample_energy_after, sample_energy_before]; decide +kernel

theorem momentum_kept : Goals.C2 conserved := by
  refine ⟨flow, fun (t : Rat) (s : Sys) (j : Fin 3) => ?_, ⟨sample, sample', 0, ?_⟩, ⟨2, sample, 0, ?_⟩⟩
  · show (if j = 0 then FourMomentum.momentum ((Sys.evolve t s).mom 0) else 0)
        + (if j = 0 then FourMomentum.momentum ((Sys.evolve t s).mom 1) else 0)
      = (if j = 0 then FourMomentum.momentum (s.mom 0) else 0) + (if j = 0 then FourMomentum.momentum (s.mom 1) else 0)
    by_cases hj : j = 0
    · simp only [hj, ite_true]; rw [total_momentum (Sys.evolve t s), total_momentum s]; rfl
    · simp only [hj, ite_false]
  · show FourMomentum.momentum (sample.mom 0) + FourMomentum.momentum (sample.mom 1)
      ≠ FourMomentum.momentum (sample'.mom 0) + FourMomentum.momentum (sample'.mom 1)
    rw [total_momentum, total_momentum]; decide +kernel
  · show FourMomentum.momentum ((Sys.evolve 2 sample).mom 0) ≠ FourMomentum.momentum (sample.mom 0)
    rw [sample_momentum_after, sample_momentum_before]; decide +kernel

theorem angmom_kept : Goals.C3 conserved := by
  refine ⟨flow, fun (t : Rat) (s : Sys) (j : Fin 3) => ?_, ⟨sample, sample', 2, ?_⟩, ⟨2, sample, 2, ?_⟩⟩
  · show (if j = 2 then -((Sys.evolve t s).y * FourMomentum.momentum ((Sys.evolve t s).mom 0)) else 0)
        + (if j = 2 then -((Sys.evolve t s).y * FourMomentum.momentum ((Sys.evolve t s).mom 1)) else 0)
      = (if j = 2 then -(s.y * FourMomentum.momentum (s.mom 0)) else 0)
        + (if j = 2 then -(s.y * FourMomentum.momentum (s.mom 1)) else 0)
    by_cases hj : j = 2
    · simp only [hj, ite_true]
      have h1 := total_momentum (Sys.evolve t s)
      have h2 := total_momentum s
      have hy : (Sys.evolve t s).y = s.y := rfl
      rw [hy]
      rw [evolve_U, evolve_W] at h1
      grind
    · simp only [hj, ite_false]
  · show -(sample.y * FourMomentum.momentum (sample.mom 0)) + -(sample.y * FourMomentum.momentum (sample.mom 1))
      ≠ -(sample'.y * FourMomentum.momentum (sample'.mom 0)) + -(sample'.y * FourMomentum.momentum (sample'.mom 1))
    decide +kernel
  · show -((Sys.evolve 2 sample).y * FourMomentum.momentum ((Sys.evolve 2 sample).mom 0))
      ≠ -(sample.y * FourMomentum.momentum (sample.mom 0))
    decide +kernel

/-- The step for T4: one unit of time of the same motion, collision included. -/
def thermo : Thermo ratScalars where
  Micro := Sys
  step := Sys.evolve 1
  micros := []
  cell := fun _ => 0
  startCell := 0
  eraseHeat := fun _ => (0 : Rat)

theorem runs_back : Goals.T4 thermo := by
  refine ⟨⟨sample, ?_⟩, Sys.evolve (-1), fun (s : Sys) => ⟨?_, ?_⟩⟩
  · intro e
    have := congrArg Sys.τ e
    revert this; decide +kernel
  · show Sys.evolve (-1) (Sys.evolve 1 s) = s
    rw [← evolve_add, show (-1 : Rat) + 1 = 0 by grind, evolve_zero]
  · show Sys.evolve 1 (Sys.evolve (-1) s) = s
    rw [← evolve_add, show (1 : Rat) + -1 = 0 by grind, evolve_zero]

/-- Run the collision backward: the outgoing pairs, reflected again in the rest frame of the pair, give back the
incoming ones, so nothing about the past is lost in the collision. -/
theorem collision_undone (s : Sys) (i : Fin 2) :
    (⟨(s.outMom i).w * s.U / s.W, (s.outMom i).u * s.W / s.U⟩ : LC) = s.inMom i := by
  have hU := s.U_pos; have hW := s.W_pos
  show (⟨(s.inMom i).u * s.W / s.U * s.U / s.W, (s.inMom i).w * s.U / s.W * s.W / s.U⟩ : LC) = s.inMom i
  have hU0 : s.U ≠ 0 := by grind
  have hW0 : s.W ≠ 0 := by grind
  rw [Rat.div_mul_cancel hU0, Rat.div_mul_cancel hW0, Rat.mul_div_cancel hW0, Rat.mul_div_cancel hU0]

/-! ## The pieces handed over -/

/-- c = ħ = k_B = 1 with energies in GeV, so the unit of time is ħ/GeV = 6.582119569 × 10⁻²⁵ s, and a year
(365.25 days) is 4.79444 × 10³¹ of them. -/
abbrev consts : Constants ratScalars := { c := 1, hbar := 1, kB := 1, year := 4794440 * 10 ^ 25 }

/-- The charged weak current couples to the left-handed parts of the quark and lepton fields (and so to the
right-handed parts of their antiparticles) with strength g. The nucleons' couplings (g_A, g_V) are left out. -/
def weakL : Kind → Rat
  | eM | muM | nuE | nuMu | u | d => gW
  | _ => 0
def weakR : Kind → Rat
  | eP | muP | nuEbar | nuMubar | ubar | dbar => gW
  | _ => 0

abbrev quanta : Quanta ratScalars where
  Amp := Cx
  real := ofRat
  normSq := Cx.normSq
  i := I
  State := St
  szero := szero
  sadd := sadd
  ssmul := ssmul
  inner := inner
  Obs := Bool
  Outcome := Bool
  prob := fun o r s => QM.probAx o r s.spin
  after := fun o r s => ⟨s.kind, QM.eigenAx o r⟩
  spreadX := fun _ => (0 : Rat)
  spreadP := fun _ => (0 : Rat)
  fullTurn := fullTurn
  Pair := Fock
  pzero := fzero
  both := both
  swap := fswap
  PairObs := QM.Dir × Kind
  expect := fun o P => QM.totalSpin o.1 (P o.2 o.2)
  Kind := Kind
  kindOf := St.kind
  restMass := fun s => mass s.kind
  mass := mass
  charge := charge
  baryon := quarkNum
  spin2 := spin2
  anti := anti
  photon := photon
  free := free
  composite := fun k => isComposite k = true
  colourless := fun k => isColourless k = true
  quark := fun k => isQuark k = true
  carrier := fun k => isCarrier k = true
  decays := decays
  survival := fun k _ => if decays k = [] then (1 : Rat) else 0
  becomes := Becomes
  coulomb := Light.coulomb 1
  ampere := Light.ampere 1
  Wave := SR.LightWave
  waveSpeed := fun w => w.s
  weakL := weakL
  weakR := weakR
  weakStrength := gW
  strongCoupling := fun _ => (0 : Rat)
  yukawa := yukawa
  hydrogenLevel := QM.hLevel
  boundEnergy := Hydrogen.schrodingerBound
  SetA := QM.Dir
  SetB := QM.Dir
  joint := QM.joint
  square := QM.square

/-- The measured constants the sheet takes as given. The masses and couplings above are written into the kit
from the first group; only h and e enter a derived number (Q12). -/
def inputs : List Input := [
  { name := "h", quantity := "h", num := 662607015, den := 10 ^ 42, unit := "J·s",
    source := "Planck's constant, exact by definition (SI, 2019)" },
  { name := "e", quantity := "e", num := 1602176634, den := 10 ^ 28, unit := "C",
    source := "The elementary charge, exact by definition (SI, 2019)" },
  { name := "v", quantity := "v_higgs", num := 24622, den := 100, sigmaNum := 0, unit := "GeV",
    source := "The Higgs field's vacuum value (√2·G_F)^(−1/2), from the Fermi constant measured in the muon's lifetime (MuLan 2013; PDG 2024)" },
  { name := "g", quantity := "g_SU2", num := 6528, den := 10000, unit := "",
    source := "The SU(2) coupling, fixed here so that g·v/2 is the measured W mass 80.369 GeV (PDG 2024)" },
  { name := "cos_thetaW", quantity := "cos_thetaW", num := 88136, den := 100000, unit := "",
    source := "cos θ_W = m_W/m_Z on shell (PDG 2024)" },
  { name := "m_H", quantity := "m_H", num := 12520, den := 100, unit := "GeV", source := "The Higgs mass, PDG 2024" },
  { name := "m_p", quantity := "m_p", num := 93827208816, den := 10 ^ 11, unit := "GeV", source := "CODATA 2022" },
  { name := "m_n", quantity := "m_n", num := 93956542052, den := 10 ^ 11, unit := "GeV", source := "CODATA 2022" },
  { name := "m_e", quantity := "m_e", num := 51099895, den := 10 ^ 11, unit := "GeV",
    source := "CODATA 2022; the electron's Yukawa coupling is this over v" },
  { name := "m_mu", quantity := "m_mu", num := 1056583755, den := 10 ^ 10, unit := "GeV",
    source := "CODATA 2022; the muon's Yukawa coupling is this over v" },
  { name := "m_u", quantity := "m_u", num := 216, den := 10 ^ 5, unit := "GeV", source := "MS-bar mass at 2 GeV, PDG 2024" },
  { name := "m_d", quantity := "m_d", num := 470, den := 10 ^ 5, unit := "GeV", source := "MS-bar mass at 2 GeV, PDG 2024" } ]

open Formula in
/-- Q12: the flux step h/q for carriers of charge q = 2e, in units of 10⁻¹⁸ Wb. -/
def fluxFormula : Formula := .div (.mul (.input "h") (.nat (10 ^ 18))) (.mul (.nat 2) (.input "e"))

theorem q12_value :
    ∃ x : Rat, Formula.Eval (inputEnv ratScalars inputs) fluxFormula x ∧ InRange (sc := ratScalars) "Q12" x := by
  refine ⟨_, .div (.mul (.input rfl) .nat) (.mul .nat (.input rfl)) ?_, ?_⟩
  · exact ratNe _ _ (by decide +kernel)
  · exact InRange.of (1240, 2895) (by decide) (ratLe _ _ (by decide +kernel)) (ratLe _ _ (by decide +kernel))

def predictSM (k : String) : Option Int := if k = "Q12" then some 2068 else none

def model : Model :=
  { consts := some consts, kin := some SR.kin, emission := some SR.emission, quanta := some quanta,
    conserved := some conserved, thermo := some thermo, predict := predictSM }

/-! ## The targets met -/

theorem l1 : Statement .L1 model := SR.l1
theorem l2 : Statement .L2 model := SR.l2
theorem l4 : Statement .L4 model := SR.l4
theorem l5 : Statement .L5 model := SR.l5
theorem l7 : Statement .L7 model := SR.l7
theorem f1 : Statement .F1 model := SR.f1
theorem q5 : Statement .Q5 model := QM.q5
theorem q7 : Statement .Q7 model := QM.q7
theorem q10 : Statement .Q10 model := QM.q10
theorem q12 : Statement .Q12 model := by simp [Statement, NumGoal, Predicts, TId.name, range, model, predictSM]

theorem c1 : Statement .C1 model := energy_kept
theorem c2 : Statement .C2 model := momentum_kept
theorem c3 : Statement .C3 model := angmom_kept
theorem t4 : Statement .T4 model := runs_back

def eUp : St := ⟨eM, QM.eigen true⟩
def eDown : St := ⟨eM, QM.eigen false⟩
def gUp : St := ⟨photon, QM.eigen true⟩

/-- The same as `ratLe` for a strict inequality. -/
theorem ratLt (a b : Rat) (h : decide (a < b) = true) : @LT.lt ratScalars.S _ a b :=
  (of_decide_eq_true h : @LT.lt Rat _ a b)

theorem near_self (x tol : Rat) (h : 0 ≤ tol) : @Near ratScalars x x tol :=
  ⟨show x - x ≤ tol by grind, show x - x ≤ tol by grind⟩

theorem div_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem one_sub_le (t X : Rat) (ht : 0 ≤ t) (hX : 0 < X) : 1 - t / X ≤ 1 := by
  have := div_nn ht hX
  grind

/-- M1: masses are not negative; every decay in the table goes downhill in mass; a kind with no decay survives;
the neutron decays; and the proton, which has no decay, survives every time with certainty. -/
theorem m1 : Statement .M1 model := by
  show Goals.M1 consts quanta
  refine ⟨ratLt _ _ (by decide +kernel), fun k => mass_nn k, fun k ch hch => ?_, fun k hk t => ?_,
    ⟨n, [p, eM, nuEbar], by decide +kernel, by decide +kernel⟩, ⟨p, rfl, by decide +kernel, fun t ht => ?_⟩⟩
  · exact (of_decide_eq_true (List.all_eq_true.mp (decays_downhill k) ch hch) : sumQ mass ch < mass k)
  · show (if decays k = [] then (1 : Rat) else 0) = 1
    simp only [show decays k = [] from hk, ↓reduceIte]
  · have hp : decays p = [] := by decide +kernel
    show _ ≤ (if decays p = [] then (1 : Rat) else 0)
    simp only [hp, ↓reduceIte]
    exact one_sub_le t _ ht (ratLt _ _ (by decide +kernel))

/-- M5: a full turn, two turns by π that act on m = ±j/2 by e^(∓iπj/2), multiplies a half-odd-spin state by −1
and leaves a whole-spin state alone. -/
theorem m5 : Statement .M5 model := by
  show Goals.M5 quanta
  refine ⟨⟨eUp, rfl, ?_⟩, fun s h => ⟨fullTurn_odd s h, ?_⟩, fun s h => fullTurn_even s h⟩
  · intro e
    have := congrArg (fun s : St => s.spin.up.re) e
    revert this; decide +kernel
  · show fullTurn (fullTurn s) = s
    rw [fullTurn_odd s h, fullTurn_odd (ssmul (-1) s) h]
    unfold ssmul QM.ssmul
    refine St.ext' rfl ?_
    apply QM.Spinor.ext' <;> simp only <;> grind

/-- M6: two of one half-odd-spin kind in one state give the zero pair state; in different states (spin up and
spin down) they can coexist; two of one whole-spin kind have a pair state that swapping leaves alone, and two
photons can share a state. -/
theorem m6 : Statement .M6 model := by
  show Goals.M6 quanta
  refine ⟨⟨eUp, rfl, ?_⟩, fun s h => both_self_fermion s h, ⟨eUp, eDown, rfl, rfl, ?_⟩,
    fun s t hk h => ?_, ⟨gUp, rfl, ?_⟩⟩
  · intro e; have := congrArg St.kind e; revert this; decide
  · intro e
    have := congrArg (fun P : Fock => (P eM eM).ud.re) e
    revert this; decide +kernel
  · show fswap (both s t) = both s t
    rw [fswap_both]; exact both_comm_boson s t hk h
  · intro e
    have := congrArg (fun P : Fock => (P photon photon).uu.re) e
    revert this; decide +kernel

/-- M7: swapping exchanges the two particles; no total spin of two of one kind tells the orders apart; a state's
mass is its kind's; an electron up and an electron down can share a pair; and the total spin tells two photons
of helicity +1 from nothing. -/
theorem m7 : Statement .M7 model := by
  show Goals.M7 quanta
  refine ⟨fswap_both, fun (o : QM.Dir × Kind) s t _ => ?_, fun _ => rfl, ⟨eUp, eDown, ?_, rfl, ?_⟩,
    ⟨(QM.zdir, photon), both gUp gUp, fzero, ?_⟩⟩
  · show QM.totalSpin o.1 (both t s o.2 o.2) = QM.totalSpin o.1 (both s t o.2 o.2)
    rw [← fswap_both s t]
    exact QM.totalSpin_swap o.1 _
  · intro e; have := congrArg (fun s : St => s.spin.up.re) e; revert this; decide +kernel
  · intro e
    have := congrArg (fun P : Fock => (P eM eM).ud.re) e
    revert this; decide +kernel
  · show QM.totalSpin QM.zdir (both gUp gUp photon photon) ≠ QM.totalSpin QM.zdir pz
    decide +kernel

/-- M8: each kind's antikind is the other half of its field, with opposite charge and quark number, the same spin
and the same mass; the photon is neutral; and an electron and a positron can turn into two photons. -/
theorem m8 : Statement .M8 model := by
  show Goals.M8 quanta
  refine ⟨fun k => ⟨anti_anti k, charge_anti k, quarkNum_anti k, spin2_anti k⟩, fun k _ => ?_, fun k _ _ _ => ?_,
    ratEq _ _ (by decide +kernel), ⟨eM, ratNe _ _ (by decide +kernel), ratLt _ _ (by decide +kernel), annihilate⟩⟩
  · show @Near ratScalars (mass (anti k)) (mass k) (mass k / ratOfInt (10 ^ 8))
    rw [mass_anti]; exact near_self _ _ (div_nn (mass_nn k) (by decide +kernel))
  · show @Near ratScalars (mass (anti k)) (mass k) ((32 * mass k / ratOfInt (10 ^ 12) : Rat))
    rw [mass_anti]
    exact near_self _ _ (div_nn (Rat.mul_nonneg (by decide +kernel) (mass_nn k)) (by decide +kernel))

/-- The Higgs mechanism puts the Z above the W: m_Z = m_W / cos θ_W, and cos θ_W < 1 because the hypercharge
coupling g′ is not zero. -/
theorem mW_lt_mZ : mW < mZ := by decide +kernel

theorem carriers_whole : ∀ k, isCarrier k = true → spin2 k % 2 = 0 := by intro k; cases k <;> decide

/-- F4: the photon, the W and the Z are quanta of gauge fields, so spin 1; the W is charged and the Z neutral and
heavier; every carrier has whole spin; and the electron is not a carrier. -/
theorem f4 : Statement .F4 model := by
  show Goals.F4 quanta
  exact ⟨rfl, rfl, ⟨Wp, Z, rfl, rfl, rfl, rfl, ratNe _ _ (by decide +kernel), ratEq _ _ (by decide +kernel),
    ratLt _ _ (by decide +kernel), mW_lt_mZ⟩,
    carriers_whole, ⟨eM, by decide⟩⟩

theorem mass_yukawa : ∀ k, (isComposite k = false ∧ charge k ≠ 0 ∧ spin2 k = 1) → mass k = yukawa k * vev := by
  intro k; cases k <;> decide +kernel

/-- F5: the Higgs boson is neutral, spin 0, elementary and massive; each charged fermion's mass is its Yukawa
coupling times v; and the W's mass is g·v/2. -/
theorem f5 : Statement .F5 model := by
  show Goals.F5 quanta
  refine ⟨H, vev, rfl, ratEq _ _ (by decide +kernel), by decide, ratLt _ _ (by decide +kernel),
    ratLt _ _ (by decide +kernel), fun k hc hq hs => ?_, ⟨Wp, rfl, ratNe _ _ (by decide +kernel), ratEq _ _ (by decide +kernel)⟩⟩
  have hc' : isComposite k = false := by simpa using hc
  show @Near ratScalars (yukawa k * vev) (mass k) ((16 * mass k / 100 : Rat))
  rw [← mass_yukawa k ⟨hc', hq, hs⟩]
  exact near_self _ _ (div_nn (Rat.mul_nonneg (by decide +kernel) (mass_nn k)) (by decide +kernel))

/-- C4: whatever turns into whatever keeps its total charge, because every interaction term is neutral; every
decay is such a chain of vertices; an electron and a positron turn into two photons; and the electron, charged and
free, has no decay. -/
theorem c4 : Statement .C4 model := by
  show Goals.C4 quanta
  exact ⟨fun a b h => becomes_charge h, fun k ch h => decays_become k ch h,
    ⟨[eM, eP], [photon, photon], annihilate, by decide, eM, by simp, ratNe _ _ (by decide +kernel)⟩,
    ⟨eM, rfl, ratNe _ _ (by decide +kernel), by decide +kernel⟩⟩

/-- Q1: measure an electron's spin along z and get up; it repeats for sure. Measure along n in between and get +1;
then z gives up again only with chance 9/25. -/
theorem q1 : Statement .Q1 model := by
  show Goals.Q1 quanta
  refine ⟨true, false, true, true, eUp, ?_, ?_, ?_, ?_⟩
  · show (0 : Rat) < normSq (QM.inner (QM.eigen true) (QM.eigen true)); rw [QM.inner_up]; decide +kernel
  · show normSq (QM.inner (QM.eigen true) (QM.eigen true)) = (1 : Rat); rw [QM.inner_up]; decide +kernel
  · show (0 : Rat) < normSq (QM.inner QM.tilted (QM.eigen true)); unfold QM.tilted QM.p QM.q; decide +kernel
  · show QM.prob true QM.tilted < 1; rw [QM.prob_tilted]; exact QM.pp_between.2

def pathA : St := ⟨eM, ⟨1, 1⟩⟩
def pathB : St := ⟨eM, ⟨-1, 1⟩⟩

/-- Q2: an electron's two paths, amplitudes (1, 1) and (−1, 1), each reach the "up" detector; together they give
it a dark fringe, and the "down" detector still clicks. -/
theorem q2 : Statement .Q2 model := by
  show Goals.Q2 quanta
  refine ⟨true, true, false, pathA, pathB, ?_, ?_, ?_, ?_⟩
  · show (0:Rat) < normSq (QM.inner (QM.eigen true) pathA.spin); rw [QM.inner_up]; decide +kernel
  · show (0:Rat) < normSq (QM.inner (QM.eigen true) pathB.spin); rw [QM.inner_up]; decide +kernel
  · show normSq (QM.inner (QM.eigen true) (QM.sadd pathA.spin pathB.spin)) = (0:Rat); rw [QM.inner_up]; decide +kernel
  · show (0:Rat) < normSq (QM.inner (QM.eigen false) (QM.sadd pathA.spin pathB.spin)); rw [QM.inner_down]
    decide +kernel

/-- Q3: rates are squared sizes of amplitudes that add (the Born rule), so the three-path term is exactly zero. -/
theorem q3 : Statement .Q3 model := by
  show Goals.Q3 quanta
  refine ⟨fun (o r : Bool) (a b c : St) x y z hx _ hy _ hz _ => ?_, q2⟩
  refine QM.tol_ok _ x y z ?_ hx hy hz
  show normSq (QM.inner (QM.eigenAx o r) (QM.sadd (QM.sadd a.spin b.spin) c.spin))
      - normSq (QM.inner (QM.eigenAx o r) (QM.sadd a.spin b.spin))
      - normSq (QM.inner (QM.eigenAx o r) (QM.sadd a.spin c.spin))
      - normSq (QM.inner (QM.eigenAx o r) (QM.sadd b.spin c.spin))
      + normSq (QM.inner (QM.eigenAx o r) a.spin) + normSq (QM.inner (QM.eigenAx o r) b.spin)
      + normSq (QM.inner (QM.eigenAx o r) c.spin) = (0:Rat)
  simp only [QM.inner_add]
  exact QM.third_zero _ _ _

end SM

def standardModel : Theory := {
  name := "The Standard Model (quantum field theory)",
  domains := [.particles, .quantum, .light, .motion],
  about := "The Standard Model of particle physics on its own: a relativistic quantum field theory in flat spacetime, with no gravity. Proved in Lean from the theory's structure: its particle kinds, its interaction terms (charge and baryon number kept by every chain of vertices, so the proton and the electron are stable), the Higgs mechanism's masses, anticommuting fermion fields, antiparticles, and a relativistic collision for the conservation laws; flat-spacetime and non-relativistic results reuse the special relativity and quantum mechanics proofs, as the theory's limits. Decay rates, running couplings and confinement need its dynamics, which a rigorous interacting field theory in four dimensions would give and nobody has built. Its inputs (masses, couplings, three generations) are forced fits. Sources: Weinberg, The Quantum Theory of Fields; Peskin and Schroeder (1995); the Particle Data Group's Review of Particle Physics (2024).",
  model := SM.model, inputs := SM.inputs,
  met := [⟨.M1, SM.m1⟩, ⟨.M5, SM.m5⟩, ⟨.M6, SM.m6⟩, ⟨.M7, SM.m7⟩, ⟨.M8, SM.m8⟩, ⟨.F1, SM.f1⟩, ⟨.F4, SM.f4⟩,
    ⟨.F5, SM.f5⟩, ⟨.L1, SM.l1⟩, ⟨.L2, SM.l2⟩, ⟨.L4, SM.l4⟩, ⟨.L5, SM.l5⟩, ⟨.L7, SM.l7⟩, ⟨.Q1, SM.q1⟩,
    ⟨.Q2, SM.q2⟩, ⟨.Q3, SM.q3⟩, ⟨.Q5, SM.q5⟩, ⟨.Q7, SM.q7⟩, ⟨.Q10, SM.q10⟩, ⟨.Q12, SM.q12⟩, ⟨.T4, SM.t4⟩,
    ⟨.C1, SM.c1⟩, ⟨.C2, SM.c2⟩, ⟨.C3, SM.c3⟩, ⟨.C4, SM.c4⟩],
  derived := [
    { key := "Q12", formula := SM.fluxFormula, note := "h/2e, in units of 10⁻¹⁸ Wb", proof := Derived.atDeclared SM.q12_value } ],
  answers := [
  { id := "M1", evidence := .proved, proofs := [``SM.m1, ``SM.proton_stable, ``SM.becomes_quark, ``SM.electron_stable, ``SM.decays_downhill],
    note := "Proved from the interaction terms. Every term has as many quark lines in as out, so quark number (three times baryon number) is kept by every chain of vertices, and every term is neutral, so charge is kept; Lean checks that whatever a proton turns into, if every product is a colour singlet, weighs at least the proton (the lightest free kind with quark number is the proton), and likewise for the electron and charge. So neither has a decay, and the sheet's survival for them is 1 at every time. The neutron decays (n → p e⁻ ν̄ₑ, through d → u W⁻), and every decay in the table is a chain of vertices going downhill in mass. That only colour singlets are free is the confinement hypothesis (M10), and baryon number is an accidental symmetry of the terms: the theory's sphaleron processes break it, unobservably slowly at today's energies."
    origin := "Weinberg, The Quantum Theory of Fields (1995–96); Weyl (1929); Stueckelberg (1938)" },
  { id := "M2", evidence := .established,
    note := "Decay rates are computed from the couplings (the muon's from the Fermi constant); exponential decay is the standard approximation (Weisskopf and Wigner). Not in Lean: this sheet's numbers are the rationals, which have no exponential, and it hands over survival only for kinds that never decay (1 throughout), with decaying kinds marked 0 as unmodelled. A decay rate from the vertices (the Fermi theory's Γ ∝ G_F² m⁵) on the reals is what stands in the way."
    origin := "Weisskopf and Wigner (1930); Particle Data Group, Review of Particle Physics (2024)" },
  { id := "M4", evidence := .forcedFit,
    note := "Hypercharges are chosen to match; anomaly cancellation ties them together (formalized in Physlib, on Mathlib, not used here).",
    origin := "Bouchiat, Iliopoulos and Meyer (1972)" },
  { id := "M5", evidence := .proved, proofs := [``SM.m5, ``SM.fullTurn_odd, ``SM.fullTurn_even],
    note := "Proved for every kind's one-particle states: a turn by π about z acts on m = ±j/2 by (∓i)^j, as the Lorentz group's representation of spin j/2 gives it, so a full turn multiplies an electron's (or any half-odd-spin kind's) state by −1, two full turns restore it, and a photon's or Higgs's state is left alone. That the turn acts through half its angle for spinors is the representation theory, written into the kit's turn."
    origin := "Dirac (1928); Wigner (1939)" },
  { id := "M6", evidence := .proved, proofs := [``SM.m6, ``SM.both_self_fermion, ``SM.fswap_both, ``SM.both_comm_boson],
    note := "Proved for two-particle Fock states: a pair of one kind in one state gets the exchange sign −1 when the spin is half-odd, so two electrons in one state give the zero state, while up and down can share; two photons in one state are allowed and swapping leaves them alone. The sign is the one the field theory's anticommuting fermion fields give; why half-odd spin goes with anticommuting fields is the spin–statistics theorem, proved in axiomatic field theory (Pauli; Streater and Wightman) and not in Lean, so the sign is written in."
    origin := "Pauli (1940); Streater and Wightman, PCT, Spin and Statistics, and All That (1964)" },
  { id := "M7", evidence := .proved, proofs := [``SM.m7, ``SM.fswap_both],
    note := "Proved for two-particle Fock states: swapping exchanges the two particles; the pair observables (total spin of two of one kind along any direction) give the same either way round; every state's mass is its kind's, since particles are quanta of one field. An electron up and one down share a pair, and the total spin tells two photons of helicity +1 from nothing."
    origin := "Weinberg, The Quantum Theory of Fields (1995–96)" },
  { id := "M8", evidence := .proved, proofs := [``SM.m8, ``SM.mass_anti, ``SM.charge_anti, ``SM.becomes_conj, ``SM.annihilate],
    note := "Proved: each kind's antikind is the other half of its field, with opposite charge and quark number, the same spin, and the same mass, because a field and its conjugate share one mass term (exactly, which the CPT theorem guarantees in general; the theorem itself is not in Lean). The photon is its own antiparticle and neutral, and Lean checks that an electron and a positron turn into two photons by two QED vertices. Because the Lagrangian is Hermitian, every process has its CP-conjugate, which gives the antiparticles' decays."
    origin := "Dirac (1931); Lüders (1954); Pauli (1955)" },
  { id := "M9", evidence := .forcedFit,
    note := "Three generations are put in by hand.",
    origin := "Kobayashi and Maskawa (1973)" },
  { id := "M10", evidence := .established,
    note := "Lattice QCD shows confinement numerically; a proof is the open Yang–Mills mass-gap problem. The kit hands over which kinds are free (the colour singlets: everything but quarks and gluons), and that is the confinement hypothesis written in, not derived, so the target is not claimed. The charges themselves would pass (quarks 2/3 and −1/3, in thirds of e)."
    origin := "Wilson (1974); Jaffe and Witten, Clay problem statement (2000)" },
  { id := "M11", evidence := .partly,
    note := "The electron is pointlike; lattice QCD gives the proton's radius to a few per cent, not to the measured precision.",
    origin := "Djukanovic et al. (2024)" },
  { id := "M12", evidence := .ruledOut,
    note := "Its CP violation and electroweak transition give far too little matter excess.",
    origin := "Sakharov (1967); Gavela et al. (1994)" },
  { id := "M14", evidence := .input,
    note := "As first written the theory has massless neutrinos that never change kind, which this result rules out. With neutrino masses and mixing added, as is now usual, the mixing angles and mass gaps are measured inputs and the theory does not predict them.",
    origin := "Pontecorvo (1957); SNO Collaboration (2005)" },
  { id := "F1", evidence := .proved, proofs := [``SM.f1],
    note := "QED at long range and low energy is Maxwell's theory: the Coulomb force, Ampère's force and light as the same field's wave. The Standard Model's spacetime is Minkowski's, so this is special relativity's own result; the kit and proof are the special relativity sheet's, reused as they stand."
    origin := "Feynman (1949); Weinberg, The Quantum Theory of Fields (1995–96)" },
  { id := "F2", evidence := .forcedFit,
    note := "Only left-handed fields are given weak charge: chosen to match Wu's experiment.",
    origin := "Lee and Yang (1956); Weinberg (1967)" },
  { id := "F3", evidence := .established,
    note := "Asymptotic freedom is computed; binding at long range comes from lattice QCD. Not in Lean: the running coupling α_s(Q) = 1/(b₀ ln(Q²/Λ²)) needs a logarithm, which the rationals lack, and binding at long range is confinement (M10). The kit's strong coupling is a placeholder 0."
    origin := "Gross and Wilczek (1973); Politzer (1973)" },
  { id := "F4", evidence := .proved, proofs := [``SM.f4, ``SM.mW_lt_mZ, ``SM.carriers_whole],
    note := "Proved: the photon, W, Z and gluon are quanta of gauge fields, spin 1 by construction; the W is charged, the Z neutral, and the Higgs mechanism makes m_W = g·v/2 and m_Z = m_W/cos θ_W, heavier because cos θ_W = g/√(g² + g′²) < 1 when the hypercharge coupling g′ is not zero. g, v and cos θ_W are measured inputs."
    origin := "Yang and Mills (1954); Glashow (1961); Weinberg (1967); Salam (1968)" },
  { id := "F5", evidence := .proved, proofs := [``SM.f5, ``SM.mass_yukawa],
    note := "Proved: the Higgs boson is neutral, spin 0, elementary and massive; Lean checks that every charged spin-½ kind that is not composite gets its mass as its Yukawa coupling times v, and the W its mass as g·v/2. The couplings are inputs (fitted to the masses), so, as the goal says, this is close to a definition until the kit has decay rates; the Higgs mass is an input too."
    origin := "Englert and Brout (1964); Higgs (1964); ATLAS and CMS (2012)" },
  { id := "F6", evidence := .input,
    note := "One complex phase in the quark mixing matrix breaks the symmetry. The theory holds the effect, and the phase's size is a measured input, so the number is not predicted.",
    origin := "Kobayashi and Maskawa (1973)" },
  { id := "G1", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "G2", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "G3", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "G4", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "G5", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "G6", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "G7", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "G8", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "G9", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "G10", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "G11", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "G13", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "G14", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "L1", evidence := .proved, proofs := [``SM.l1],
    note := "The Standard Model's spacetime is Minkowski's, so this is special relativity's own result; the kit and proof are the special relativity sheet's, reused as they stand."
    origin := "Weinberg, The Quantum Theory of Fields (1995–96); Bondi, Relativity and Common Sense (1964)" },
  { id := "L2", evidence := .proved, proofs := [``SM.l2],
    note := "The fields carry representations of the Poincaré group, so boosts keep the interval. The Standard Model's spacetime is Minkowski's, so this is special relativity's own result; the kit and proof are the special relativity sheet's, reused as they stand."
    origin := "Wigner (1939)" },
  { id := "L3", evidence := .forcedFit,
    note := "Three space directions and one time are put in." },
  { id := "L4", evidence := .proved, proofs := [``SM.l4],
    note := "Microcausality (fields commute outside the light cone) is the field theory's form of this; the proof on a line is special relativity's. The Standard Model's spacetime is Minkowski's, so this is special relativity's own result; the kit and proof are the special relativity sheet's, reused as they stand."
    origin := "Streater and Wightman (1964)" },
  { id := "L5", evidence := .proved, proofs := [``SM.l5],
    note := "Unstable particles' lifetimes stretch as computed (muons in storage rings). The Standard Model's spacetime is Minkowski's, so this is special relativity's own result; the kit and proof are the special relativity sheet's, reused as they stand."
    origin := "Bailey et al. (1977)" },
  { id := "L7", evidence := .proved, proofs := [``SM.l7],
    note := "A bound system's mass is its total energy over c², so a nucleus that gives off gamma rays of energy E loses mass E/c². The Standard Model's spacetime is Minkowski's, so this is special relativity's own result; the kit and proof are the special relativity sheet's, reused as they stand."
    origin := "Einstein (1905)" },
  { id := "Q1", evidence := .proved, proofs := [``SM.q1],
    note := "Proved for one electron's spin, a state of this sheet's kit: up along z repeats for sure; after +1 along n = (24/25, 0, −7/25) (chance 9/25), z gives up again only with chance 9/25. The non-relativistic limit: for an electron's spin, or a pair of them, the field theory's one- and two-particle states reduce to quantum mechanics' two-level ones (the proof follows the quantum mechanics sheet's)."
    origin := "Born and Jordan (1925); Stern and Gerlach (1922); Dirac (1930)" },
  { id := "Q2", evidence := .proved, proofs := [``SM.q2],
    note := "Proved for one electron's two paths, amplitudes (1, 1) and (−1, 1): each reaches the \"up\" detector, together they give it a dark fringe, and the \"down\" detector still clicks. Superposition is a starting rule; the proof follows the quantum mechanics sheet's for this sheet's electron states."
    origin := "Dirac (1930)" },
  { id := "Q3", evidence := .proved, proofs := [``SM.q3],
    note := "The Born rule is a starting postulate, used as the definition of the odds: a chance is the squared size of an amplitude, and amplitudes add, so the three-path term is exactly zero; pairs do interfere (Q2). Proved for this sheet's one-particle states, following the quantum mechanics sheet."
    origin := "Born (1926)" },
  { id := "Q5", evidence := .proved, proofs := [``SM.q5],
    note := "Tsirelson's 2√2 for a spin pair in the singlet state, and no signalling. The non-relativistic limit: for an electron's spin, or a pair of them, the field theory's one- and two-particle states reduce to quantum mechanics' two-level ones, and the proof is the quantum mechanics sheet's, reused."
    origin := "Tsirelson (1980)" },
  { id := "Q6", evidence := .partly,
    note := "The projection rule is assumed; how one result comes about is open.",
    origin := "von Neumann (1932)" },
  { id := "Q7", evidence := .proved, proofs := [``SM.q7],
    note := "Hydrogen's levels from Schrödinger's equation for the Coulomb potential: −1/(2n²) in atomic units. The non-relativistic limit: for an electron's spin, or a pair of them, the field theory's one- and two-particle states reduce to quantum mechanics' two-level ones, and the proof is the quantum mechanics sheet's, reused. The Dirac equation and QED corrections (fine structure, the Lamb shift) move the levels by parts in 10⁵ and less, inside the goal's window; they are not in Lean."
    origin := "Dirac (1928); Lamb and Retherford (1947); CODATA 2022" },
  { id := "Q8", evidence := .established,
    note := "QED gives g/2 to about a part in 10¹² given α, taken from another measurement. Not in Lean: the series in α/π needs its four- and five-loop coefficients (computed numerically, Aoyama, Kinoshita and Nio) as inputs, and with α from rubidium recoil the result's last digits depend on that α to within the goal's window, so a proof would mostly be the inputs written in."
    origin := "Schwinger (1948); Aoyama, Kinoshita and Nio (2019)" },
  { id := "Q9", evidence := .established,
    note := "Follows from the commutator. Not in Lean: it needs position and momentum wave functions (Gaussians, with the exponential the rationals lack); the kit's spreads are placeholders 0, so the target is not claimed."
    origin := "Kennard (1927); Robertson (1929)" },
  { id := "Q10", evidence := .proved, proofs := [``SM.q10],
    note := "Six for two two-level systems in the singlet state, Peres and Mermin's square. The non-relativistic limit: for an electron's spin, or a pair of them, the field theory's one- and two-particle states reduce to quantum mechanics' two-level ones, and the proof is the quantum mechanics sheet's, reused."
    origin := "Kochen and Specker (1967); Cabello (2008)" },
  { id := "Q11", evidence := .established,
    note := "True given inputs. QED, the weak force and the strong force each add a part; the strong part can't be computed from first principles on paper and depends on which hadronic input is used. With lattice QCD the total agrees with the measurement (the 2025 White Paper); with the older electron–positron cross-section data it sat lower. Not in Lean: the hadronic part would have to be an input, which writes most of the answer in."
    origin := "Aoyama et al., Physics Reports 887 (2020); Aliberti et al., the 2025 White Paper update" },
  { id := "Q12", evidence := .proved, value := some 2068, proofs := [``SM.q12_value, ``SM.q12],
    note := "2067.83 × 10⁻¹⁸ Wb, worked out as h/2e from the declared h and e and proved to lie in the measured window. That the carriers are electron pairs (charge 2e) is written in, from the pairing theory of superconductors; the many-body argument, in the theory's non-relativistic limit, is not in Lean."
    origin := "Bardeen, Cooper and Schrieffer (1957); Deaver and Fairbank (1961); Doll and Näbauer (1961)" },
  { id := "T2", evidence := .partly,
    note := "Statistical mechanics of the fields gives it from a low-entropy start it doesn't explain." },
  { id := "T3", evidence := .established,
    note := "Landauer's bound from quantum statistical mechanics. Not met here: thermodynamics is outside this sheet's domains, and the bound k_B T ln 2 needs a logarithm the rationals lack."
    origin := "Landauer (1961)" },
  { id := "T4", evidence := .proved, proofs := [``SM.t4, ``SM.collision_undone],
    note := "Proved for two bodies that collide elastically, head-on, in special relativity: the collision is a reflection in the frame where the pair is at rest, and running the motion for −1 undoes a unit of it, collision included (Lean also checks that reflecting the outgoing pair again gives back the incoming one). In the full theory the S-matrix is unitary by construction; a scattering of two quanta is its simplest case. The weak force breaks time-reversal symmetry slightly, but evolution stays reversible."
    origin := "Weinberg, The Quantum Theory of Fields (1995–96)" },
  { id := "T5", evidence := .established,
    note := "Through quantum mechanics: lattice vibrations come in quanta (Einstein, Debye). Not in Lean: the heat capacity's Einstein or Debye function needs the exponential, which the rationals lack."
    origin := "Einstein (1907); Debye (1912)" },
  { id := "C1", evidence := .proved, proofs := [``SM.c1, ``SM.total_energy, ``SM.Sys.out_massSq],
    note := "Proved for two bodies colliding elastically head-on, as in a scattering of two quanta at low energy: the total energy (rest energy included) is kept through the collision while each body's changes (5/4 to 41/40 for the light body in the example), and each body keeps its mass. In the full theory it follows from time-translation symmetry."
    origin := "Noether (1918); Weinberg, The Quantum Theory of Fields (1995–96)" },
  { id := "C2", evidence := .proved, proofs := [``SM.c2, ``SM.total_momentum],
    note := "Proved for the same collision: the total momentum is kept while each body's changes (3/4 to −9/40 for the light body). In the full theory it follows from space-translation symmetry."
    origin := "Noether (1918)" },
  { id := "C3", evidence := .proved, proofs := [``SM.c3, ``SM.total_momentum],
    note := "Proved for the same collision, along a line at height y from the origin: each body's angular momentum −y·p changes in the collision and the total is kept. A thin case: with both bodies on one line it follows from momentum kept; spin and orbital angular momentum together need the rotation group's full representation. In the full theory it follows from rotation symmetry."
    origin := "Noether (1918)" },
  { id := "C4", evidence := .proved, proofs := [``SM.c4, ``SM.becomes_charge, ``SM.terms_neutral, ``SM.decays_become],
    note := "Proved from the interaction terms: every term of the Lagrangian is neutral (the U(1) gauge symmetry), so every chain of vertices keeps the total charge; every decay in the table is such a chain; an electron and a positron turn into two photons; and the electron, charged and free, has no decay."
    origin := "Noether (1918); Weyl (1929)" },
  { id := "K1", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "K2", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "K3", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "K4", evidence := .unproven,
    note := "Its nuclear rates give about 25% helium once the expansion history is supplied by general relativity.",
    origin := "Cyburt, Fields, Olive and Yeh (2016)" },
  { id := "K5", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "K6", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "K7", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "N1", evidence := .input,
    note := "α is a measured input.",
    origin := "Particle Data Group, Review of Particle Physics (2024)" },
  { id := "N2", evidence := .input,
    note := "The electron's mass is an input; lattice QCD gives the proton's to under a per cent from fitted inputs, far short of the measured precision.",
    origin := "Dürr et al. (2008); Borsanyi et al. (2015)" },
  { id := "N3", evidence := .input,
    note := "Both masses are inputs.",
    origin := "Particle Data Group, Review of Particle Physics (2024)" },
  { id := "N4", evidence := .notYet,
    note := "Says nothing about this: gravity and the universe as a whole are outside the theory." },
  { id := "N5", evidence := .notYet,
    note := "Without gravity the vacuum's energy has no effect; estimates of it are about 10¹²⁰ too large once gravity is added.",
    origin := "Weinberg (1989)" },
  { id := "N6", evidence := .input,
    note := "The Higgs mass is a free parameter, fixed by measurement.",
    origin := "Particle Data Group, Review of Particle Physics (2024)" }
] }

end Theories
