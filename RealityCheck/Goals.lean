import RealityCheck.Model

/-!
# Reality Check: the goal behind each target

One Lean statement per target, about the pieces a theory hands over (`RealityCheck/Model.lean`). A theory meets a
target by proving its statement for its own model; the proof's type is checked by Lean, so a theorem about
anything else is rejected when the answer sheet compiles.

Two kinds of goal:

- **Statements** about the theory's pieces, such as "c added to any slower speed gives c" (L1).
- **Numbers**: the theory predicts a whole number, in the unit the target names, and the goal is that it lies in
  the measured range. The range is data, read off the experiment (or fitted through another theory, as the
  target's `via` says).

Lean checks that a proof proves the statement. It can't check that a predicted number was derived rather than
written in by hand, or that a theory's pieces are its real ones: readers judge those from the theory's
definitions and its evidence label (a hand-chosen number is a forced fit).

Every goal for a kit the model leaves out is `False`.
-/

namespace RealityCheck

/-- Target ids, one per target, for typed answers. -/
inductive TId where
  | M1 | M2 | M3 | M4 | M5 | M6 | M7 | M8 | M9 | M10 | M11 | M12
  | F1 | F2 | F3 | F4 | F5
  | G1 | G2 | G3 | G4 | G5 | G6 | G7 | G8 | G9
  | L1 | L2 | L3 | L4 | L5 | L6
  | Q1 | Q2 | Q3 | Q4 | Q5 | Q6 | Q7 | Q8 | Q9
  | T1 | T2 | T3 | T4
  | C1 | C2 | C3 | C4
  | K1 | K2 | K3 | K4 | K5 | K6
  | N1 | N2 | N3 | N4 | N5
  deriving DecidableEq, Repr, Inhabited

def TId.name : TId → String
  | .M1 => "M1"
  | .M2 => "M2"
  | .M3 => "M3"
  | .M4 => "M4"
  | .M5 => "M5"
  | .M6 => "M6"
  | .M7 => "M7"
  | .M8 => "M8"
  | .M9 => "M9"
  | .M10 => "M10"
  | .M11 => "M11"
  | .M12 => "M12"
  | .F1 => "F1"
  | .F2 => "F2"
  | .F3 => "F3"
  | .F4 => "F4"
  | .F5 => "F5"
  | .G1 => "G1"
  | .G2 => "G2"
  | .G3 => "G3"
  | .G4 => "G4"
  | .G5 => "G5"
  | .G6 => "G6"
  | .G7 => "G7"
  | .G8 => "G8"
  | .G9 => "G9"
  | .L1 => "L1"
  | .L2 => "L2"
  | .L3 => "L3"
  | .L4 => "L4"
  | .L5 => "L5"
  | .L6 => "L6"
  | .Q1 => "Q1"
  | .Q2 => "Q2"
  | .Q3 => "Q3"
  | .Q4 => "Q4"
  | .Q5 => "Q5"
  | .Q6 => "Q6"
  | .Q7 => "Q7"
  | .Q8 => "Q8"
  | .Q9 => "Q9"
  | .T1 => "T1"
  | .T2 => "T2"
  | .T3 => "T3"
  | .T4 => "T4"
  | .C1 => "C1"
  | .C2 => "C2"
  | .C3 => "C3"
  | .C4 => "C4"
  | .K1 => "K1"
  | .K2 => "K2"
  | .K3 => "K3"
  | .K4 => "K4"
  | .K5 => "K5"
  | .K6 => "K6"
  | .N1 => "N1"
  | .N2 => "N2"
  | .N3 => "N3"
  | .N4 => "N4"
  | .N5 => "N5"

/-! ## Measured ranges (whole numbers in the unit each target names; about two standard deviations) -/

def range : TId → Int × Int
  | .M12 => (604, 620)
  | .F5 => (12491, 12559)
  | .G3 => (1750800, 1751500)
  | .G4 => (4290, 4306)
  | .G6 => (-2406, -2390)
  | .G8 => (228, 516)
  | .G9 => (144, 156)
  | .Q4 => (7661, 8486)   -- not a measured spread: from the real-amplitude bound to 6√2
  | .Q7 => (13598, 13599)
  | .Q8 => (100115965218033, 100115965218085)
  | .K4 => (2390, 2510)
  | .K6 => (-40, 45)
  | .N1 => (137035999000, 137035999300)
  | .N2 => (183615267321, 183615267365)
  | .N3 => (2067682738, 2067682922)
  | .N4 => (8090, 8096)
  | .N5 => (200, 400)
  | _ => (0, 0)

/-- M11 has two numbers: the electron's size bound and the proton's charge radius. -/
def electronSizeRange : Int × Int := (0, 1000)
def protonRadiusRange : Int × Int := (8400, 8417)

/-- The theory predicts, under `key`, a whole number inside `[lo, hi]`. -/
def Predicts (m : Model) (key : String) (r : Int × Int) : Prop :=
  match m.predict key with
  | some x => r.1 ≤ x ∧ x ≤ r.2
  | none => False

/-- The number goal of a target with one predicted number, keyed by its id. -/
def NumGoal (i : TId) (m : Model) : Prop := Predicts m i.name (range i)

namespace Goals

section
variable {sc : Scalars}

/-! ## Matter and particles -/

/-- M1. Decays conserve charge and baryon number, and some kind carries charge and some kind carries baryon number
(so the rule isn't empty). Observation bounds the electron's and proton's lifetimes from below rather than showing
they never decay, so the goal doesn't ask for kinds with no decay at all. -/
def M1 (q : Quanta sc) : Prop :=
  (∀ k ch, ch ∈ q.decays k → (ch.map q.charge).sum = q.charge k ∧ (ch.map q.baryon).sum = q.baryon k) ∧
  (∃ k, q.charge k ≠ 0) ∧ (∃ k, q.baryon k ≠ 0)

/-- M2. Some kind decays, and every kind that can decay has a survival chance with S(0) = 1,
S(t + s) = S(t)·S(s) and S(t) < 1 for some t: exponential decay with one rate per kind. -/
def M2 (q : Quanta sc) : Prop :=
  (∃ k, q.decays k ≠ []) ∧
  ∀ k, q.decays k ≠ [] →
    q.survival k 0 = 1 ∧ (∀ t s, 0 ≤ t → 0 ≤ s → q.survival k (t + s) = q.survival k t * q.survival k s) ∧
    ∃ t, 0 < t ∧ q.survival k t < 1

/-- M3. Rest mass depends only on kind, and not every kind has the same mass. -/
def M3 (q : Quanta sc) : Prop :=
  (∀ s t, q.kindOf s = q.kindOf t → q.restMass s = q.restMass t) ∧ ∃ s t, q.restMass s ≠ q.restMass t

/-- M4. There is a unit charge e: every charge is a whole multiple of e/3, every kind that can exist alone has a
whole multiple of e, and some kind's charge is not a whole multiple of e. -/
def M4 (q : Quanta sc) : Prop :=
  ∃ e : sc.S, 0 < e ∧ (∀ k, ∃ n : Int, 3 * q.charge k = ofInt n * e) ∧
    (∀ k, q.free k → ∃ n : Int, q.charge k = ofInt n * e) ∧ ∃ k, ∀ n : Int, q.charge k ≠ ofInt n * e

/-- M5. A full turn multiplies every half-odd-spin state by −1, two full turns bring it back, and such a state
exists that −1 changes. -/
def M5 (q : Quanta sc) : Prop :=
  (∃ s, q.spin2 (q.kindOf s) % 2 = 1 ∧ q.ssmul (-1) s ≠ s) ∧
  ∀ s, q.spin2 (q.kindOf s) % 2 = 1 → q.fullTurn s = q.ssmul (-1) s ∧ q.fullTurn (q.fullTurn s) = s

/-- M6. Two identical half-odd-spin particles can't share a state (the pair state is zero), and two particles of
one whole-spin kind have a symmetric pair state. -/
def M6 (q : Quanta sc) : Prop :=
  (∃ s, q.spin2 (q.kindOf s) % 2 = 1 ∧ s ≠ q.szero) ∧
  (∀ s, q.spin2 (q.kindOf s) % 2 = 1 → q.both s s = q.pzero) ∧
  ∀ s t, q.kindOf s = q.kindOf t → q.spin2 (q.kindOf s) % 2 = 0 → q.swap (q.both s t) = q.both s t

/-- M7. Every observable gives the same value after swapping two particles, and observables are not all
constant. -/
def M7 (q : Quanta sc) : Prop :=
  (∀ o p, q.expect o (q.swap p) = q.expect o p) ∧ ∃ o p p', q.expect o p ≠ q.expect o p'

/-- M8. Every kind has an antikind of equal mass and opposite charge (and the antikind's antikind is itself), the
photon is massless and neutral, and some charged particle and its antiparticle can turn into two photons. -/
def M8 (q : Quanta sc) : Prop :=
  (∀ k, q.mass (q.anti k) = q.mass k ∧ q.charge (q.anti k) = -q.charge k ∧ q.anti (q.anti k) = k) ∧
  q.mass q.photon = 0 ∧ q.charge q.photon = 0 ∧
  ∃ k, q.charge k ≠ 0 ∧ q.becomes [k, q.anti k] [q.photon, q.photon]

/-- M9. Three charged kinds differ only in mass (the electron, muon and tau): same nonzero charge, spin ½, baryon
number 0, colourless and the same weak charge, with three different masses, and every kind with that charge, spin
½, baryon number 0 and no colour is one of them. A kind here is the whole particle, both handednesses together. -/
def M9 (q : Quanta sc) : Prop :=
  ∃ e μ τ : q.Kind,
    q.charge e ≠ 0 ∧ q.charge μ = q.charge e ∧ q.charge τ = q.charge e ∧
    q.spin2 e = 1 ∧ q.spin2 μ = 1 ∧ q.spin2 τ = 1 ∧
    q.baryon e = 0 ∧ q.baryon μ = 0 ∧ q.baryon τ = 0 ∧
    q.colourless e ∧ q.colourless μ ∧ q.colourless τ ∧
    q.weakCharge μ = q.weakCharge e ∧ q.weakCharge τ = q.weakCharge e ∧
    q.mass e ≠ q.mass μ ∧ q.mass μ ≠ q.mass τ ∧ q.mass e ≠ q.mass τ ∧
    ∀ k, q.charge k = q.charge e → q.spin2 k = 1 → q.baryon k = 0 → q.colourless k → k = e ∨ k = μ ∨ k = τ

/-- M10. Every kind that can exist alone is colourless, some quark kind is not, and the energy to pull a quark
pair apart passes any bound. -/
def M10 (q : Quanta sc) : Prop :=
  (∀ k, q.free k → q.colourless k) ∧ (∃ k, q.quark k ∧ ¬ q.colourless k) ∧
  ∀ E, ∃ r, 0 < r ∧ E < q.separationEnergy r

/-! ## Forces -/

/-- F1. At long range the electric force goes as k·q₁q₂/r² for some k > 0, and the field's waves exist and all
move at c. -/
def F1 (cs : Constants sc) (q : Quanta sc) : Prop :=
  (∃ ke : sc.S, 0 < ke ∧ ∀ ε, 0 < ε → ∃ R, ∀ q₁ q₂ r, R ≤ r →
    Near (q.coulomb q₁ q₂ r * (r * r)) (ke * q₁ * q₂) (ε * (ke * (q₁ * q₁ + q₂ * q₂)))) ∧
  (∃ _w : q.Wave, True) ∧ ∀ w, q.waveSpeed w = cs.c

/-- F2. The weak force acts only on left-handed states: right-handed kinds have no weak charge, and some
left-handed kind has one. -/
def F2 (q : Quanta sc) : Prop :=
  (∀ k, q.rightHanded k → q.weakCharge k = 0) ∧ ∃ k, q.leftHanded k ∧ q.weakCharge k ≠ 0

/-- F3. The strong coupling is positive and shrinks as the energy grows (so it is weak at short distance and strong
at long distance). -/
def F3 (q : Quanta sc) : Prop :=
  (∀ μ, 0 < μ → 0 < q.strongCoupling μ) ∧ ∀ μ ν, 0 < μ → μ < ν → q.strongCoupling ν < q.strongCoupling μ

/-- F4. Force carriers exist, the photon is one, and every carrier has spin 1. -/
def F4 (q : Quanta sc) : Prop :=
  q.carrier q.photon ∧ ∀ k, q.carrier k → q.spin2 k = 2

/-- F5. A spin-0 kind exists, its predicted mass lies in the measured range (in units of 10 MeV), and every
spin-½ kind's mass is its coupling times one shared value v > 0. -/
def F5 (m : Model) (q : Quanta sc) : Prop :=
  (∃ h, q.spin2 h = 0) ∧ NumGoal .F5 m ∧ ∃ v : sc.S, 0 < v ∧ ∀ k, q.spin2 k = 1 → q.yukawa k * v = q.mass k

/-! ## Gravity -/

/-- G1. Bodies of different makeup exist, and every body falls along the same path from the same start. -/
def G1 (g : Gravity sc) : Prop :=
  (∃ b₁ b₂ : g.Body, b₁ ≠ b₂) ∧ ∀ b₁ b₂ s, g.fall b₁ s = g.fall b₂ s

/-- G2. At long range the pull goes as G·m₁m₂/r² for some G > 0. -/
def G2 (g : Gravity sc) : Prop :=
  ∃ G : sc.S, 0 < G ∧ ∀ ε, 0 < ε → ∃ R, ∀ m₁ m₂ r, 0 < m₁ → 0 < m₂ → R ≤ r →
    Near (g.pull m₁ m₂ r * (r * r)) (G * m₁ * m₂) (ε * G * m₁ * m₂)

/-- G5. Clock rates at two places differ by the potential difference over c², up to second order in the
potentials, and the potential is not the same everywhere. -/
def G5 (cs : Constants sc) (g : Gravity sc) : Prop :=
  (∃ p p', g.potential p ≠ g.potential p') ∧
  ∃ K : sc.S, ∀ p p', Near (g.clockRate p - g.clockRate p') ((g.potential p - g.potential p') / (cs.c * cs.c))
    (K * (g.potential p * g.potential p + g.potential p' * g.potential p') / (cs.c * cs.c * cs.c * cs.c))

/-- A wave's mode a·e₀ + b·e₁. -/
def _root_.RealityCheck.Gravity.comb2 (g : Gravity sc) (e₀ e₁ : g.Mode) (a b : sc.S) : g.Mode :=
  g.madd (g.msmul a e₀) (g.msmul b e₁)

/-- G6. Gravitational waves move at c; for a direction of travel they have exactly two modes, every mode being one
way a·e₀ + b·e₁; a turn about the direction of travel acts on modes by sums and scaling and turns the two by twice
its angle (cos 2θ = c² − s², sin 2θ = 2cs), the mark of a spin-2 wave; and the predicted orbit decay of the binary
pulsar PSR B1913+16 lies in the measured range (units of 10⁻¹⁵ s/s). -/
def G6 (m : Model) (cs : Constants sc) (g : Gravity sc) : Prop :=
  g.waveSpeed = cs.c ∧
  (∃ e₀ e₁ : g.Mode,
    (∀ w, ∃ a b, g.comb2 e₀ e₁ a b = w) ∧
    (∀ a b a' b', g.comb2 e₀ e₁ a b = g.comb2 e₀ e₁ a' b' → a = a' ∧ b = b') ∧
    ∀ c s, c * c + s * s = 1 →
      (∀ w w', g.turnMode c s (g.madd w w') = g.madd (g.turnMode c s w) (g.turnMode c s w')) ∧
      (∀ r w, g.turnMode c s (g.msmul r w) = g.msmul r (g.turnMode c s w)) ∧
      g.turnMode c s e₀ = g.comb2 e₀ e₁ (c * c - s * s) (2 * c * s) ∧
      g.turnMode c s e₁ = g.comb2 e₀ e₁ (-(2 * c * s)) (c * c - s * s)) ∧
  NumGoal .G6 m

/-- G7. Solutions with horizons exist and two of them merge into a third; every horizon has a positive area, and a
merger never shrinks it: the final area is at least the two starting areas together (Hawking's area theorem). -/
def G7 (g : Gravity sc) : Prop :=
  (∃ s₁ s₂ s₃, g.horizon s₁ ∧ g.horizon s₂ ∧ g.horizon s₃ ∧ g.merges s₁ s₂ s₃) ∧
  (∀ s, g.horizon s → 0 < g.area s) ∧
  ∀ s₁ s₂ s₃, g.merges s₁ s₂ s₃ → g.area s₁ + g.area s₂ ≤ g.area s₃

/-! ## Light, the speed limit and moving frames -/

/-- L1. There is a speed c > 0 that some velocity has; adding a slower velocity to it gives c again; adding two
slower velocities stays slower; and slower nonzero speeds exist. -/
def L1 (cs : Constants sc) (k : Kinematics sc) : Prop :=
  0 < cs.c ∧ (∃ v, k.speed v = cs.c) ∧ (∃ v, 0 < k.speed v ∧ k.speed v < cs.c) ∧
  (∀ u v, k.speed u < cs.c → k.speed v = cs.c → k.speed (k.add u v) = cs.c) ∧
  (∀ u v, k.speed u < cs.c → k.speed v < cs.c → k.speed (k.add u v) < cs.c)

/-- L2. Boosting an allowed history by any slower-than-light velocity gives an allowed history, and some boost
changes some allowed history (so the boosts are real). -/
def L2 (cs : Constants sc) (k : Kinematics sc) : Prop :=
  (∀ v h, k.speed v < cs.c → k.allowed h → k.allowed (k.boostHistory v h)) ∧
  ∃ v h, k.speed v < cs.c ∧ k.allowed h ∧ k.boostHistory v h ≠ h

/-- A combination a₀e₀ + a₁e₁ + a₂e₂ + a₃e₃ of four displacements. -/
def _root_.RealityCheck.Kinematics.comb (k : Kinematics sc) (e : Fin 4 → k.Disp) (a : Fin 4 → sc.S) : k.Disp :=
  k.dadd (k.dadd (k.smul (a 0) (e 0)) (k.smul (a 1) (e 1))) (k.dadd (k.smul (a 2) (e 2)) (k.smul (a 3) (e 3)))

/-- L3. Spacetime has signature (3, 1): four displacements give every displacement exactly one way, and in them
the interval is −a₀² + a₁² + a₂² + a₃². -/
def L3 (k : Kinematics sc) : Prop :=
  ∃ e : Fin 4 → k.Disp, (∀ d, ∃ a, k.comb e a = d) ∧ (∀ a b, k.comb e a = k.comb e b → a = b) ∧
    ∀ a, k.interval (k.comb e a) = -(a 0 * a 0) + a 1 * a 1 + a 2 * a 2 + a 3 * a 3

/-- L4. Every influence goes forward in time and no farther than light goes in that time, and some influence
exists. -/
def L4 (cs : Constants sc) (k : Kinematics sc) : Prop :=
  (∀ d, k.influences d → 0 ≤ k.time d ∧ k.dist d ≤ cs.c * k.time d) ∧ ∃ d, k.influences d ∧ 0 < k.time d

/-- L5. A clock moving at speed v below c runs at a rate r > 0 with r²c² = c² − v² (slower by γ). -/
def L5 (cs : Constants sc) (k : Kinematics sc) : Prop :=
  ∀ v, k.speed v < cs.c →
    0 < k.clockRate v ∧ k.clockRate v * k.clockRate v * (cs.c * cs.c) = cs.c * cs.c - k.speed v * k.speed v

/-- L6. Two boosts make a boost followed by a rotation (a map keeping time and interval), and for some pair the
rotation can't be left out. -/
def L6 (k : Kinematics sc) : Prop :=
  (∀ u v, ∃ w, ∃ R : k.Disp → k.Disp, (∀ d, k.time (R d) = k.time d ∧ k.interval (R d) = k.interval d) ∧
    ∀ d, k.boost u (k.boost v d) = k.boost w (R d)) ∧
  ∃ u v, ∀ w, ∃ d, k.boost u (k.boost v d) ≠ k.boost w d

/-! ## Quantum behaviour -/

/-- Q1. i² = −1, and position and momentum don't commute: xp − px = iħ, which is not zero. -/
def Q1 (cs : Constants sc) (q : Quanta sc) : Prop :=
  q.i * q.i = -1 ∧
  q.osub (q.omul q.position q.momentum) (q.omul q.momentum q.position) = q.ofAmp (q.i * q.real cs.hbar) ∧
  q.ofAmp (q.i * q.real cs.hbar) ≠ q.ofAmp 0

/-- Q2. Two paths interfere: for some detector and two path states, the squared amplitude of the sum is not the
sum of the squared amplitudes. -/
def Q2 (q : Quanta sc) : Prop :=
  ∃ d s t, q.normSq (q.inner d (q.sadd s t)) ≠ q.normSq (q.inner d s) + q.normSq (q.inner d t)

/-- Q3. A unit state exists, and for a unit state each outcome's probability is the squared size of its
amplitude. -/
def Q3 (q : Quanta sc) : Prop :=
  (∃ s, q.inner s s = 1) ∧ ∀ o r s, q.inner s s = 1 → q.prob o r s = q.normSq (q.inner (q.eigen o r) s)

/-- Q4. Amplitudes have an i with i² = −1, and the theory's best score in the three-party network game of Renou et
al. (2021) lies above the best real-amplitude score, about 7.66, and at most quantum theory's 6√2 ≈ 8.485
(thousandths). Both experiments so far scored inside that window. -/
def Q4 (m : Model) (q : Quanta sc) : Prop :=
  q.i * q.i = -1 ∧ NumGoal .Q4 m

/-- The CHSH sum for settings a, c (Alice) and b, d (Bob). -/
def _root_.RealityCheck.Quanta.chsh (q : Quanta sc) (a c : q.SetA) (b d : q.SetB) : sc.S :=
  q.corr a b + q.corr a d + q.corr c b - q.corr c d

/-- Q5. The CHSH sum never passes 2√2 (its square is at most 8), reaches it, and Alice's odds don't depend on
Bob's setting. -/
def Q5 (q : Quanta sc) : Prop :=
  (∀ a c b d, q.chsh a c b d * q.chsh a c b d ≤ 8) ∧
  (∃ a c b d, q.chsh a c b d * q.chsh a c b d = 8 ∧ 0 < q.chsh a c b d) ∧
  ∀ a b b', q.aliceProb a b = q.aliceProb a b'

/-- Q6 (restated). Measuring again at once gives the same result: some outcome can occur, and an outcome that can
occur has probability 1 in the state it leaves. -/
def Q6 (q : Quanta sc) : Prop :=
  (∃ o r s, q.prob o r s ≠ 0) ∧ ∀ o r s, q.prob o r s ≠ 0 → q.prob o r (q.after o r s) = 1

/-- Q7. Hydrogen's bound levels rise in steps and are its only bound energies, and its predicted ionization
energy lies in the measured range (meV). -/
def Q7 (m : Model) (q : Quanta sc) : Prop :=
  (∀ n, q.hydrogenLevel n < q.hydrogenLevel (n + 1)) ∧ (∀ x, q.boundEnergy x ↔ ∃ n, x = q.hydrogenLevel n) ∧
  NumGoal .Q7 m

/-- Q9. ħ > 0, a unit state exists, and in every unit state the spreads of position and momentum multiply to at
least ħ/2. -/
def Q9 (cs : Constants sc) (q : Quanta sc) : Prop :=
  0 < cs.hbar ∧ (∃ s, q.inner s s = 1) ∧ ∀ s, q.inner s s = 1 → 0 ≤ q.spreadX s ∧ 0 ≤ q.spreadP s ∧ cs.hbar ≤ 2 * (q.spreadX s * q.spreadP s)

/-! ## Time, heat and information -/

/-- T1 (restated). Records point one way: from the starting condition, a history holds records only of earlier
steps, and some record forms. -/
def T1 (t : Thermo sc) : Prop :=
  (∀ h, t.fromStart h → ∀ a b, t.record h a b → b ≤ a) ∧ ∃ h a b, t.fromStart h ∧ b < a ∧ t.record h a b

/-- T2. From the starting condition, entropy never falls along a history, and it rises somewhere. -/
def T2 (t : Thermo sc) : Prop :=
  (∀ h, t.fromStart h → ∀ n, t.entropy h n ≤ t.entropy h (n + 1)) ∧
  ∃ h n, t.fromStart h ∧ t.entropy h n < t.entropy h (n + 1)

/-- T3. Boltzmann's constant is positive, and erasing a bit at temperature T > 0 releases at least kT·ln 2 of heat, with ln 2 between 0.6931 and
0.6932, and the bound is reached to that accuracy. -/
def T3 (cs : Constants sc) (t : Thermo sc) : Prop :=
  0 < cs.kB ∧ ∀ T, 0 < T → 6931 / 10000 * (cs.kB * T) ≤ t.eraseHeat T ∧ t.eraseHeat T ≤ 6932 / 10000 * (cs.kB * T)

/-- T4. The evolution can be undone exactly. -/
def T4 (t : Thermo sc) : Prop :=
  ∃ back : t.Micro → t.Micro, ∀ x, back (t.step x) = x ∧ t.step (back x) = x

/-! ## What is conserved -/

/-- C1. Energy passes between the two parts while the total stays the same: the total never changes under
evolution, and some evolution changes what the first part carries. (A free particle, where nothing is exchanged,
doesn't meet it.) The total isn't the same for every state, so a split that sums to a constant doesn't meet it either. -/
def C1 (k : Conserved sc) : Prop :=
  (∀ t x, k.energy (k.evolve t x) = k.energy x) ∧ (∃ x y, k.energy x ≠ k.energy y) ∧ ∃ t x, k.energyOf 0 (k.evolve t x) ≠ k.energyOf 0 x

/-- C2. Momentum passes between the two parts while the total stays the same. -/
def C2 (k : Conserved sc) : Prop :=
  (∀ t x i, k.momentum (k.evolve t x) i = k.momentum x i) ∧ (∃ x y i, k.momentum x i ≠ k.momentum y i) ∧
  ∃ t x i, k.momentumOf 0 (k.evolve t x) i ≠ k.momentumOf 0 x i

/-- C3. Angular momentum passes between the two parts while the total stays the same. -/
def C3 (k : Conserved sc) : Prop :=
  (∀ t x i, k.angMom (k.evolve t x) i = k.angMom x i) ∧ (∃ x y i, k.angMom x i ≠ k.angMom y i) ∧
  ∃ t x i, k.angMomOf 0 (k.evolve t x) i ≠ k.angMomOf 0 x i

/-- C4. Charge passes between the two parts (it moves from one region to the other) while the total stays the
same. -/
def C4 (k : Conserved sc) : Prop :=
  (∀ t x, k.charge (k.evolve t x) = k.charge x) ∧ (∃ x y, k.charge x ≠ k.charge y) ∧ ∃ t x, k.chargeOf 0 (k.evolve t x) ≠ k.chargeOf 0 x

/-! ## The universe as a whole -/

/-- K1. The scale factor is growing now, and nearby galaxies recede at H times their distance for some H > 0. -/
def K1 (u : Cosmos sc) : Prop :=
  (∃ h, 0 < h ∧ ∀ e, 0 < e → e ≤ h → u.scale (u.now - e) < u.scale u.now ∧ u.scale u.now < u.scale (u.now + e)) ∧
  ∃ H : sc.S, 0 < H ∧ ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ d, 0 < d → d < δ →
    Near (u.recession d) (H * d) (ε * H * d)

/-- K2. The expansion is speeding up now: near now the scale factor bends upward. -/
def K2 (u : Cosmos sc) : Prop :=
  ∃ h, 0 < h ∧ ∀ e, 0 < e → e ≤ h → 2 * u.scale u.now < u.scale (u.now + e) + u.scale (u.now - e)

/-- K3 (restated). The afterglow is a blackbody (photons per mode n(ν) with 1 + 1/n multiplying when frequencies
add, which is n = 1/(e^(hν/kT) − 1)), even in every direction to 2 parts in 10⁴, and not perfectly even. Its
temperature is data, not a goal. -/
def K3 (u : Cosmos sc) : Prop :=
  (∀ ν ν', 0 < ν → 0 < ν' → 0 < u.occupancy ν ∧
    1 + 1 / u.occupancy (ν + ν') = (1 + 1 / u.occupancy ν) * (1 + 1 / u.occupancy ν')) ∧
  (∀ d d', Near (u.afterglowTemp d) (u.afterglowTemp d') (2 * u.afterglowTemp d / 10000)) ∧
  ∃ d d', u.afterglowTemp d ≠ u.afterglowTemp d'

/-- K5. In the matter era a small positive ripple keeps growing. -/
def K5 (u : Cosmos sc) : Prop :=
  u.matterStart < u.matterEnd ∧ 0 < u.contrast u.matterStart ∧
  ∀ t t', u.matterStart ≤ t → t < t' → t' ≤ u.matterEnd → u.contrast t < u.contrast t'

end

end Goals

open Goals in
/-- The Lean statement a theory must prove to meet each target. -/
def Statement : TId → Model → Prop
  | .M1, m => match m.quanta with | some q => M1 q | none => False
  | .M2, m => match m.quanta with | some q => M2 q | none => False
  | .M3, m => match m.quanta with | some q => M3 q | none => False
  | .M4, m => match m.quanta with | some q => M4 q | none => False
  | .M5, m => match m.quanta with | some q => M5 q | none => False
  | .M6, m => match m.quanta with | some q => M6 q | none => False
  | .M7, m => match m.quanta with | some q => M7 q | none => False
  | .M8, m => match m.quanta with | some q => M8 q | none => False
  | .M9, m => match m.quanta with | some q => M9 q | none => False
  | .M10, m => match m.quanta with | some q => M10 q | none => False
  | .M11, m => Predicts m "M11.electron" electronSizeRange ∧ Predicts m "M11.proton" protonRadiusRange
  | .M12, m => NumGoal .M12 m
  | .F1, m => match m.consts, m.quanta with | some c, some q => F1 c q | _, _ => False
  | .F2, m => match m.quanta with | some q => F2 q | none => False
  | .F3, m => match m.quanta with | some q => F3 q | none => False
  | .F4, m => match m.quanta with | some q => F4 q | none => False
  | .F5, m => match m.quanta with | some q => F5 m q | none => False
  | .G1, m => match m.grav with | some g => G1 g | none => False
  | .G2, m => match m.grav with | some g => G2 g | none => False
  | .G3, m => NumGoal .G3 m
  | .G4, m => NumGoal .G4 m
  | .G5, m => match m.consts, m.grav with | some c, some g => G5 c g | _, _ => False
  | .G6, m => match m.consts, m.grav with | some c, some g => G6 m c g | _, _ => False
  | .G7, m => match m.grav with | some g => G7 g | none => False
  | .G8, m => NumGoal .G8 m
  | .G9, m => NumGoal .G9 m
  | .L1, m => match m.consts, m.kin with | some c, some k => L1 c k | _, _ => False
  | .L2, m => match m.consts, m.kin with | some c, some k => L2 c k | _, _ => False
  | .L3, m => match m.kin with | some k => L3 k | none => False
  | .L4, m => match m.consts, m.kin with | some c, some k => L4 c k | _, _ => False
  | .L5, m => match m.consts, m.kin with | some c, some k => L5 c k | _, _ => False
  | .L6, m => match m.kin with | some k => L6 k | none => False
  | .Q1, m => match m.consts, m.quanta with | some c, some q => Q1 c q | _, _ => False
  | .Q2, m => match m.quanta with | some q => Q2 q | none => False
  | .Q3, m => match m.quanta with | some q => Q3 q | none => False
  | .Q4, m => match m.quanta with | some q => Q4 m q | none => False
  | .Q5, m => match m.quanta with | some q => Q5 q | none => False
  | .Q6, m => match m.quanta with | some q => Q6 q | none => False
  | .Q7, m => match m.quanta with | some q => Q7 m q | none => False
  | .Q8, m => NumGoal .Q8 m
  | .Q9, m => match m.consts, m.quanta with | some c, some q => Q9 c q | _, _ => False
  | .T1, m => match m.thermo with | some t => T1 t | none => False
  | .T2, m => match m.thermo with | some t => T2 t | none => False
  | .T3, m => match m.consts, m.thermo with | some c, some t => T3 c t | _, _ => False
  | .T4, m => match m.thermo with | some t => T4 t | none => False
  | .C1, m => match m.conserved with | some k => C1 k | none => False
  | .C2, m => match m.conserved with | some k => C2 k | none => False
  | .C3, m => match m.conserved with | some k => C3 k | none => False
  | .C4, m => match m.conserved with | some k => C4 k | none => False
  | .K1, m => match m.cosmos with | some u => K1 u | none => False
  | .K2, m => match m.cosmos with | some u => K2 u | none => False
  | .K3, m => match m.cosmos with | some u => K3 u | none => False
  | .K4, m => NumGoal .K4 m
  | .K5, m => match m.cosmos with | some u => K5 u | none => False
  | .K6, m => NumGoal .K6 m
  | .N1, m => NumGoal .N1 m
  | .N2, m => NumGoal .N2 m
  | .N3, m => NumGoal .N3 m
  | .N4, m => NumGoal .N4 m
  | .N5, m => NumGoal .N5 m

/-- A proof that a theory's model meets one target. Lean checks the proof's type when the sheet compiles. -/
structure Meets (m : Model) where
  id : TId
  proof : Statement id m

end RealityCheck
