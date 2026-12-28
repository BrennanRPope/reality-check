import RealityCheck.SeriesProduct

/-!
# Decay at a steady rate: the same factor lost in every equal time

A sample that decays at the rate Γ has the chance S(t) = e^(−Γt) to survive a time t. The picture: whatever the clock says, the
next stretch of time costs the same factor, because the exponential turns a sum of times into a product of chances
(`survival_add`). So there is no memory of how long the sample has already lasted.

- It starts at 1, stays above zero, never rises, and is below 1 after any time at all (`survival_zero`, `survival_pos`,
  `survival_falls`, `survival_lt_one`).
- Over a short tick t, with Γt from 0 to 1, it loses the share Γt, to within (Γt)² (`survival_tick`): this is what "at the rate Γ" means.
- `survival_steps` puts these together as goal M2 asks for them, for any rate and any time step above zero.
- It is **the limit of equal ticks** (`survival_limit`): cut the time into ticks of length h, take the share Γh off what is left
  at every tick, and the result comes as close to e^(−Γt) as you like once the ticks are short enough. After n ticks the miss is
  at most n·(Γh)² (`SteadyDecay.near_ticks`).
- **It is the only curve** with no memory that starts out at the rate Γ (`survival_only`). So the steady rate is not a further
  choice: a thing that can't tell how long it has lasted loses the same share in every equal tick.

**What is put in by hand** is the list `SteadyDecay`: that surviving longer never depends on the time already survived, and the
rate Γ of the first short tick. A theory has to say which of its kinds decay, why they keep no memory, and at what rate. Quantum
mechanics' exact model uses the curve for its excited atom. `Decay` has the same curve read once per step, for numbers that can't
hold e^(−Γt) itself.

Known mathematics and physics (Rutherford and Soddy 1902). It hands over no model and meets no target. On the constructive reals; core Lean
only, no choice.
-/

namespace RealityCheck.ExponentialDecay

open Lean.Grind Constructive ConstructiveOrderedField ConstructiveReal

local notation "R" => ConstructiveReal

/-- The chance to survive a time t at the decay rate Γ: e^(−Γt). -/
def survival (Γ t : R) : R := exp (-(Γ * t))

theorem survival_zero (Γ : R) : survival Γ 0 = 1 := by
  show exp (-(Γ * 0)) = 1
  rw [show -(Γ * 0) = 0 by constructive_ring, exp_zero]

theorem survival_pos (Γ t : R) : 0 < survival Γ t := exp_pos _

/-- **No memory**: surviving t and then s has the product of the two chances. -/
theorem survival_add (Γ t s : R) : survival Γ (t + s) = survival Γ t * survival Γ s := by
  show exp (-(Γ * (t + s))) = exp (-(Γ * t)) * exp (-(Γ * s))
  rw [← exp_add]; exact congrArg exp (by constructive_ring)

/-- The chance never rises with time. -/
theorem survival_falls {Γ t s : R} (hΓ : 0 ≤ Γ) (h : t ≤ s) : survival Γ s ≤ survival Γ t :=
  exp_le_exp (Slope.le_of_eq_add (c := Γ * (s - t)) (by constructive_ring) (mul_nonneg hΓ (le_iff_sub_nonneg.mp h)))

/-- After any time above zero some of the sample is gone. -/
theorem survival_lt_one {Γ t : R} (hΓ : 0 < Γ) (ht : 0 < t) : survival Γ t < 1 := exp_neg_lt_one (mul_pos hΓ ht)

/-- **The rate**: over a short tick the sample loses the share Γt, to within (Γt)². -/
theorem survival_tick {Γ t : R} (h0 : 0 ≤ Γ * t) (h1 : Γ * t ≤ 1) :
    survival Γ t ≤ 1 - Γ * t + Γ * t * (Γ * t) ∧ 1 - Γ * t - Γ * t * (Γ * t) ≤ survival Γ t := by
  have down : -(Γ * t) ≤ Γ * t := Slope.le_of_eq_add (c := Γ * t + Γ * t) (by constructive_ring) (add_nonneg h0 h0)
  obtain ⟨a, b⟩ := exp_near_zero h0 h1 down (le_refl _)
  constructor
  · rw [show 1 - Γ * t + Γ * t * (Γ * t) = 1 + -(Γ * t) + Γ * t * (Γ * t) by constructive_ring]; exact a
  · rw [show 1 - Γ * t - Γ * t * (Γ * t) = 1 + -(Γ * t) + -(Γ * t * (Γ * t)) by constructive_ring]; exact b

/-- **Everything goal M2 asks of a survival chance**, for any rate Γ and time step τ above zero: it starts at 1, is below 1 and
above zero after τ, never rises, and loses the same factor in every step, exactly. -/
theorem survival_steps {Γ τ : R} (hΓ : 0 < Γ) (hτ : 0 < τ) :
    survival Γ 0 = 1 ∧ survival Γ τ < 1 ∧ 0 < survival Γ τ ∧
      (∀ t s, 0 ≤ t → t ≤ s → survival Γ s ≤ survival Γ t) ∧
      ∀ n : Nat, survival Γ (ofInt (sc := constructiveRealScalars) (n + 1) * τ)
        = survival Γ τ * survival Γ (ofInt (sc := constructiveRealScalars) n * τ) := by
  refine ⟨survival_zero Γ, survival_lt_one hΓ hτ, survival_pos Γ τ, fun _ _ _ h => survival_falls (le_of_lt hΓ) h, fun n => ?_⟩
  have next : ofInt (sc := constructiveRealScalars) (n + 1) = ofInt (sc := constructiveRealScalars) n + 1 :=
    OrderedFieldFacts.intCast_add_one (α := ConstructiveReal) n
  have one_more : ∀ m : R, (m + 1) * τ = τ + m * τ := fun m => by constructive_ring
  rw [next, ← survival_add]
  exact congrArg (survival Γ) (one_more _)

/-! ## The limit of equal ticks

On any numbers a theory can bring, so the ticks can be counted out on the fractions and the curve they settle on read on the
constructive reals. -/

section Ticks
variable {α : Type} [CommRing α] [LE α] [LT α] [ConstructiveOrderedField α]
attribute [local instance] Semiring.natCast

/-- **Decay with no memory at the rate Γ**, as a list of what a chance S(t) to survive must do: start at 1; multiply over times
laid end to end, so what comes next never depends on the time already survived; and over a short tick t lose the share Γt, to within
(Γt)². That it stays a chance, from 0 to 1, follows for a rate not below 0, on numbers with a whole number above each
(`SteadyDecay.share`). -/
structure SteadyDecay (Γ : α) (S : α → α) : Prop where
  start : S 0 = 1
  no_memory : ∀ {t s : α}, 0 ≤ t → 0 ≤ s → S (t + s) = S t * S s
  tick : ∀ {t : α}, 0 ≤ t → Γ * t ≤ 1 → S t ≤ 1 - Γ * t + Γ * t * (Γ * t) ∧ 1 - Γ * t - Γ * t * (Γ * t) ≤ S t

theorem whole_nonneg (n : Nat) : 0 ≤ (n : α) := by
  cases n with
  | zero => exact le_of_eq Semiring.natCast_zero.symm
  | succ n => exact le_of_lt (natCast_pos n)

/-- A share taken n times over is still a share. -/
theorem pow_share {b : α} (b0 : 0 ≤ b) (b1 : b ≤ 1) (n : Nat) : 0 ≤ b ^ n ∧ b ^ n ≤ 1 := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact ⟨le_of_lt zero_lt_one, le_refl _⟩
  | succ n ih =>
    rw [Semiring.pow_succ]
    generalize b ^ n = B at *
    exact ⟨mul_nonneg ih.1 b0, Slope.le_of_eq_add (c := 1 - B + B * (1 - b)) (by constructive_ring)
      (add_nonneg (le_iff_sub_nonneg.mp ih.2) (mul_nonneg ih.1 (le_iff_sub_nonneg.mp b1)))⟩

/-- **Small misses only add up**: two shares that miss each other by at most d have n-th powers that miss by at most n·d. Every
factor brings its own miss, and multiplying by a share never makes the earlier ones larger. -/
theorem pow_close {a b d : α} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (d0 : 0 ≤ d) (h : a ≤ b + d) (n : Nat) :
    a ^ n ≤ b ^ n + (n : α) * d := by
  induction n with
  | zero =>
    rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.natCast_zero]
    exact le_of_eq (by constructive_ring)
  | succ n ih =>
    obtain ⟨p0, p1⟩ := pow_share b0 b1 n
    have c0 := whole_nonneg (α := α) n
    rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.natCast_succ]
    generalize a ^ n = A at *
    generalize b ^ n = B at *
    generalize (n : α) = c at *
    exact Slope.le_of_eq_add (c := (B + c * d - A) * a + (B * (b + d - a) + ((1 - B) * d + c * d * (1 - a))))
      (by constructive_ring)
      (add_nonneg (mul_nonneg (le_iff_sub_nonneg.mp ih) a0) (add_nonneg (mul_nonneg p0 (le_iff_sub_nonneg.mp h))
        (add_nonneg (mul_nonneg (le_iff_sub_nonneg.mp p1) d0) (mul_nonneg (mul_nonneg c0 d0) (le_iff_sub_nonneg.mp a1)))))

namespace SteadyDecay
variable {Γ : α} {S : α → α}

/-- Over n equal ticks the chance is one tick's chance, n times over. -/
theorem ticks (steady : SteadyDecay Γ S) {h : α} (h0 : 0 ≤ h) (n : Nat) : S ((n : α) * h) = S h ^ n := by
  induction n with
  | zero => rw [Semiring.natCast_zero, Semiring.pow_zero, show (0 : α) * h = 0 by constructive_ring]; exact steady.start
  | succ n ih =>
    rw [Semiring.natCast_succ, show ((n : α) + 1) * h = (n : α) * h + h by constructive_ring,
      steady.no_memory (mul_nonneg (whole_nonneg n) h0) h0, ih, Semiring.pow_succ]

/-- What survives a time is never below 0: it is what survives half the time, multiplied by itself. -/
theorem nonneg (steady : SteadyDecay Γ S) {t : α} (ht : 0 ≤ t) : 0 ≤ S t := by
  obtain ⟨r, hr, er⟩ : ∃ r : α, 0 < r ∧ 2 * r = 1 := ⟨recip _ Slope.two_pos, recip_pos _ Slope.two_pos, mul_recip _ Slope.two_pos⟩
  have half := mul_nonneg ht (le_of_lt hr)
  have e : t = t * r + t * r := by
    calc t = t * (2 * r) := by rw [er]; constructive_ring
      _ = t * r + t * r := by constructive_ring
  rw [e, steady.no_memory half half]
  exact mul_self_nonneg _

/-- Over a short tick the chance to survive is from 0 to 1. -/
theorem share_of_tick (steady : SteadyDecay Γ S) (hΓ : 0 ≤ Γ) {h : α} (h0 : 0 ≤ h) (h1 : Γ * h ≤ 1) : 0 ≤ S h ∧ S h ≤ 1 :=
  ⟨steady.nonneg h0, le_trans (steady.tick h0 h1).1 (Slope.le_of_eq_add (c := Γ * h * (1 - Γ * h)) (by constructive_ring)
    (mul_nonneg (mul_nonneg hΓ h0) (le_iff_sub_nonneg.mp h1)))⟩

/-- **How far n equal ticks can be from the curve**: at most n·(Γh)², for ticks of length h. -/
theorem near_ticks (steady : SteadyDecay Γ S) (hΓ : 0 ≤ Γ) {h : α} (h0 : 0 ≤ h) (h1 : Γ * h ≤ 1) (n : Nat) :
    S ((n : α) * h) ≤ (1 - Γ * h) ^ n + (n : α) * (Γ * h * (Γ * h)) ∧
      (1 - Γ * h) ^ n ≤ S ((n : α) * h) + (n : α) * (Γ * h * (Γ * h)) := by
  rw [steady.ticks h0 n]
  obtain ⟨s0, s1⟩ := steady.share_of_tick hΓ h0 h1
  obtain ⟨up, down⟩ := steady.tick h0 h1
  have x0 := mul_nonneg hΓ h0
  generalize Γ * h = x at *
  generalize S h = s at *
  have q0 : 0 ≤ 1 - x := le_iff_sub_nonneg.mp h1
  have q1 : 1 - x ≤ 1 := Slope.le_of_eq_add (c := x) (by constructive_ring) x0
  have xx := mul_nonneg x0 x0
  have low : 1 - x ≤ s + x * x :=
    Slope.le_of_eq_add (c := s - (1 - x - x * x)) (by constructive_ring) (le_iff_sub_nonneg.mp down)
  exact ⟨pow_close s0 s1 q0 q1 xx up n, pow_close q0 q1 s0 s1 xx low n⟩

/-- **The limit of equal ticks**: for any time t and any tolerance ε there is a tick length below which equal ticks that fill t,
each taking the share Γh off what is left, land within ε of the chance S(t). -/
theorem limit (steady : SteadyDecay Γ S) (hΓ : 0 ≤ Γ) {t ε : α} (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (n : Nat) (h : α), 0 ≤ h → h < δ → (n : α) * h = t →
      S t ≤ (1 - Γ * h) ^ n + ε ∧ (1 - Γ * h) ^ n ≤ S t + ε := by
  have k0 : 0 ≤ Γ * t * Γ := mul_nonneg (mul_nonneg hΓ ht) hΓ
  have g1 : 0 < Γ + 1 := lt_of_lt_of_le zero_lt_one (Slope.le_of_eq_add (c := Γ) (by constructive_ring) hΓ)
  have g2 : 0 < Γ * t * Γ + 1 := lt_of_lt_of_le zero_lt_one (Slope.le_of_eq_add (c := Γ * t * Γ) (by constructive_ring) k0)
  -- ticks below p have Γh at most 1; ticks below ε·q bring the miss, Γt·Γh, below ε
  obtain ⟨p, hp, ep⟩ : ∃ p, 0 < p ∧ (Γ + 1) * p = 1 := ⟨recip _ g1, recip_pos _ g1, mul_recip _ g1⟩
  obtain ⟨q, hq, eq'⟩ : ∃ q, 0 < q ∧ (Γ * t * Γ + 1) * q = 1 := ⟨recip _ g2, recip_pos _ g2, mul_recip _ g2⟩
  obtain ⟨δ, hδ, δp, δq⟩ := Slope.exists_below_both hp (mul_pos hε hq)
  refine ⟨δ, hδ, fun n h h0 hh fill => ?_⟩
  have hp' : 0 ≤ p - h := le_iff_sub_nonneg.mp (le_of_lt (lt_trans hh δp))
  have hq' : 0 ≤ ε * q - h := le_iff_sub_nonneg.mp (le_of_lt (lt_trans hh δq))
  have h1 : Γ * h ≤ 1 := by
    rw [← ep]
    exact Slope.le_of_eq_add (c := Γ * (p - h) + p) (by constructive_ring) (add_nonneg (mul_nonneg hΓ hp') (le_of_lt hp))
  have small : (n : α) * (Γ * h * (Γ * h)) ≤ ε := by
    have e1 : (n : α) * (Γ * h * (Γ * h)) = Γ * ((n : α) * h) * Γ * h := by constructive_ring
    rw [e1, fill]
    refine Slope.le_of_eq_add (c := Γ * t * Γ * (ε * q - h) + ε * q) ?_
      (add_nonneg (mul_nonneg k0 hq') (le_of_lt (mul_pos hε hq)))
    calc ε = ε * ((Γ * t * Γ + 1) * q) := by rw [eq']; constructive_ring
      _ = Γ * t * Γ * h + (Γ * t * Γ * (ε * q - h) + ε * q) := by constructive_ring
  obtain ⟨a, b⟩ := steady.near_ticks hΓ h0 h1 n
  rw [fill] at a b
  exact ⟨le_trans a (add_le_add (le_refl _) small), le_trans b (add_le_add (le_refl _) small)⟩

/-- A time is filled by equal ticks shorter than any length asked for, on numbers with a whole number above each. -/
theorem exists_ticks (above : ∀ a : α, ∃ N : Nat, a ≤ (N : α)) {t δ : α} (ht : 0 ≤ t) (hδ : 0 < δ) :
    ∃ (n : Nat) (h : α), 0 ≤ h ∧ h < δ ∧ (n : α) * h = t := by
  obtain ⟨r, er⟩ : ∃ r, δ * r = 1 := ⟨recip _ hδ, mul_recip _ hδ⟩
  obtain ⟨N, hN⟩ := above (t * r)
  obtain ⟨w, hw, ew⟩ : ∃ w, 0 < w ∧ ((N + 1 : Nat) : α) * w = 1 :=
    ⟨recip _ (natCast_pos N), recip_pos _ (natCast_pos N), mul_recip _ (natCast_pos N)⟩
  refine ⟨N + 1, t * w, mul_nonneg ht (le_of_lt hw), ?_, ?_⟩
  · rw [Semiring.natCast_succ] at ew
    generalize (N : α) = c at *
    have room : 0 ≤ (c - t * r) * δ * w := mul_nonneg (mul_nonneg (le_iff_sub_nonneg.mp hN) (le_of_lt hδ)) (le_of_lt hw)
    have last := mul_pos hδ hw
    refine Slope.lt_of_eq_add (c := δ * w + (c - t * r) * δ * w) ?_
      (lt_of_lt_of_le last (Slope.le_of_eq_add rfl room))
    calc δ = δ * ((c + 1) * w) := by rw [ew]; constructive_ring
      _ = t * (δ * r) * w + (δ * w + (c - t * r) * δ * w) := by constructive_ring
      _ = t * w + (δ * w + (c - t * r) * δ * w) := by rw [er]; constructive_ring
  · generalize ((N + 1 : Nat) : α) = c at *
    calc c * (t * w) = t * (c * w) := by constructive_ring
      _ = t := by rw [ew]; constructive_ring

/-- **It stays a chance**, from 0 to 1, over any time: cut the time into short ticks, and each leaves a share of what was left. -/
theorem share (above : ∀ a : α, ∃ N : Nat, a ≤ (N : α)) (steady : SteadyDecay Γ S) (hΓ : 0 ≤ Γ) {t : α} (ht : 0 ≤ t) :
    0 ≤ S t ∧ S t ≤ 1 := by
  have g1 : 0 < Γ + 1 := lt_of_lt_of_le zero_lt_one (Slope.le_of_eq_add (c := Γ) (by constructive_ring) hΓ)
  obtain ⟨p, hp, ep⟩ : ∃ p, 0 < p ∧ (Γ + 1) * p = 1 := ⟨recip _ g1, recip_pos _ g1, mul_recip _ g1⟩
  obtain ⟨n, h, h0, hh, fill⟩ := exists_ticks above ht hp
  have h1 : Γ * h ≤ 1 := by
    rw [← ep]
    exact Slope.le_of_eq_add (c := Γ * (p - h) + p) (by constructive_ring)
      (add_nonneg (mul_nonneg hΓ (le_iff_sub_nonneg.mp (le_of_lt hh))) (le_of_lt hp))
  obtain ⟨s0, s1⟩ := steady.share_of_tick hΓ h0 h1
  rw [← fill, steady.ticks h0 n]
  exact pow_share s0 s1 n

/-- One such curve is never above another with the same rate. -/
theorem not_lt (above : ∀ a : α, ∃ N : Nat, a ≤ (N : α)) {T : α → α} (hS : SteadyDecay Γ S) (hT : SteadyDecay Γ T) (hΓ : 0 ≤ Γ)
    {t : α} (ht : 0 ≤ t) : ¬ S t < T t := by
  intro gap
  -- a quarter of the gap
  obtain ⟨r, hr, er⟩ : ∃ r, 0 < r ∧ (4 : α) * r = 1 := ⟨recip _ Slope.four_pos, recip_pos _ Slope.four_pos, mul_recip _ Slope.four_pos⟩
  have hε := mul_pos (lt_iff_sub_pos.mp gap) hr
  obtain ⟨δ₁, h₁, near₁⟩ := hS.limit hΓ ht hε
  obtain ⟨δ₂, h₂, near₂⟩ := hT.limit hΓ ht hε
  obtain ⟨δ, hδ, below₁, below₂⟩ := Slope.exists_below_both h₁ h₂
  obtain ⟨n, h, h0, hh, fill⟩ := exists_ticks above ht hδ
  have a := (near₂ n h h0 (lt_trans hh below₂) fill).1
  have b := (near₁ n h h0 (lt_trans hh below₁) fill).2
  generalize (1 - Γ * h) ^ n = P at *
  generalize S t = s at *
  generalize T t = u at *
  have c : u ≤ s + (u - s) * r + (u - s) * r := le_trans a (add_le_add b (le_refl _))
  refine lt_irrefl u (lt_of_le_of_lt c (Slope.lt_of_eq_add (c := (u - s) * r + (u - s) * r) ?_ (add_pos hε hε)))
  calc u = s + (u - s) * (4 * r) := by rw [er]; constructive_ring
    _ = s + (u - s) * r + (u - s) * r + ((u - s) * r + (u - s) * r) := by constructive_ring

end SteadyDecay
end Ticks

/-- The curve e^(−Γt) has no memory and the rate Γ. -/
theorem survival_steady {Γ : R} (hΓ : 0 ≤ Γ) : SteadyDecay Γ (survival Γ) where
  start := survival_zero Γ
  no_memory _ _ := survival_add Γ _ _
  tick ht h1 := survival_tick (mul_nonneg hΓ ht) h1

/-- **e^(−Γt) is the limit of equal ticks**, each taking the share Γh off what is left. -/
theorem survival_limit {Γ t ε : R} (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (n : Nat) (h : R), 0 ≤ h → h < δ → @Nat.cast R Semiring.natCast n * h = t →
      survival Γ t ≤ (1 - Γ * h) ^ n + ε ∧ (1 - Γ * h) ^ n ≤ survival Γ t + ε :=
  (survival_steady hΓ).limit hΓ ht hε

/-- **Why the curve is this one**: any chance to survive that keeps no memory and starts out at the rate Γ is e^(−Γt). -/
theorem survival_only {Γ t : R} {S : R → R} (hΓ : 0 ≤ Γ) (steady : SteadyDecay Γ S) (ht : 0 ≤ t) : S t = survival Γ t :=
  eq_of_not_apart fun h => h.elim (SteadyDecay.not_lt exists_whole_above steady (survival_steady hΓ) hΓ ht)
    (SteadyDecay.not_lt exists_whole_above (survival_steady hΓ) steady hΓ ht)

end RealityCheck.ExponentialDecay
