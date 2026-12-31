module

public import GameTheoryLib.MathlibExtras.TrajectoryMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A discount rate that adapts to the past payoffs

A player who is optimal for the discount rate `l` gets at least `v l` in one step, if the payoff
has the weight `l` and the next value the weight `1 - l`. Suppose that the values `v l` converge to
`v₀` at a power rate as `l` tends to zero. Mertens and Neyman let the rate depend on the past: it
falls if the payoffs exceed `v₀` on average, and it rises if they fall short. With such rates, the
average payoff over `n` stages is at least `v₀ - ε` in expectation for all large `n`.

The proof follows Mertens and Neyman (1981), with explicit powers. The rate is `a ^ (-β)` for a
statistic `a ≥ M`, and it stays constant during blocks of about `a ^ γ` stages. A potential shows
that `v₀` hardly falls along the play and that the statistic rarely returns to `M`.
-/

namespace GameTheoryLib.AdaptiveRate

open Convexity Filter MathlibExtras MeasureTheory Set Topology

/-- The parameters of the rule. Values change by at most `C * l ^ α` in the limit, payoffs in one
stage by at most `K`, and `η` is the tolerance. -/
structure Rule (α C K η : ℝ) where
  /-- Discount rate for a statistic. -/
  rate : ℝ → ℝ
  /-- Length of a block. -/
  len : ℝ → ℕ
  /-- The integral of the rate above the statistic. -/
  tail : ℝ → ℝ
  /-- Lowest statistic. -/
  low : ℝ
  low_pos : 0 < low
  rate_pos : ∀ a, low ≤ a → 0 < rate a
  rate_le_one : ∀ a, low ≤ a → rate a ≤ 1
  rate_anti : ∀ a b, low ≤ a → a ≤ b → rate b ≤ rate a
  len_pos : ∀ a, 1 ≤ len a
  tail_nonneg : ∀ a, low ≤ a → 0 ≤ tail a
  tail_low : tail low ≤ η
  tail_sub : ∀ a b, low ≤ a → low ≤ b → rate b * (b - a) ≤ tail a - tail b
  close : ∀ a, low ≤ a → C * rate a ^ α ≤ η
  short : ∀ a, low ≤ a → K * (rate a * len a) ≤ η
  half : ∀ a, low ≤ a → K * len a ≤ a / 2
  steady : ∀ a b, low ≤ a → low ≤ b → |b - a| ≤ K * len a → K * |rate b - rate a| ≤ η * rate a
  jump : ∀ a b, low ≤ a → low ≤ b → |b - a| ≤ K * len a →
    C * rate a ^ α + C * rate b ^ α ≤ η * (rate a * len a)

theorem exists_rule {α C K η : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hC : 0 ≤ C) (hK : 0 < K)
    (hη : 0 < η) : Nonempty (Rule α C K η) := by
  let β := 1 + α / 2
  let γ := 1 - α / 2
  have hβ : 1 < β := by simp only [β]; linarith
  have hγ : 0 < γ := by simp only [γ]; linarith
  let rate (a : ℝ) : ℝ := a ^ (-β)
  let len (a : ℝ) : ℕ := ⌈a ^ γ⌉₊ + 1
  let tail (a : ℝ) : ℝ := a ^ (1 - β) / (β - 1)
  have hpow {e : ℝ} (he : e < 0) : Tendsto (fun a : ℝ => a ^ e) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (neg_pos.mpr he)
  have hlen (a : ℝ) (ha : 0 < a) : a ^ γ ≤ len a ∧ (len a : ℝ) ≤ a ^ γ + 2 := by
    have h₁ := Nat.le_ceil (a ^ γ)
    have h₂ := Nat.ceil_lt_add_one (Real.rpow_nonneg ha.le γ)
    simp only [len, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  -- All conditions hold for large statistics.
  have h₁ : ∀ᶠ a : ℝ in atTop, C * rate a ^ α ≤ η := by
    have h := (hpow (e := -β * α) (by nlinarith)).const_mul C
    rw [mul_zero] at h
    filter_upwards [h.eventually_le_const hη, eventually_gt_atTop 0] with a ha ha₀
    rwa [← Real.rpow_mul ha₀.le]
  have h₂ : ∀ᶠ a : ℝ in atTop, K * (rate a * len a) ≤ η := by
    have h := ((hpow (e := -β + γ) (by simp only [β, γ]; linarith)).add
      ((hpow (e := -β) (by linarith)).mul_const 2)).const_mul K
    simp only [zero_mul, add_zero, mul_zero] at h
    filter_upwards [h.eventually_le_const hη, eventually_gt_atTop 0] with a ha ha₀
    refine le_trans ?_ ha
    rw [Real.rpow_add ha₀, ← mul_add]
    gcongr
    exact (hlen a ha₀).2
  have hratio : Tendsto (fun a : ℝ => K * (a ^ (γ - 1) + 2 * a ^ (-1 : ℝ))) atTop (𝓝 0) := by
    simpa using ((hpow (e := γ - 1) (by simp only [γ]; linarith)).add
      ((hpow (e := -1) (by norm_num)).const_mul 2)).const_mul K
  have hlenratio (a : ℝ) (ha : 0 < a) :
      K * len a ≤ K * (a ^ (γ - 1) + 2 * a ^ (-1 : ℝ)) * a := by
    have h₁ : a ^ (γ - 1) * a = a ^ γ := by
      rw [Real.rpow_sub_one ha.ne', div_mul_cancel₀ _ ha.ne']
    have h₂ : a ^ (-1 : ℝ) * a = 1 := by
      rw [Real.rpow_neg_one, inv_mul_cancel₀ ha.ne']
    calc K * len a ≤ K * (a ^ γ + 2) := by gcongr; exact (hlen a ha).2
      _ = _ := by linear_combination -K * h₁ - 2 * K * h₂
  have h₃ : ∀ᶠ a : ℝ in atTop, K * len a ≤ a / 2 := by
    filter_upwards [hratio.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_gt_atTop 0] with a ha ha₀
    refine (hlenratio a ha₀).trans ?_
    nlinarith
  have h₄ : ∀ᶠ a : ℝ in atTop, ∀ b, |b - a| ≤ K * len a → K * |rate b - rate a| ≤ η * rate a := by
    have hc : ContinuousAt (fun t : ℝ => K * |t ^ (-β) - 1|) 1 := by
      have : ContinuousAt (fun t : ℝ => t ^ (-β)) 1 :=
        Real.continuousAt_rpow_const 1 _ (.inl one_ne_zero)
      fun_prop
    have hc' : ∀ᶠ t in 𝓝 (1 : ℝ), K * |t ^ (-β) - 1| < η :=
      hc.tendsto.eventually_lt_const (by simpa using hη)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hc'
    filter_upwards [hratio.eventually_lt_const (lt_min hδ one_pos), eventually_gt_atTop 0]
      with a ha ha₀ b hb
    have hq : |b / a - 1| < min δ 1 := by
      rw [div_sub_one ha₀.ne', abs_div, abs_of_pos ha₀, div_lt_iff₀ ha₀]
      exact (hb.trans (hlenratio a ha₀)).trans_lt (mul_lt_mul_of_pos_right ha ha₀)
    have hb₀ : 0 < b / a := by
      have := (abs_lt.mp (hq.trans_le (min_le_right _ _))).1
      linarith
    have h := (hball (y := b / a) (hq.trans_le (min_le_left _ _))).le
    have hrate : rate b = (b / a) ^ (-β) * rate a := by
      rw [← Real.mul_rpow hb₀.le ha₀.le, div_mul_cancel₀ _ ha₀.ne']
    have hra : 0 < rate a := Real.rpow_pos_of_pos ha₀ _
    calc K * |rate b - rate a| = K * |(b / a) ^ (-β) - 1| * rate a := by
          rw [hrate, ← sub_one_mul, abs_mul, abs_of_pos hra, mul_assoc]
      _ ≤ η * rate a := by gcongr
  have h₅ : ∀ᶠ a : ℝ in atTop, ∀ b, a / 2 ≤ b →
      C * rate a ^ α + C * rate b ^ α ≤ η * (rate a * len a) := by
    have h := (hpow (e := -(α ^ 2 / 2)) (by nlinarith)).const_mul (C * (1 + 2 ^ (β * α)))
    rw [mul_zero] at h
    filter_upwards [h.eventually_le_const hη, eventually_gt_atTop 0] with a ha ha₀ b hb
    have hb₁ : rate b ^ α ≤ 2 ^ (β * α) * rate a ^ α := by
      have h₁ : rate b ≤ (a / 2) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (half_pos ha₀) hb (by linarith)
      refine (Real.rpow_le_rpow (Real.rpow_nonneg ((half_pos ha₀).le.trans hb) _) h₁ hα.le).trans ?_
      rw [Real.div_rpow ha₀.le two_pos.le, Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul two_pos.le, neg_mul, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    have h₂ : rate a ^ α = a ^ (-(α ^ 2 / 2)) * (rate a * a ^ γ) := by
      rw [← Real.rpow_mul ha₀.le, ← Real.rpow_add ha₀, ← Real.rpow_add ha₀]
      congr 1
      simp only [β, γ]
      ring
    have hra : 0 < rate a := Real.rpow_pos_of_pos ha₀ _
    calc C * rate a ^ α + C * rate b ^ α ≤ C * rate a ^ α + C * (2 ^ (β * α) * rate a ^ α) := by
          gcongr
      _ = C * (1 + 2 ^ (β * α)) * a ^ (-(α ^ 2 / 2)) * (rate a * a ^ γ) := by
          rw [h₂]
          ring
      _ ≤ η * (rate a * len a) := by
          gcongr
          exact (hlen a ha₀).1
  have h₆ : ∀ᶠ a : ℝ in atTop, tail a ≤ η := by
    have h := (hpow (e := 1 - β) (by linarith)).div_const (β - 1)
    rw [zero_div] at h
    exact h.eventually_le_const hη
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (h₁.and (h₂.and (h₃.and (h₄.and (h₅.and (h₆.and (eventually_ge_atTop (1 : ℝ))))))))
  have hM₁ (a : ℝ) (ha : M ≤ a) : 1 ≤ a := (hM a ha).2.2.2.2.2.2
  have hpos (a : ℝ) (ha : M ≤ a) : 0 < a := one_pos.trans_le (hM₁ a ha)
  exact ⟨{
    rate := rate
    len := len
    tail := tail
    low := M
    low_pos := hpos M le_rfl
    rate_pos := fun a ha => Real.rpow_pos_of_pos (hpos a ha) _
    rate_le_one := fun a ha => Real.rpow_le_one_of_one_le_of_nonpos (hM₁ a ha) (by linarith)
    rate_anti := fun a b ha hab => Real.rpow_le_rpow_of_nonpos (hpos a ha) hab (by linarith)
    len_pos := fun a => Nat.le_add_left 1 _
    tail_nonneg := fun a ha =>
      div_nonneg (Real.rpow_nonneg (hpos a ha).le _) (by linarith)
    tail_low := (hM M le_rfl).2.2.2.2.2.1
    tail_sub := fun a b ha hb => by
      -- The tail is convex, so it lies above its tangent at `b`.
      have hb₀ := hpos b hb
      have hq : 0 < a / b := div_pos (hpos a ha) hb₀
      have hexp : 1 + (1 - β) * (a / b - 1) ≤ (a / b) ^ (1 - β) := by
        rw [Real.rpow_def_of_pos hq]
        have := Real.add_one_le_exp (Real.log (a / b) * (1 - β))
        nlinarith [Real.log_le_sub_one_of_pos hq]
      have hab : a ^ (1 - β) = (a / b) ^ (1 - β) * b ^ (1 - β) := by
        rw [← Real.mul_rpow hq.le hb₀.le, div_mul_cancel₀ _ hb₀.ne']
      have hbb : b ^ (1 - β) = b ^ (-β) * b := by
        rw [← Real.rpow_add_one hb₀.ne']
        ring_nf
      have ht : b ^ (1 - β) + (1 - β) * b ^ (-β) * (a - b) ≤ a ^ (1 - β) := by
        rw [hab]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hexp (by positivity))
        rw [hbb]
        field_simp
      have hβ' : 0 < β - 1 := by linarith
      simp only [tail, rate]
      rw [← sub_div, le_div_iff₀ hβ']
      linarith
    close := fun a ha => (hM a ha).1
    short := fun a ha => (hM a ha).2.1
    half := fun a ha => (hM a ha).2.2.1
    steady := fun a b ha _ hab => (hM a ha).2.2.2.1 b hab
    jump := fun a b ha _ hab => (hM a ha).2.2.2.2.1 b (by
      have h := (abs_le.mp (hab.trans (hM a ha).2.2.1)).1
      linarith) }⟩

/-- The memory of the player: the statistic at the start of the block, the excess payoff since
then, and the number of stages left in the block. -/
structure Memory where
  stat : ℝ
  excess : ℝ
  left : ℕ

variable {α C K η : ℝ}

namespace Rule

variable (R : Rule α C K η)

/-- Add the excess `w` of one stage. At the end of a block, move it to the statistic. -/
noncomputable def update (w : ℝ) (m : Memory) : Memory :=
  if m.left ≤ 1 then
    ⟨max R.low (m.stat + (m.excess + w)), 0, R.len (max R.low (m.stat + (m.excess + w)))⟩
  else ⟨m.stat, m.excess + w, m.left - 1⟩

structure Valid (m : Memory) : Prop where
  low_le : R.low ≤ m.stat
  one_le : 1 ≤ m.left
  le_len : m.left ≤ R.len m.stat
  abs_le : |m.excess| ≤ K * (R.len m.stat - m.left)

/-- The potential, where `f l` is the value of the current state at the rate `l`. -/
noncomputable def potential (f : ℝ → ℝ) (m : Memory) : ℝ :=
  f (R.rate m.stat) + R.rate m.stat * m.excess - R.tail m.stat -
    4 * η * (R.rate m.stat * (R.len m.stat - m.left))

/-- What the lower bound on the statistic adds in one stage. -/
noncomputable def gift (w : ℝ) (m : Memory) : ℝ :=
  (R.update w m).stat + (R.update w m).excess - m.stat - m.excess - w

noncomputable def price : ℝ := η * R.rate (2 * R.low) / R.low

theorem price_pos (hη : 0 < η) : 0 < R.price :=
  div_pos (mul_pos hη (R.rate_pos _ (by linarith [R.low_pos]))) R.low_pos

variable {R} {m : Memory} {w : ℝ}

theorem Valid.abs_le_half (hm : R.Valid m) (hK : 0 ≤ K) : |m.excess| ≤ m.stat / 2 := by
  refine (hm.abs_le.trans ?_).trans (R.half _ hm.low_le)
  gcongr
  linarith [(Nat.cast_nonneg m.left : (0 : ℝ) ≤ m.left)]

theorem Valid.rate_mul_abs_le (hm : R.Valid m) (hK : 0 ≤ K) :
    R.rate m.stat * |m.excess| ≤ η := by
  refine le_trans ?_ (R.short _ hm.low_le)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (hm.abs_le.trans ?_) (R.rate_pos _ hm.low_le).le
  gcongr
  linarith [(Nat.cast_nonneg m.left : (0 : ℝ) ≤ m.left)]

/-- One stage keeps the memory valid, and the potential does not fall. -/
theorem Valid.step (hm : R.Valid m) (hη : 0 < η) (hw : |w| ≤ K)
    {f : ℝ → ℝ} {y : ℝ} (hf : ∀ l ∈ Ioc (0 : ℝ) 1, |f l - y| ≤ C * l ^ α) :
    R.Valid (R.update w m) ∧ 0 ≤ R.gift w m ∧
      f (R.rate m.stat) + R.rate m.stat * (m.excess + w) - R.tail m.stat -
        4 * η * (R.rate m.stat * (R.len m.stat - m.left + 1)) + R.price * R.gift w m ≤
      R.potential f (R.update w m) := by
  have hexcess : |m.excess + w| ≤ K * (R.len m.stat - m.left + 1) := by
    refine (abs_add_le _ _).trans ?_
    linarith [hm.abs_le]
  by_cases h : m.left ≤ 1
  · have hleft : m.left = 1 := le_antisymm h hm.one_le
    rw [hleft, Nat.cast_one, sub_add_cancel] at hexcess ⊢
    have hu : R.update w m = ⟨max R.low (m.stat + (m.excess + w)), 0,
      R.len (max R.low (m.stat + (m.excess + w)))⟩ := ite_eq_left h
    rw [gift, hu]
    set b := m.excess + w
    set a := m.stat
    set a' := max R.low (a + b)
    have ha : R.low ≤ a := hm.low_le
    have ha' : R.low ≤ a' := le_max_left _ _
    have hab : a + b ≤ a' := le_max_right _ _
    have hdist : |a' - a| ≤ K * R.len a := by
      refine le_trans ?_ hexcess
      rw [_root_.abs_le]
      constructor
      · linarith [neg_abs_le b]
      · rw [sub_le_iff_le_add]
        exact max_le (by linarith [abs_nonneg b]) (by linarith [le_abs_self b])
    have hrate := R.rate_pos a ha
    have hlen : (1 : ℝ) ≤ R.len a := by exact_mod_cast R.len_pos a
    refine ⟨⟨ha', R.len_pos _, le_rfl, by simp⟩, by linarith, ?_⟩
    have h₁ := R.tail_sub a a' ha ha'
    have h₂ : f (R.rate a) - f (R.rate a') ≤ η * (R.rate a * R.len a) := by
      have h₃ := _root_.abs_le.mp (hf _ ⟨hrate, R.rate_le_one a ha⟩)
      have h₄ := _root_.abs_le.mp (hf _ ⟨R.rate_pos a' ha', R.rate_le_one a' ha'⟩)
      linarith [R.jump a a' ha ha' hdist, h₃.2, h₄.1]
    have h₃ : (R.rate a - R.rate a') * (a' - a) ≤ η * (R.rate a * R.len a) :=
      calc (R.rate a - R.rate a') * (a' - a) ≤ |R.rate a' - R.rate a| * |a' - a| := by
            rw [abs_sub_comm (R.rate a'), ← abs_mul]
            exact le_abs_self _
        _ ≤ |R.rate a' - R.rate a| * (K * R.len a) := by gcongr
        _ = K * |R.rate a' - R.rate a| * R.len a := by ring
        _ ≤ η * R.rate a * R.len a := by
            exact mul_le_mul_of_nonneg_right (R.steady a a' ha ha' hdist) (by positivity)
        _ = _ := by ring
    have h₄ : R.price * (a' - (a + b)) ≤ η * (R.rate a * R.len a) := by
      rcases le_or_gt R.low (a + b) with hlow | hlow
      · rw [show a' = a + b from max_eq_right hlow, sub_self, mul_zero]
        positivity
      · have hhalf := R.half a ha
        have hb := neg_abs_le b
        have ha₂ : a ≤ 2 * R.low := by linarith
        have hgift : a' - (a + b) ≤ R.low := by
          rw [show a' = R.low from max_eq_left hlow.le]
          linarith [R.low_pos]
        calc R.price * (a' - (a + b)) ≤ R.price * R.low :=
              mul_le_mul_of_nonneg_left hgift (R.price_pos hη).le
          _ = η * R.rate (2 * R.low) := div_mul_cancel₀ _ R.low_pos.ne'
          _ ≤ η * R.rate a := by
              gcongr
              exact R.rate_anti a _ ha ha₂
          _ ≤ η * (R.rate a * R.len a) := by
              gcongr
              exact le_mul_of_one_le_right hrate.le hlen
    have h₅ : R.rate a * b ≤ R.rate a * (a' - a) :=
      mul_le_mul_of_nonneg_left (by linarith) hrate.le
    have h₆ : R.price * (a' + 0 - a - m.excess - w) = R.price * (a' - (a + b)) := by
      simp only [b]
      ring
    have h₇ : 0 ≤ η * (R.rate a * R.len a) := by positivity
    simp only [potential]
    rw [h₆]
    linarith
  · have hu : R.update w m = ⟨m.stat, m.excess + w, m.left - 1⟩ := ite_eq_right h
    have hcast : ((m.left - 1 : ℕ) : ℝ) = m.left - 1 := by
      rw [Nat.cast_sub hm.one_le, Nat.cast_one]
    have hsub : (R.len m.stat : ℝ) - (m.left - 1) = R.len m.stat - m.left + 1 := by ring
    have hg : R.gift w m = 0 := by
      rw [gift, hu]
      ring
    refine ⟨?_, hg.ge, ?_⟩
    · rw [hu]
      refine ⟨hm.low_le, by dsimp only; omega, (Nat.sub_le _ _).trans hm.le_len, ?_⟩
      dsimp only
      rwa [hcast, hsub]
    · rw [hg, hu, potential, mul_zero, add_zero]
      dsimp only
      rw [hcast, hsub]

end Rule

/-! ### The law of the play -/

variable {S X : Type*}

public section

/-- The current state, where `next x` is the state after the observation `x`. -/
@[expose]
def current (next : X → S) (s : S) : (n : ℕ) → (Fin n → X) → S
  | 0, _ => s
  | n + 1, h => next (h (Fin.last n))

end

/-- The memory after the observations `h`. -/
noncomputable def memory (R : Rule α C K η) (next : X → S) (w : S → X → ℝ) (s : S) :
    (n : ℕ) → (Fin n → X) → Memory
  | 0, _ => ⟨R.low, 0, R.len R.low⟩
  | n + 1, h => R.update (w (current next s n (Fin.init h)) (h (Fin.last n)))
      (memory R next w s n (Fin.init h))

theorem init_past (n : ℕ) (x : ℕ → X) :
    Fin.init (Trajectory.past (n + 1) x) = Trajectory.past n x := rfl

theorem last_past (n : ℕ) (x : ℕ → X) :
    Trajectory.past (n + 1) x (Fin.last n) = x n := rfl

variable [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

public section

/-- **An adaptive discount rate secures the limit of the values on average.** The states move by
`next`, the payoff of a stage is `payoff ω x`, and the values `v l` are close to `v₀` for small
`l`. There is a rule `rate` for the discount rate, as a function of the past, with the following
property. If at every stage the play yields at least `v l` for the current rate `l` in one step,
then the expected average payoff over `n ≥ N` stages is at least `v₀ s - ε`. The number `N`
depends neither on the initial state `s` nor on the law `p` of the play.

Reference: Mertens & Neyman, *Stochastic Games* (1981). -/
theorem exists_rate {next : X → S} {payoff : S → X → ℝ} {v : ℝ → S → ℝ} {v₀ : S → ℝ}
    {B ε : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hC : 0 ≤ C) (hB : ∀ ω x, |payoff ω x| ≤ B)
    (hv₀ : ∀ ω, |v₀ ω| ≤ B) (hv : ∀ l ∈ Ioc (0 : ℝ) 1, ∀ ω, |v l ω - v₀ ω| ≤ C * l ^ α)
    (hε : 0 < ε) :
    ∃ rate : S → (n : ℕ) → (Fin n → X) → ℝ, (∀ s n h, rate s n h ∈ Ioc (0 : ℝ) 1) ∧
      ∃ N : ℕ, ∀ (s : S) (p : (n : ℕ) → (Fin n → X) → StdSimplex ℝ X),
        (∀ n h, v (rate s n h) (current next s n h) ≤ (p n h).iConvexComb fun x =>
          rate s n h * payoff (current next s n h) x +
            (1 - rate s n h) * v (rate s n h) (next x)) →
        ∀ n ≥ N, n * (v₀ s - ε) ≤ ∫ x, ∑ t ∈ Finset.range n,
          payoff (current next s t (Trajectory.past t x)) (x t) ∂Trajectory.law p := by
  let η := ε / 10
  have hη : 0 < η := div_pos hε (by norm_num)
  let K := 2 * |B| + 5 * η
  have hK : 0 < K := by positivity
  obtain ⟨R⟩ := exists_rule hα hα₁ hC hK hη
  let w (ω : S) (x : X) : ℝ := payoff ω x - v₀ (next x) + 5 * η
  have hw (ω : S) (x : X) : |w ω x| ≤ K := by
    have h₁ := _root_.abs_le.mp ((hB ω x).trans (le_abs_self B))
    have h₂ := _root_.abs_le.mp ((hv₀ (next x)).trans (le_abs_self B))
    rw [_root_.abs_le]
    constructor <;> simp only [w, K] <;> linarith
  -- The memory is always valid.
  have hvalid (s : S) (n : ℕ) (h : Fin n → X) : R.Valid (memory R next w s n h) := by
    induction n with
    | zero => exact ⟨le_rfl, R.len_pos _, le_rfl, by simp [memory]⟩
    | succ n ih =>
      exact ((ih (Fin.init h)).step hη (hw _ _) (f := fun l => v l (next (h (Fin.last n))))
        fun l hl => hv l hl _).1
  have hrate (s : S) (n : ℕ) (h : Fin n → X) :
      R.rate (memory R next w s n h).stat ∈ Ioc (0 : ℝ) 1 :=
    ⟨R.rate_pos _ (hvalid s n h).low_le, R.rate_le_one _ (hvalid s n h).low_le⟩
  let D := R.low + (2 * |B| + 4 * η) / R.price
  refine ⟨fun s n h => R.rate (memory R next w s n h).stat, hrate, ⌈D / η⌉₊,
    fun s p hp n hn => ?_⟩
  let μ := Trajectory.law p
  let ω (n : ℕ) (x : ℕ → X) : S := current next s n (Trajectory.past n x)
  let m (n : ℕ) (x : ℕ → X) : Memory := memory R next w s n (Trajectory.past n x)
  let Φ (n : ℕ) (x : ℕ → X) : ℝ := R.potential (fun l => v l (ω n x)) (m n x)
  let g (n : ℕ) (x : ℕ → X) : ℝ := R.gift (w (ω n x) (x n)) (m n x)
  have hΦi (n : ℕ) : Integrable (Φ n) μ := Trajectory.integrable_past n fun h =>
    R.potential (fun l => v l (current next s n h)) (memory R next w s n h)
  have hgi (n : ℕ) : Integrable (g n) μ := Trajectory.integrable_past (n + 1) fun h =>
    R.gift (w (current next s n (Fin.init h)) (h (Fin.last n))) (memory R next w s n (Fin.init h))
  have hvi (n : ℕ) : Integrable (fun x => v₀ (ω n x)) μ :=
    Trajectory.integrable_past n fun h => v₀ (current next s n h)
  have hpi (n : ℕ) : Integrable (fun x => payoff (ω n x) (x n)) μ :=
    Trajectory.integrable_past (n + 1) fun h =>
      payoff (current next s n (Fin.init h)) (h (Fin.last n))
  -- The potential grows at least by the price of the gifts.
  have hgrow (n : ℕ) : (∫ x, Φ n x ∂μ) + R.price * ∫ x, g n x ∂μ ≤ ∫ x, Φ (n + 1) x ∂μ := by
    let F (h : Fin n → X) (y : X) : ℝ :=
      R.potential (fun l => v l (next y))
        (R.update (w (current next s n h) y) (memory R next w s n h)) -
      R.price * R.gift (w (current next s n h) y) (memory R next w s n h)
    have hF (h : Fin n → X) :
        R.potential (fun l => v l (current next s n h)) (memory R next w s n h) ≤
          (p n h).iConvexComb (F h) := by
      have hm := hvalid s n h
      have hl := hrate s n h
      have hph := hp n h
      set a := memory R next w s n h
      set l := R.rate a.stat with hldef
      set z := current next s n h
      let c : ℝ := l * a.excess - R.tail a.stat - 4 * η * (l * (R.len a.stat - a.left))
      calc R.potential (fun l => v l z) a = v l z + c := by
            simp only [Rule.potential, c, ← hldef]
            ring
        _ ≤ (p n h).iConvexComb (fun x => l * payoff z x + (1 - l) * v l (next x)) + c := by
            gcongr
        _ = (p n h).iConvexComb (fun x => l * payoff z x + (1 - l) * v l (next x) + c) :=
            (iConvexComb_add_const _ _ _).symm
        _ ≤ (p n h).iConvexComb (F h) := by
            refine iConvexComb_mono fun x _ => ?_
            have h₁ := (hm.step hη (hw z x) (f := fun l => v l (next x))
              fun l hl => hv l hl _).2.2
            have h₂ := (_root_.abs_le.mp ((hv l hl (next x)).trans (R.close _ hm.low_le))).1
            have h₃ := mul_le_mul_of_nonneg_left h₂ hl.1.le
            simp only [F, c]
            simp only [← hldef, w] at h₁ ⊢
            linarith
    have h₁ : ∫ x, Φ n x ∂μ ≤ ∫ x, F (Trajectory.past n x) (x n) ∂μ := by
      rw [Trajectory.integral_step p n F]
      exact integral_mono (hΦi n)
        (Trajectory.integrable_past n fun h => (p n h).iConvexComb (F h)) fun x => hF _
    have h₂ : ∫ x, F (Trajectory.past n x) (x n) ∂μ =
        (∫ x, Φ (n + 1) x ∂μ) - R.price * ∫ x, g n x ∂μ := by
      rw [← integral_const_mul, ← integral_sub (hΦi (n + 1)) ((hgi n).const_mul _)]
      rfl
    linarith
  have hΦ₀ : v₀ s - 2 * η ≤ ∫ x, Φ 0 x ∂μ := by
    have h : ∀ x, Φ 0 x = v (R.rate R.low) s - R.tail R.low := fun x => by
      simp only [Φ, ω, m, current, memory, Rule.potential]
      ring
    simp only [h, integral_const, probReal_univ, one_smul]
    have h₁ := (_root_.abs_le.mp ((hv _ ⟨R.rate_pos _ le_rfl, R.rate_le_one _ le_rfl⟩ s).trans
      (R.close _ le_rfl))).1
    linarith [R.tail_low]
  have hg₀ (n : ℕ) (x : ℕ → X) : 0 ≤ g n x :=
    ((hvalid s n _).step hη (hw _ _) (f := fun l => v l (next (x n)))
      fun l hl => hv l hl _).2.1
  have hprice := R.price_pos hη
  have hsum (n : ℕ) : v₀ s - 2 * η + R.price * ∑ t ∈ Finset.range n, ∫ x, g t x ∂μ ≤
      ∫ x, Φ n x ∂μ := by
    induction n with
    | zero => simpa using hΦ₀
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hgrow n]
  have hΦv (n : ℕ) : ∫ x, Φ n x ∂μ ≤ (∫ x, v₀ (ω n x) ∂μ) + 2 * η := by
    have h : ∫ x, Φ n x ∂μ ≤ ∫ x, (v₀ (ω n x) + 2 * η) ∂μ := by
      refine integral_mono (hΦi n) ((hvi n).add (integrable_const _)) fun x => ?_
      have hm := hvalid s n (Trajectory.past n x)
      have hl := hrate s n (Trajectory.past n x)
      have h₁ := (_root_.abs_le.mp ((hv _ hl (ω n x)).trans (R.close _ hm.low_le))).2
      have h₂ := hm.rate_mul_abs_le hK.le
      have h₃ := mul_le_mul_of_nonneg_left (le_abs_self (m n x).excess) hl.1.le
      have h₄ := R.tail_nonneg _ hm.low_le
      have h₅ : 0 ≤ 4 * η * (R.rate (m n x).stat * (R.len (m n x).stat - (m n x).left)) :=
        mul_nonneg (by positivity) (mul_nonneg hl.1.le
          (sub_nonneg.mpr (by exact_mod_cast hm.le_len)))
      simp only [Φ, Rule.potential]
      linarith
    rwa [integral_add (hvi n) (integrable_const _), integral_const, probReal_univ,
      one_smul] at h
  have hgs₀ (n : ℕ) : 0 ≤ ∑ t ∈ Finset.range n, ∫ x, g t x ∂μ :=
    Finset.sum_nonneg fun t _ => integral_nonneg (hg₀ t)
  -- The limit value hardly falls, and the gifts are bounded.
  have hval (n : ℕ) : v₀ s - 4 * η ≤ ∫ x, v₀ (ω n x) ∂μ := by
    linarith [hsum n, hΦv n, mul_nonneg hprice.le (hgs₀ n)]
  have hgs (n : ℕ) : ∑ t ∈ Finset.range n, ∫ x, g t x ∂μ ≤ (2 * |B| + 4 * η) / R.price := by
    rw [le_div_iff₀' hprice]
    have h₁ : ∫ x, v₀ (ω n x) ∂μ ≤ |B| := by
      have h := integral_mono (hvi n) (integrable_const |B|) fun x =>
        (le_abs_self _).trans ((hv₀ (ω n x)).trans (le_abs_self B))
      rwa [integral_const, probReal_univ, one_smul] at h
    have h₂ := (_root_.abs_le.mp ((hv₀ s).trans (le_abs_self B))).1
    linarith [hsum n, hΦv n]
  -- The memory keeps the sum of all payoffs.
  have hpath (n : ℕ) (x : ℕ → X) : (m n x).stat + (m n x).excess =
      R.low + ∑ t ∈ Finset.range n, (payoff (ω t x) (x t) - v₀ (ω (t + 1) x) + 5 * η + g t x) := by
    induction n with
    | zero => simp [m, memory]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      have h : (m (n + 1) x).stat + (m (n + 1) x).excess =
          (m n x).stat + (m n x).excess + w (ω n x) (x n) + g n x := by
        have h₁ : m (n + 1) x = R.update (w (ω n x) (x n)) (m n x) := rfl
        rw [h₁]
        simp only [g, Rule.gift]
        ring
      rw [h, add_assoc]
      rfl
  have hlow (x : ℕ → X) : -R.low - 5 * η * n +
      ∑ t ∈ Finset.range n, (v₀ (ω (t + 1) x) - g t x) ≤
        ∑ t ∈ Finset.range n, payoff (ω t x) (x t) := by
    have hm := hvalid s n (Trajectory.past n x)
    have h₁ := (_root_.abs_le.mp (hm.abs_le_half hK.le)).1
    have h₂ : 0 < (m n x).stat := R.low_pos.trans_le hm.low_le
    have h₃ := hpath n x
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at h₃ ⊢
    linarith
  have hint : -R.low - 5 * η * n + ∑ t ∈ Finset.range n,
      ((∫ x, v₀ (ω (t + 1) x) ∂μ) - ∫ x, g t x ∂μ) ≤
        ∫ x, ∑ t ∈ Finset.range n, payoff (ω t x) (x t) ∂μ := by
    have hi (t : ℕ) : Integrable (fun x => v₀ (ω (t + 1) x) - g t x) μ := (hvi _).sub (hgi t)
    have h := integral_mono ((integrable_const (-R.low - 5 * η * n)).add
      (integrable_finsetSum (Finset.range n) fun t _ => hi t))
      (integrable_finsetSum (Finset.range n) fun t _ => hpi t) hlow
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun t _ => hi t),
      integral_const, probReal_univ, one_smul, integral_finsetSum _ fun t _ => hi t] at h
    simpa only [integral_sub (hvi _) (hgi _)] using h
  refine le_trans ?_ hint
  have h₁ : n * (v₀ s - 4 * η) ≤ ∑ t ∈ Finset.range n, ∫ x, v₀ (ω (t + 1) x) ∂μ := by
    simpa using Finset.card_nsmul_le_sum (Finset.range n) _ _ fun t _ => hval (t + 1)
  have h₂ : D ≤ n * η := by
    rw [← div_le_iff₀ hη]
    exact Nat.ceil_le.mp hn
  have h₃ : ε = 10 * η := by simp only [η]; ring
  rw [Finset.sum_sub_distrib, h₃]
  simp only [D] at h₂
  linarith [hgs n]

end

end GameTheoryLib.AdaptiveRate
