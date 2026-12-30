module

public import GameTheoryLib.Repeated.Stochastic.Asymptotic
public import GameTheoryLib.Repeated.Stochastic.Discounted

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.ZeroSum.Minimax
import GameTheoryLib.Repeated.Stochastic.AdaptiveRate

/-!
# The undiscounted stochastic game

A finite zero-sum stochastic game has a uniform value (Mertens and Neyman). For every `ε > 0`,
each player has one strategy that secures the value up to `ε` on average in every long game,
whatever the other player does. The strategy does not depend on the length of the game. The uniform
value is unique, and it is the limit of the normalized discounted values.

The discount factor of the game plays no role in the law of the play or in the stage costs, and so
the results hold for all values of this field.
-/

namespace GameTheoryLib.ZeroSumStochasticGame

public section

open Convexity Filter MathlibExtras MeasureTheory Set Topology

variable {S U W : Type*} [Finite S] [Finite U] [Finite W] (G : ZeroSumStochasticGame S U W)

/-- The expected average cost of the first `n` stages. -/
@[expose]
noncomputable def averageCost (s : S) (σ : Strategy S U W U) (τ : Strategy S U W W) (n : ℕ) : ℝ :=
  (∫ x, ∑ t ∈ Finset.range n, G.stage s t x ∂G.pathMeasure s σ τ) / n

/-- The average cost is the average of the expected stage costs. -/
theorem averageCost_eq_sum (s : S) (σ : Strategy S U W U) (τ : Strategy S U W W) (n : ℕ) :
    G.averageCost s σ τ n =
      (∑ t ∈ Finset.range n, ∫ x, G.stage s t x ∂G.pathMeasure s σ τ) / n := by
  rw [averageCost, integral_finsetSum _ fun t _ => G.integrable_stage s t]

/-- Bound the total cost of `n` stages by dynamic programming: `V k` bounds the cost of the next `k`
stages if it falls on average by at least the cost of a step. -/
theorem integral_sum_stage_le {σ : Strategy S U W U} {τ : Strategy S U W W} {V : ℕ → S → ℝ}
    (h₀ : ∀ s, 0 ≤ V 0 s) (s : S)
    (hV : ∀ k n (h : History S U W n), (G.stepDist (current h) (σ n h) (τ n h)).iConvexComb
      (fun z => G.cost (current h) z.row z.col + V k z.next) ≤ V (k + 1) (current h)) (n : ℕ) :
    ∫ x, ∑ t ∈ Finset.range n, G.stage s t x ∂G.pathMeasure s σ τ ≤ V n s := by
  let μ := G.pathMeasure s σ τ
  have hs (j : ℕ) : Integrable (fun x => ∑ t ∈ Finset.range j, G.stage s t x) μ :=
    integrable_finsetSum _ fun t _ => G.integrable_stage s t
  have hVi (k j : ℕ) : Integrable (fun x => V k (state s j x)) μ :=
    Trajectory.integrable_past j fun h => V k (current (s, h))
  have key (j k : ℕ) : (∫ x, ∑ t ∈ Finset.range j, G.stage s t x ∂μ) +
      ∫ x, V k (state s j x) ∂μ ≤ V (j + k) s := by
    induction j generalizing k with
    | zero => simp
    | succ j ih =>
      have hstep : ∫ x, (G.stage s j x + V k (state s (j + 1) x)) ∂μ ≤
          ∫ x, V (k + 1) (state s j x) ∂μ := by
        refine (Trajectory.integral_step (G.playDist s σ τ) j fun h z =>
          G.cost (current (s, h)) z.row z.col + V k z.next).le.trans ?_
        exact integral_mono (Trajectory.integrable_past j fun h =>
          (G.playDist s σ τ j h).iConvexComb fun z =>
            G.cost (current (s, h)) z.row z.col + V k z.next) (hVi _ _) fun x => hV k j _
      rw [integral_add (G.integrable_stage s j) (hVi _ _)] at hstep
      simp only [Finset.sum_range_succ]
      rw [integral_add (hs j) (G.integrable_stage s j), add_right_comm j 1 k, add_assoc j k 1]
      linarith [ih (k + 1)]
  have h := key n 0
  have hnonneg : 0 ≤ ∫ x, V 0 (state s n x) ∂μ := integral_nonneg fun x => h₀ _
  rw [add_zero] at h
  linarith

/-- `v` is the uniform value: for every `ε > 0`, each player has a strategy that secures `v` up to
`ε` on average in all sufficiently long games and from every initial state. The row player
minimizes the costs.

Reference: Mertens & Neyman, *Stochastic Games* (1981). -/
@[expose]
def IsUniformValue (v : S → ℝ) : Prop :=
  ∀ ε > 0, ∃ (σ : Strategy S U W U) (τ : Strategy S U W W) (N : ℕ), ∀ n ≥ N, ∀ s,
    (∀ τ', G.averageCost s σ τ' n ≤ v s + ε) ∧ ∀ σ', v s - ε ≤ G.averageCost s σ' τ n

variable {G} in
/-- There is at most one uniform value. -/
theorem IsUniformValue.unique {v v' : S → ℝ} (h : G.IsUniformValue v) (h' : G.IsUniformValue v') :
    v = v' := by
  have key {v v' : S → ℝ} (h : G.IsUniformValue v) (h' : G.IsUniformValue v') (s : S) :
      v s ≤ v' s := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨_, τ, N, hN⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨σ, _, N', hN'⟩ := h' (ε / 2) (half_pos hε)
    have h₁ := (hN (max N N') (le_max_left _ _) s).2 σ
    have h₂ := (hN' (max N N') (le_max_right _ _) s).1 τ
    linarith
  exact funext fun s => (key h h' s).antisymm (key h' h s)

variable [Nonempty U] [Nonempty W]

/-- Optimal mixtures in the one-stage game with the rate `l` bound the expected cost of a step
together with the next value. -/
private theorem exists_stage_optimal (l : ℝ) (hl : l ∈ Ioc 0 1) (s : S) :
    ∃ (p : MixedStrategy U) (q : MixedStrategy W),
      (∀ q', (G.stepDist s p q').iConvexComb (fun z => l * G.cost s z.row z.col +
        (1 - l) * G.normalizedValue l z.next) ≤ G.normalizedValue l s) ∧
      ∀ p', G.normalizedValue l s ≤ (G.stepDist s p' q).iConvexComb fun z =>
        l * G.cost s z.row z.col + (1 - l) * G.normalizedValue l z.next := by
  let H := G.withDiscount (1 - l) (sub_nonneg.mpr hl.2) (sub_lt_self 1 hl.1)
  obtain ⟨p, q, h⟩ := (H.auxiliary H.value s).exists_mixed_saddlePoint
  have hN (t : S) : G.normalizedValue l t = l * H.value t := normalizedValue_eq hl t
  have hv : H.value s = (H.auxiliary H.value s).expectedCost p q := by
    rw [← H.shapley_eq_of_saddle h, H.shapley_value]
  have hstep (p' : MixedStrategy U) (q' : MixedStrategy W) :
      (G.stepDist s p' q').iConvexComb (fun z => l * G.cost s z.row z.col +
        (1 - l) * G.normalizedValue l z.next) =
      l * (H.auxiliary H.value s).expectedCost p' q' := by
    rw [← H.stepDist_auxiliary, ← iConvexComb_const_mul]
    refine iConvexComb_congr fun z _ => ?_
    rw [hN]
    simp only [H, withDiscount]
    ring
  refine ⟨p, q, fun q' => ?_, fun p' => ?_⟩
  · rw [hstep, hN, hv]
    exact mul_le_mul_of_nonneg_left (h p q') hl.1.le
  · rw [hstep, hN, hv]
    exact mul_le_mul_of_nonneg_left (h p' q) hl.1.le

omit [Finite S] [Finite U] [Finite W] [Nonempty U] [Nonempty W] in
private theorem current_eq (s : S) (n : ℕ) (h : Fin n → Step S U W) :
    AdaptiveRate.current Step.next s n h = current (s, h) := by
  cases n <;> rfl

/-- **The uniform value exists.** It is the limit of the normalized discounted values.

Reference: Mertens & Neyman, *Stochastic Games* (1981). -/
theorem isUniformValue_limitValue : G.IsUniformValue G.limitValue := by
  intro ε hε
  obtain ⟨C, a, hC, ha, ha₁, hv⟩ := G.exists_abs_normalizedValue_sub_le
  obtain ⟨B, -, hB⟩ := G.exists_abs_cost_le
  have hlim (s : S) : |G.limitValue s| ≤ B := by
    refine le_of_tendsto (G.tendsto_normalizedValue s).abs ?_
    filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with l hl
    exact G.abs_normalizedValue_le hB hl s
  classical
  choose! p q hp hq using G.exists_stage_optimal
  -- The column player follows the costs, and the row player their negatives.
  obtain ⟨r, hr, N, hN⟩ := AdaptiveRate.exists_rate (next := Step.next)
    (payoff := fun s (z : Step S U W) => G.cost s z.row z.col) (v := G.normalizedValue)
    (v₀ := G.limitValue) ha ha₁ hC (fun _ _ => hB _ _ _) hlim hv hε
  obtain ⟨r', hr', N', hN'⟩ := AdaptiveRate.exists_rate (next := Step.next)
    (payoff := fun s (z : Step S U W) => -G.cost s z.row z.col)
    (v := fun l s => -G.normalizedValue l s) (v₀ := fun s => -G.limitValue s) (B := B)
    ha ha₁ hC (fun _ _ => by simpa using hB _ _ _) (fun s => by simpa using hlim s)
    (fun l hl s => by simpa only [neg_sub_neg, abs_sub_comm] using hv l hl s) hε
  refine ⟨fun n h => p (r' h.1 n h.2) (current h), fun n h => q (r h.1 n h.2) (current h),
    max (max N N') 1, fun n hn s => ⟨fun τ' => ?_, fun σ' => ?_⟩⟩
  all_goals
    have hn₀ : (0 : ℝ) < n := by
      exact_mod_cast one_pos.trans_le ((le_max_right _ _).trans hn)
  · have h := hN' s (G.playDist s (fun n h => p (r' h.1 n h.2) (current h)) τ')
      (fun n h => by
        have := hp _ (hr' s n h) (current (s, h)) (τ' n (s, h))
        rw [current_eq]
        rw [← neg_le_neg_iff] at this
        refine this.trans (le_of_eq ?_)
        rw [← neg_one_mul, ← iConvexComb_const_mul]
        exact iConvexComb_congr fun z _ => by ring)
      n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
    simp only [current_eq, Finset.sum_neg_distrib, integral_neg] at h
    rw [averageCost, div_le_iff₀ hn₀]
    have h' : ∫ x, ∑ t ∈ Finset.range n, G.stage s t x
        ∂G.pathMeasure s (fun n h => p (r' h.1 n h.2) (current h)) τ' ≤
          -(n * (-G.limitValue s - ε)) := le_neg_of_le_neg h
    linarith
  · have h := hN s (G.playDist s σ' fun n h => q (r h.1 n h.2) (current h))
      (fun n h => by
        rw [current_eq]
        exact hq _ (hr s n h) (current (s, h)) (σ' n (s, h)))
      n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
    simp only [current_eq] at h
    rw [averageCost, le_div_iff₀ hn₀, mul_comm]
    exact h

variable {G} in
/-- The uniform value is the limit of the normalized discounted values. -/
theorem IsUniformValue.eq_limitValue {v : S → ℝ} (h : G.IsUniformValue v) : v = G.limitValue :=
  h.unique G.isUniformValue_limitValue

end

end GameTheoryLib.ZeroSumStochasticGame
