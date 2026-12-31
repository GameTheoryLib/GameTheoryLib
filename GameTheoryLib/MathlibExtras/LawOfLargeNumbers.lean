module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weak law of large numbers

The weight of an event is monotone and subadditive, and it satisfies Markov's inequality. Over many
independent draws, the sum of a function is close to its mean with high probability. The laws are
finitely supported, so no measure theory is needed.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Filter Topology

variable {ι : Type*} (p : StdSimplex ℝ ι)

/-- The weight of an event is not negative. -/
theorem eventWeight_nonneg (s : Set ι) : 0 ≤ eventWeight p s := by
  rw [eventWeight, ← iConvexComb_const p (0 : ℝ)]
  exact iConvexComb_mono fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) i

variable {p} in
/-- The weight of an event is monotone. Only the points of the support matter. -/
theorem eventWeight_mono {s t : Set ι} (h : ∀ i ∈ p.weights.support, i ∈ s → i ∈ t) :
    eventWeight p s ≤ eventWeight p t := by
  classical
  refine iConvexComb_mono fun i hi => ?_
  simp only [Set.indicator_apply]
  split_ifs with h₁ h₂
  · rfl
  · exact absurd (h i hi h₁) h₂
  · exact zero_le_one
  · rfl

/-- The weight of an event is at most one. -/
theorem eventWeight_le_one (s : Set ι) : eventWeight p s ≤ 1 :=
  (eventWeight_mono fun _ _ _ => Set.mem_univ _).trans_eq (eventWeight_univ p)

/-- The weights of an event and its complement add up to one. -/
theorem eventWeight_compl (s : Set ι) : eventWeight p sᶜ = 1 - eventWeight p s := by
  rw [eventWeight, eventWeight, ← iConvexComb_const p (1 : ℝ), ← iConvexComb_sub]
  refine iConvexComb_congr fun i _ => ?_
  by_cases h : i ∈ s <;> simp [h]

/-- The weight of an event is at most the total weight of two events that cover it. -/
theorem eventWeight_le_add {s t u : Set ι} (h : s ⊆ t ∪ u) :
    eventWeight p s ≤ eventWeight p t + eventWeight p u := by
  have hsum : eventWeight p t + eventWeight p u =
      p.iConvexComb fun i => ∑ b : Bool, (if b then t else u).indicator (fun _ => (1 : ℝ)) i := by
    rw [iConvexComb_finsetSum]
    simp [eventWeight]
  rw [hsum]
  refine iConvexComb_mono fun i _ => ?_
  have h₀ (v : Set ι) : 0 ≤ v.indicator (fun _ => (1 : ℝ)) i :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) i
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  by_cases hi : i ∈ s
  · rcases h hi with h | h <;> rw [Set.indicator_of_mem hi, Set.indicator_of_mem h]
    · exact le_add_of_nonneg_right (h₀ u)
    · exact le_add_of_nonneg_left (h₀ t)
  · rw [Set.indicator_of_notMem hi]
    exact add_nonneg (h₀ t) (h₀ u)

/-- On a finite type, the weight of an event is the sum of the weights of its points. -/
theorem eventWeight_eq_sum [Fintype ι] (s : Set ι) [DecidablePred (· ∈ s)] :
    eventWeight p s = ∑ i with i ∈ s, p.weights i := by
  rw [eventWeight, iConvexComb_eq_univ_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [h]

/-- The weight of an event under the image of a law. -/
theorem eventWeight_map {κ : Type*} (f : ι → κ) (s : Set κ) :
    eventWeight (p.map f) s = eventWeight p (f ⁻¹' s) := by
  rw [eventWeight, iConvexComb_map]
  rfl

/-- The weight of an event under a mixture is the average weight. -/
theorem eventWeight_iConvexComb {κ : Type*} (q : ι → StdSimplex ℝ κ) (s : Set κ) :
    eventWeight (p.iConvexComb q) s = p.iConvexComb fun i => eventWeight (q i) s :=
  (iConvexComb_assoc ..).symm

/-- **Markov's inequality** for finitely supported laws. -/
theorem mul_eventWeight_le {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (c : ℝ) :
    c * eventWeight p {i | c ≤ f i} ≤ p.iConvexComb f := by
  rw [eventWeight, ← iConvexComb_const_mul]
  refine iConvexComb_mono fun i _ => ?_
  by_cases h : c ≤ f i
  · simp [h]
  · simpa [h] using hf i

variable (f : ι → ℝ)

/-- **Chebyshev's inequality** for the sum of `n` independent draws: a deviation by `n δ` from the
mean has probability at most `V / (n δ²)`, where `V` is the variance of a single draw. -/
theorem eventWeight_deviation_le {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    eventWeight (independentProduct fun _ : Fin n => p)
        {x | n * δ ≤ |∑ i, f (x i) - n * p.iConvexComb f|} ≤
      (p.iConvexComb fun i => (f i - p.iConvexComb f) ^ 2) / δ ^ 2 / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h₂ := iConvexComb_sq_sum (fun _ : Fin n => p) Finset.univ
    (fun _ i => f i - p.iConvexComb f) fun _ _ => by
      rw [iConvexComb_sub, iConvexComb_const, sub_self]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h₂
  have h := mul_eventWeight_le (independentProduct fun _ : Fin n => p)
    (f := fun x => (∑ i, f (x i) - n * p.iConvexComb f) ^ 2) (fun _ => sq_nonneg _) ((n * δ) ^ 2)
  rw [h₂] at h
  have hset : {x : Fin n → ι | (n * δ) ^ 2 ≤ (∑ i, f (x i) - n * p.iConvexComb f) ^ 2} =
      {x | n * δ ≤ |∑ i, f (x i) - n * p.iConvexComb f|} :=
    Set.ext fun x => by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sq_abs (∑ i, f (x i) - _)]
      exact pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero
  rw [hset] at h
  rw [div_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hn'
  linarith

/-- **The weak law of large numbers.** The probability that the sum of `n` independent draws
deviates from its mean by at least `n δ` goes to zero. -/
theorem tendsto_eventWeight_deviation {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => eventWeight (independentProduct fun _ : Fin n => p)
      {x | n * δ ≤ |∑ i, f (x i) - n * p.iConvexComb f|}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun n => eventWeight_nonneg _ _)
    ((eventually_gt_atTop 0).mono fun n hn => eventWeight_deviation_le p f hn hδ) ?_
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- The sum of independent draws exceeds a value below its mean, with probability near one. -/
theorem tendsto_eventWeight_sum_le {c : ℝ} (hc : c < p.iConvexComb f) :
    Tendsto (fun n : ℕ => eventWeight (independentProduct fun _ : Fin n => p)
      {x | ∑ i, f (x i) ≤ n * c}) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => eventWeight_nonneg _ _) (fun n => eventWeight_mono fun x _ hx => ?_)
    (tendsto_eventWeight_deviation p f (sub_pos.mpr hc))
  rw [Set.mem_ofPred_eq] at hx ⊢
  refine le_trans ?_ (neg_le_abs _)
  linarith

/-- The sum of independent draws stays below a value above its mean, with probability near one. -/
theorem tendsto_eventWeight_le_sum {c : ℝ} (hc : p.iConvexComb f < c) :
    Tendsto (fun n : ℕ => eventWeight (independentProduct fun _ : Fin n => p)
      {x | n * c ≤ ∑ i, f (x i)}) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => eventWeight_nonneg _ _) (fun n => eventWeight_mono fun x _ hx => ?_)
    (tendsto_eventWeight_deviation p f (sub_pos.mpr hc))
  rw [Set.mem_ofPred_eq] at hx ⊢
  refine le_trans ?_ (le_abs_self _)
  linarith

end

end GameTheoryLib.MathlibExtras
