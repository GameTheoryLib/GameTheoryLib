module

public import GameTheoryLib.Information.Communication.ScalarCheapTalk
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Atoms at a cheap-talk threshold

On two equally likely states, dropping a singleton at a threshold changes the receiver's
loss. On three equally likely states, a sender can split the middle atom between two
messages and obtain an equilibrium payoff pair impossible with a deterministic report.
Both examples use unrestricted real actions.

These examples test the treatment of atoms in Yüksel & Başar, *Stochastic Teams,
Games, and Control under Information Constraints* (2024), Theorem 18.2.3 and
Remark 18.2.6. Both biases have the opposite sign from the book's convention.
-/

namespace GameTheoryLib.Examples.ThresholdAdvice

@[expose] public section

open Convexity MathlibExtras SenderReceiverGame

/-- Two equiprobable source values, zero and one. -/
noncomputable def coin : StdSimplex ℝ (Fin 2) := .barycenter

/-- The higher type is indifferent between the two source values. -/
noncomputable def binary : SenderReceiverGame (Fin 2) ℝ :=
  quadratic (fun i => (i : ℝ)) (-1 / 2)

/-- The spacing bound holds with equality and both actions are reached. -/
theorem isCheapTalkEquilibrium_truth :
    binary.IsCheapTalkEquilibrium coin (.deterministic id) (.deterministic (fun i => (i : ℝ))) := by
  refine IsOptimalRule.isCheapTalkEquilibrium (isOptimalRule_quadratic_iff.mpr ?_) ?_
  · intro m
    rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum]
    fin_cases m <;> norm_num [Fin.sum_univ_two, Experiment.deterministic]
  · intro ω _ m n hm
    obtain rfl : ω = m := by simpa [Experiment.deterministic, Finsupp.single_apply] using hm
    fin_cases ω <;> fin_cases n <;> norm_num [binary, quadratic, quadraticOn, Real.norm_eq_abs]

/-- With one message the best action is the prior mean. -/
theorem isCheapTalkEquilibrium_pool :
    binary.IsCheapTalkEquilibrium coin (fun _ => .single ()) (fun _ => .single (1 / 2)) := by
  have he : (coin.iConvexComb fun i => (i : ℝ)) = 1 / 2 := by
    rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
    norm_num [coin, StdSimplex.weights_barycenter_apply]
  simpa only [he, binary] using isCheapTalkEquilibrium_quadratic_const
    (fun i : Fin 2 => (i : ℝ)) (-1 / 2) coin (.single ())

/-- Removing the boundary singleton raises receiver loss from zero to one quarter. -/
theorem receiverPayoffs_binary :
    binary.receiverPolicyPayoff coin (.deterministic id) (.deterministic (fun i => (i : ℝ))) = 0 ∧
    binary.receiverPolicyPayoff coin (fun _ => .single ()) (fun _ => .single (1 / 2)) = -1 / 4 := by
  constructor
  · exact quadratic_receiverPolicyPayoff_eq_zero_iff.mpr fun _ _ => by
      simp [Experiment.postprocess, Experiment.deterministic]
  · simp only [receiverPolicyPayoff, Experiment.postprocess, iConvexComb_single]
    rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
    norm_num [coin, StdSimplex.weights_barycenter_apply, binary, quadratic, quadraticOn,
      Real.norm_eq_abs]

/-- The three source values are zero, one and two, with equal probabilities. -/
noncomputable def prior : StdSimplex ℝ (Fin 3) := .barycenter

/-- The middle type's ideal point is `37 / 40`. -/
noncomputable def game : SenderReceiverGame (Fin 3) ℝ :=
  quadratic (fun i => (i : ℝ)) (-3 / 40)

/-- Only the middle type randomizes, reporting low with probability one third. -/
noncomputable def report : Experiment (Fin 3) Bool :=
  ![.single false, .duple false true (s := 1 / 3) (t := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num), .single true]

/-- The two posterior means straddle the middle type's ideal point symmetrically. -/
noncomputable def reply (m : Bool) : ℝ := if m then 8 / 5 else 1 / 4

private theorem average (f : Fin 3 → ℝ) :
    prior.iConvexComb f = (f 0 + f 1 + f 2) / 3 := by
  rw [iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  simp [prior, StdSimplex.weights_barycenter_apply]
  ring

/-- Splitting the middle atom at the threshold is an equilibrium. -/
theorem isCheapTalkEquilibrium_report :
    game.IsCheapTalkEquilibrium prior report (.deterministic reply) := by
  refine IsOptimalRule.isCheapTalkEquilibrium (isOptimalRule_quadratic_iff.mpr ?_) ?_
  · intro m
    rw [weights_iConvexComb_apply, average, average]
    cases m <;> norm_num [report, reply, StdSimplex.duple, Finsupp.single_apply]
  · intro ω _ m n hm
    fin_cases ω <;> cases m <;> simp [report] at hm <;> cases n <;>
      norm_num [game, quadratic, quadraticOn, Real.norm_eq_abs, reply]

/-- The resulting receiver loss is thirteen sixtieths. -/
theorem receiverPolicyPayoff_report :
    game.receiverPolicyPayoff prior report (.deterministic reply) = -13 / 60 := by
  rw [receiverPolicyPayoff_deterministic, expectedReceiverPayoff, average]
  simp only [iConvexComb_eq_univ_sum, Fintype.sum_bool]
  norm_num [report, reply, game, quadratic, quadraticOn, Real.norm_eq_abs,
    StdSimplex.duple, Finsupp.single_apply]

/-- Every deterministic report induces one of just three receiver payoffs against
a best response. This includes randomized replies on arbitrary message alphabets.
The five possible partitions of three points give three different losses. -/
theorem receiverPolicyPayoff_deterministic_mem {M : Type*} {f : Fin 3 → M} {ρ : Experiment M ℝ}
    (h : game.IsReceiverBestResponse prior (.deterministic f) ρ) :
    game.receiverPolicyPayoff prior (.deterministic f) ρ ∈ ({0, -1 / 6, -2 / 3} : Set ℝ) := by
  classical
  let σ := Experiment.deterministic f
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior prior σ
  have hr (i : Fin 3) : ρ (f i) = .single
      ((prior.iConvexComb fun j => (σ j).weights (f i) * (j : ℝ)) /
        (prior.iConvexComb σ).weights (f i)) := by
    have hm : f i ∈ (prior.iConvexComb σ).weights.support :=
      mem_support_iConvexComb_iff.mpr ⟨i, by
        norm_num [prior, Finsupp.mem_support_iff, StdSimplex.weights_barycenter_apply],
        by simp [σ, Experiment.deterministic]⟩
    rw [(isReceiverBestResponse_quadratic_iff hq).mp h _ hm]
    congr 1
    rw [eq_div_iff (Finsupp.mem_support_iff.mp hm), mul_comm]
    exact hq _ _
  rw [receiverPolicyPayoff, average]
  simp only [Experiment.postprocess, Experiment.deterministic, iConvexComb_single, id_eq, hr,
    weights_iConvexComb_apply, average, σ, game, quadratic, quadraticOn, Real.norm_eq_abs]
  by_cases h₀₁ : f 0 = f 1
  · by_cases h₁₂ : f 1 = f 2 <;>
      norm_num [Finsupp.single_apply, h₀₁, h₁₂, eq_comm (a := f 2) (b := f 1)]
  by_cases h₀₂ : f 0 = f 2
  · have h₂₁ : f 2 ≠ f 1 := h₀₂ ▸ h₀₁
    norm_num [Finsupp.single_apply, h₀₂, h₂₁, h₂₁.symm]
  by_cases h₁₂ : f 1 = f 2
  · norm_num [Finsupp.single_apply, h₁₂, h₀₂, Ne.symm h₀₂]
  norm_num [Finsupp.single_apply, h₀₁, Ne.symm h₀₁, h₀₂, Ne.symm h₀₂, h₁₂, Ne.symm h₁₂]

/-- No deterministic report can reproduce the split atom's receiver payoff in equilibrium. -/
theorem receiverPolicyPayoff_ne_report {M : Type*} {f : Fin 3 → M} {ρ : Experiment M ℝ}
    (h : game.IsReceiverBestResponse prior (.deterministic f) ρ) :
    game.receiverPolicyPayoff prior (.deterministic f) ρ ≠
      game.receiverPolicyPayoff prior report (.deterministic reply) := by
  intro he
  have hm := receiverPolicyPayoff_deterministic_mem h
  rw [he, receiverPolicyPayoff_report] at hm
  norm_num at hm

end

end GameTheoryLib.Examples.ThresholdAdvice
