module

public import GameTheoryLib.Information.Communication.PolicyGame
public import GameTheoryLib.Information.Communication.Persuasion

import GameTheoryLib.Information.Experiments.Blackwell
import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Stackelberg responses to a signaling policy

For a fixed experiment the receiver can resolve indifference in either direction
at each reached posterior. The resulting payoff is the same for every response
under that rule, including randomized ones. Direct recommendations preserve both
selections. Existence of an optimal experiment is a separate question.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), Remark 9.2.4 and §18.1, pp. 669–670.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω M A : Type*} (G : SenderReceiverGame Ω A)

/-- The sender payoff at a belief under the indicated receiver tie rule.
For finite nonempty actions these extrema are attained among receiver best actions.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), Remark 9.2.4, with maximized payoffs. -/
@[expose]
noncomputable def senderValueFor (rule : TieBreaking) (q : StdSimplex ℝ Ω) : ℝ :=
  match rule with
  | .optimistic => G.senderValue q
  | .pessimistic => ⨅ a : {a // G.IsBestResponse q a},
      q.iConvexComb fun ω => G.senderPayoff ω a

@[simp]
theorem senderValueFor_optimistic :
    G.senderValueFor .optimistic = G.senderValue := rfl

variable [Finite A] {μ : StdSimplex ℝ Ω} {σ : Experiment Ω M} {ρ : Experiment M A}
  {q : M → StdSimplex ℝ Ω}

/-- The worst best action is a lower bound for each receiver best action. -/
theorem senderValueFor_pessimistic_le {a : A} (ha : G.IsBestResponse μ a) :
    G.senderValueFor .pessimistic μ ≤ μ.iConvexComb fun ω => G.senderPayoff ω a :=
  ciInf_le (f := fun a : {a // G.IsBestResponse μ a} => μ.iConvexComb fun ω => G.senderPayoff ω a)
    (Set.finite_range _).bddBelow ⟨a, ha⟩

/-- Some pure best action resolves ties according to the given rule. -/
theorem exists_isBestResponse_eq_senderValueFor [Nonempty A] (rule : TieBreaking)
    (μ : StdSimplex ℝ Ω) :
    ∃ a, G.IsBestResponse μ a ∧ (μ.iConvexComb fun ω => G.senderPayoff ω a) =
      G.senderValueFor rule μ := by
  cases rule
  · exact G.exists_isBestResponse_eq_senderValue μ
  obtain ⟨a₀, ha₀⟩ := G.exists_isBestResponse μ
  have : Nonempty {a // G.IsBestResponse μ a} := ⟨⟨a₀, ha₀⟩⟩
  obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite
    (f := fun a : {a // G.IsBestResponse μ a} => μ.iConvexComb fun ω => G.senderPayoff ω a)
  exact ⟨a, a.2, ha⟩

/-- The optimistic value bounds either selection at a given belief. -/
theorem senderValueFor_le_senderValue [Nonempty A] (rule : TieBreaking) (μ : StdSimplex ℝ Ω) :
    G.senderValueFor rule μ ≤ G.senderValue μ := by
  obtain ⟨a, ha, he⟩ := G.exists_isBestResponse_eq_senderValueFor rule μ
  exact he ▸ G.iConvexComb_le_senderValue ha

/-- A randomized best reply gives the sender at least the posterior average
under pessimistic tie breaking. -/
theorem IsReceiverBestResponse.iConvexComb_senderValueFor_le {G : SenderReceiverGame Ω A}
    (h : G.IsReceiverBestResponse μ σ ρ) (hq : Experiment.IsPosterior μ σ q) :
    ((μ.iConvexComb σ).iConvexComb fun m => G.senderValueFor .pessimistic (q m)) ≤
      G.senderPolicyPayoff μ σ ρ := by
  rw [G.senderPolicyPayoff_eq_of_isPosterior hq]
  refine iConvexComb_mono fun m hm => ?_
  rw [← iConvexComb_const (ρ m) (G.senderValueFor .pessimistic (q m))]
  exact iConvexComb_mono fun a ha => G.senderValueFor_pessimistic_le
    ((G.isReceiverBestResponse_iff_of_isPosterior hq).mp h m hm a ha)

private theorem exists_rule_eq_average [Nonempty A] (rule : TieBreaking)
    (hq : Experiment.IsPosterior μ σ q) :
    ∃ δ, G.IsOptimalRule μ σ δ ∧ G.expectedSenderPayoff μ σ δ =
      (μ.iConvexComb σ).iConvexComb fun m => G.senderValueFor rule (q m) := by
  choose δ hδ hval using fun m => G.exists_isBestResponse_eq_senderValueFor rule (q m)
  refine ⟨δ, (G.isOptimalRule_iff_of_isPosterior hq).mpr fun m _ => hδ m, ?_⟩
  rw [expectedSenderPayoff, ← hq.iConvexComb_iConvexComb fun ω m => G.senderPayoff ω (δ m)]
  exact iConvexComb_congr fun m _ => hval m

/-- A reply is a Stackelberg response exactly when it best responds and
delivers the posterior average under the specified tie rule. -/
theorem isStackelbergResponse_policyGame_iff (rule : TieBreaking)
    (hq : Experiment.IsPosterior μ σ q) :
    (G.policyGame μ M).IsStackelbergResponse rule σ ρ ↔
      G.IsReceiverBestResponse μ σ ρ ∧ G.senderPolicyPayoff μ σ ρ =
        (μ.iConvexComb σ).iConvexComb fun m => G.senderValueFor rule (q m) := by
  have : Nonempty A := (μ.iConvexComb (σ.postprocess ρ)).nonempty
  obtain ⟨δ, hd, he⟩ := G.exists_rule_eq_average rule hq
  have hb := G.isReceiverBestResponse_deterministic_iff.mpr hd
  rw [← G.senderPolicyPayoff_deterministic] at he
  constructor
  · intro h
    have hr : G.IsReceiverBestResponse μ σ ρ := h.1
    refine ⟨hr, ?_⟩
    cases rule
    · exact (hr.le_iConvexComb_senderValue hq).antisymm (he.ge.trans (h.2 _ hb))
    · exact ((show G.senderPolicyPayoff μ σ ρ ≤ _ from h.2 _ hb).trans_eq he).antisymm
        (hr.iConvexComb_senderValueFor_le hq)
  · rintro ⟨hr, hv⟩
    refine ⟨hr, ?_⟩
    cases rule <;> intro κ hκ <;> change G.IsReceiverBestResponse μ σ κ at hκ
    · exact (hκ.le_iConvexComb_senderValue hq).trans_eq hv.symm
    · exact hv.trans_le (hκ.iConvexComb_senderValueFor_le hq)

/-- Test the tie rule action by action, only at reached signals. A randomized
reply can mix freely among best actions that give the selected sender payoff. -/
theorem IsReceiverBestResponse.isStackelbergResponse_iff {G : SenderReceiverGame Ω A}
    (h : G.IsReceiverBestResponse μ σ ρ) (rule : TieBreaking)
    (hq : Experiment.IsPosterior μ σ q) :
    (G.policyGame μ M).IsStackelbergResponse rule σ ρ ↔
      ∀ m ∈ (μ.iConvexComb σ).weights.support, ∀ a ∈ (ρ m).weights.support,
        ((q m).iConvexComb fun ω => G.senderPayoff ω a) = G.senderValueFor rule (q m) := by
  rw [G.isStackelbergResponse_policyGame_iff rule hq, and_iff_right h]
  cases rule
  · exact h.senderPolicyPayoff_eq_iConvexComb_senderValue_iff hq
  have ha (m : M) (hm : m ∈ (μ.iConvexComb σ).weights.support)
      (a : A) (ha : a ∈ (ρ m).weights.support) :
      G.senderValueFor .pessimistic (q m) ≤ (q m).iConvexComb fun ω => G.senderPayoff ω a :=
    G.senderValueFor_pessimistic_le
      ((G.isReceiverBestResponse_iff_of_isPosterior hq).mp h m hm a ha)
  rw [G.senderPolicyPayoff_eq_of_isPosterior hq, eq_comm,
    iConvexComb_eq_iff_of_le _ (fun m hm =>
      (iConvexComb_const (ρ m) _).symm.trans_le (iConvexComb_mono (ha m hm)))]
  exact forall_congr' fun m => forall_congr' fun hm => by
    simpa only [iConvexComb_const, eq_comm] using
      iConvexComb_eq_iff_of_le (ρ m) (f := fun _ => G.senderValueFor .pessimistic (q m)) (ha m hm)

/-- Every announced experiment admits a deterministic Stackelberg response
for either tie rule. The policy spaces themselves may be infinite. -/
theorem exists_isStackelbergResponse_policyGame [Nonempty A] (μ : StdSimplex ℝ Ω)
    (rule : TieBreaking) (σ : Experiment Ω M) :
    ∃ δ, (G.policyGame μ M).IsStackelbergResponse rule σ (.deterministic δ) := by
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  obtain ⟨δ, hd, he⟩ := G.exists_rule_eq_average rule hq
  refine ⟨δ, (G.isStackelbergResponse_policyGame_iff rule hq).mpr ⟨?_, ?_⟩⟩
  · exact G.isReceiverBestResponse_deterministic_iff.mpr hd
  · exact (G.senderPolicyPayoff_deterministic μ σ δ).trans he

omit [Finite A] in
/-- Recommending the sampled action preserves either tie rule. A different best
response to the recommendation can be simulated before pooling. -/
theorem isStackelbergResponse_postprocess {G : SenderReceiverGame Ω A} {rule : TieBreaking}
    (h : (G.policyGame μ M).IsStackelbergResponse rule σ ρ) :
    (G.policyGame μ A).IsStackelbergResponse rule (σ.postprocess ρ) (.deterministic id) := by
  have hr : G.IsReceiverBestResponse μ σ ρ := h.1
  refine ⟨G.isReceiverBestResponse_deterministic_iff.mpr hr.isOptimalRule, ?_⟩
  cases rule <;> intro κ hκ <;>
    simpa only [policyGame_payoff₁, senderPolicyPayoff_deterministic,
      expectedSenderPayoff_postprocess_id, senderPolicyPayoff, Experiment.postprocess_assoc,
      Experiment.postprocess_id] using h.2 _ (hr.postprocess hκ)

end

end GameTheoryLib.SenderReceiverGame
