module

public import GameTheoryLib.Information.Experiments.Defs

/-!
# Sender–receiver games

The sender observes the state and sends a costless message. Only the state and the receiver's
action enter the payoffs. The prior and message space are arguments to the policy payoffs, so the
same game can be studied with different information and commitment assumptions.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, noiseless communication with finitely supported laws and maximized payoffs.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity

/-- State-dependent payoffs in a game between an informed sender and a receiver. -/
structure SenderReceiverGame (Ω A : Type*) where
  /-- Payoff of the sender who knows the state. -/
  senderPayoff : Ω → A → ℝ
  /-- Payoff of the receiver who chooses the action. -/
  receiverPayoff : Ω → A → ℝ

namespace SenderReceiverGame

variable {Ω A M : Type*} (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)
  (σ : Experiment Ω M) (ρ : Experiment M A)

/-- Expected sender payoff when both policies can randomize. -/
noncomputable def senderPolicyPayoff : ℝ :=
  μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω)

/-- Expected receiver payoff when both policies can randomize. -/
noncomputable def receiverPolicyPayoff : ℝ :=
  μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb (G.receiverPayoff ω)

/-- The sender's expected payoff under a deterministic receiver rule. -/
noncomputable def expectedSenderPayoff (δ : M → A) : ℝ :=
  μ.iConvexComb fun ω => (σ ω).iConvexComb fun m => G.senderPayoff ω (δ m)

/-- The receiver's expected payoff under a deterministic receiver rule. -/
noncomputable def expectedReceiverPayoff (δ : M → A) : ℝ :=
  μ.iConvexComb fun ω => (σ ω).iConvexComb fun m => G.receiverPayoff ω (δ m)

@[simp]
theorem senderPolicyPayoff_deterministic (δ : M → A) :
    G.senderPolicyPayoff μ σ (.deterministic δ) = G.expectedSenderPayoff μ σ δ := by
  simp only [senderPolicyPayoff, expectedSenderPayoff, Experiment.postprocess,
    ← iConvexComb_assoc, Experiment.deterministic, iConvexComb_single]

@[simp]
theorem receiverPolicyPayoff_deterministic (δ : M → A) :
    G.receiverPolicyPayoff μ σ (.deterministic δ) = G.expectedReceiverPayoff μ σ δ := by
  simp only [receiverPolicyPayoff, expectedReceiverPayoff, Experiment.postprocess,
    ← iConvexComb_assoc, Experiment.deterministic, iConvexComb_single]

/-- Sending the receiver's sampled action as a recommendation preserves the sender payoff. -/
@[simp]
theorem expectedSenderPayoff_postprocess_id :
    G.expectedSenderPayoff μ (σ.postprocess ρ) id = G.senderPolicyPayoff μ σ ρ := rfl

/-- Sending the receiver's sampled action as a recommendation preserves the receiver payoff. -/
@[simp]
theorem expectedReceiverPayoff_postprocess_id :
    G.expectedReceiverPayoff μ (σ.postprocess ρ) id = G.receiverPolicyPayoff μ σ ρ := rfl

/-- Announcing the action of a deterministic rule gives the sender the same expected payoff. -/
theorem expectedSenderPayoff_postprocess (δ : M → A) :
    G.expectedSenderPayoff μ (σ.postprocess (.deterministic δ)) id =
      G.expectedSenderPayoff μ σ δ :=
  G.senderPolicyPayoff_deterministic μ σ δ

/-- Translate sender payoff to the loss convention of statistical experiments. -/
theorem senderPolicyPayoff_eq_neg_avgRisk :
    G.senderPolicyPayoff μ σ ρ = -σ.avgRisk (fun ω a => -G.senderPayoff ω a) μ ρ := by
  simp only [senderPolicyPayoff, Experiment.avgRisk, Experiment.risk, iConvexComb_eq_sum,
    Finsupp.sum, smul_neg, Finset.sum_neg_distrib, neg_neg]

/-- Translate receiver payoff to the loss convention of statistical experiments. -/
theorem receiverPolicyPayoff_eq_neg_avgRisk :
    G.receiverPolicyPayoff μ σ ρ = -σ.avgRisk (fun ω a => -G.receiverPayoff ω a) μ ρ := by
  simp only [receiverPolicyPayoff, Experiment.avgRisk, Experiment.risk, iConvexComb_eq_sum,
    Finsupp.sum, smul_neg, Finset.sum_neg_distrib, neg_neg]

end SenderReceiverGame

end

end GameTheoryLib
