module

public import GameTheoryLib.Information.Communication.CheapTalkEquilibrium
public import GameTheoryLib.NormalForm.Stackelberg

/-!
# The normal form of a sender–receiver game

A pure strategy in this normal form selects a whole stochastic policy. The row player
chooses the encoder and the column player chooses the decoder. Fixing the message space
lets the same two-player game express Nash play and sender commitment.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity

universe u

variable {Ω A M : Type*} (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)

/-- The two-player game in policies for prior `μ` and message space `M`.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, pp. 668–670, with maximized payoffs. -/
@[expose]
noncomputable def policyGame (M : Type*) :
    TwoPlayerGame (Experiment Ω M) (Experiment M A) ℝ where
  payoff₁ := G.senderPolicyPayoff μ
  payoff₂ := G.receiverPolicyPayoff μ

variable (σ : Experiment Ω M) (ρ : Experiment M A)

@[simp]
theorem policyGame_payoff₁ :
    (G.policyGame μ M).payoff₁ σ ρ = G.senderPolicyPayoff μ σ ρ := rfl

@[simp]
theorem policyGame_payoff₂ :
    (G.policyGame μ M).payoff₂ σ ρ = G.receiverPolicyPayoff μ σ ρ := rfl

/-- Cheap talk is pure Nash equilibrium of the policy game. Matching state and action
universes puts both policy spaces in the same universe for `TwoPlayerGame.toStrategicGame`.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, equation (18.1). -/
theorem isNashEquilibrium_iff_isCheapTalkEquilibrium {Ω A : Type u}
    (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)
    (σ : Experiment Ω M) (ρ : Experiment M A) :
    (G.policyGame μ M).toStrategicGame.IsNashEquilibrium ((G.policyGame μ M).profile σ ρ) ↔
      G.IsCheapTalkEquilibrium μ σ ρ :=
  (G.policyGame μ M).isNashEquilibrium_iff σ ρ

/-- A Stackelberg follower best responds exactly when the receiver best responds to the
announced policy. -/
@[simp]
theorem isFollowerBestResponse_policyGame_iff :
    (G.policyGame μ M).IsFollowerBestResponse σ ρ ↔ G.IsReceiverBestResponse μ σ ρ := Iff.rfl

variable {G μ σ ρ}

/-- Given an optimistic Stackelberg equilibrium on the same message space, its sender
payoff bounds the payoff against every receiver best reply, including cheap-talk play.
Even for finite alphabets the policy spaces can be infinite. For finite actions,
`IsReceiverBestResponse.le_optimistic_commitmentValue` in `Commitment` gives
the bound without requiring a supplied equilibrium. -/
theorem IsReceiverBestResponse.le_of_isStackelbergEquilibrium
    (h : G.IsReceiverBestResponse μ σ ρ) {σ' : Experiment Ω M} {ρ' : Experiment M A}
    (h' : (G.policyGame μ M).IsStackelbergEquilibrium .optimistic σ' ρ') :
    G.senderPolicyPayoff μ σ ρ ≤ G.senderPolicyPayoff μ σ' ρ' :=
  h'.payoff_le_of_optimistic h

end

end GameTheoryLib.SenderReceiverGame
