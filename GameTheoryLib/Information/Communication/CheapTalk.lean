module

public import GameTheoryLib.Information.Communication.CheapTalkEquilibrium
public import GameTheoryLib.Information.Communication.Persuasion

/-!
# Cheap talk and commitment

The sender's optimistic commitment value bounds the payoff in every cheap-talk equilibrium.
Import `GameTheoryLib.Information.Communication.CheapTalkEquilibrium` for cheap talk alone.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω A M : Type*} {G : SenderReceiverGame Ω A} {μ : StdSimplex ℝ Ω}
  {σ : Experiment Ω M} {ρ : Experiment M A} [Finite Ω] [Finite A] [Nonempty A]

/-- No cheap-talk equilibrium gives the sender more than the best experiment to which they
could commit.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Section I.C, p. 2600,
specialized to cheap talk. -/
theorem IsCheapTalkEquilibrium.le_concaveEnvelope (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    G.senderPolicyPayoff μ σ ρ ≤ concaveEnvelope G.senderValue μ :=
  h.2.le_concaveEnvelope

end

end GameTheoryLib.SenderReceiverGame

namespace GameTheoryLib.PersuasionGame

@[expose] public section

open Convexity MathlibExtras

variable {Ω A M : Type*} (G : PersuasionGame Ω A) (μ : StdSimplex ℝ Ω)

/-- The original expanded inequalities, definitionally equal to
`SenderReceiverGame.IsCheapTalkEquilibrium`. This preserves rewrites on `h.1` and `h.2`. -/
def IsCheapTalkEquilibrium (σ : Experiment Ω M) (ρ : Experiment M A) : Prop :=
  (∀ σ' : Experiment Ω M, (μ.iConvexComb fun ω => (σ'.postprocess ρ ω).iConvexComb
      (G.senderPayoff ω)) ≤ μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb
      (G.senderPayoff ω)) ∧
    ∀ ρ' : Experiment M A, (μ.iConvexComb fun ω => (σ.postprocess ρ' ω).iConvexComb
      (G.receiverPayoff ω)) ≤ μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb
      (G.receiverPayoff ω)

variable {G μ}

/-- A prior best action supports a babbling equilibrium. -/
theorem IsBestResponse.isCheapTalkEquilibrium {a : A} (ha : G.IsBestResponse μ a)
    (ν : StdSimplex ℝ M) :
    G.IsCheapTalkEquilibrium μ (fun _ : Ω => ν) (fun _ : M => .single a) :=
  SenderReceiverGame.IsBestResponse.isCheapTalkEquilibrium ha ν

/-- An optimal deterministic reply and sender incentives suffice for equilibrium. -/
theorem IsOptimalRule.isCheapTalkEquilibrium {σ : Experiment Ω M} {r : M → A}
    (hr : G.IsOptimalRule μ σ r)
    (hσ : ∀ ω, μ.weights ω ≠ 0 → ∀ m m', (σ ω).weights m ≠ 0 →
      G.senderPayoff ω (r m') ≤ G.senderPayoff ω (r m)) :
    G.IsCheapTalkEquilibrium μ σ (.deterministic r) :=
  SenderReceiverGame.IsOptimalRule.isCheapTalkEquilibrium hr hσ

/-- The equilibrium action is an obedient recommendation. -/
theorem IsCheapTalkEquilibrium.isOptimalRule {σ : Experiment Ω M} {ρ : Experiment M A}
    (h : G.IsCheapTalkEquilibrium μ σ ρ) : G.IsOptimalRule μ (σ.postprocess ρ) id :=
  SenderReceiverGame.IsCheapTalkEquilibrium.isOptimalRule h

/-- The original comparison stated with the expanded sender payoff. -/
theorem IsCheapTalkEquilibrium.le_concaveEnvelope [Finite Ω] [Finite A] [Nonempty A]
    {σ : Experiment Ω M} {ρ : Experiment M A} (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    (μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω)) ≤
      concaveEnvelope G.senderValue μ :=
  SenderReceiverGame.IsCheapTalkEquilibrium.le_concaveEnvelope h

end

end GameTheoryLib.PersuasionGame
