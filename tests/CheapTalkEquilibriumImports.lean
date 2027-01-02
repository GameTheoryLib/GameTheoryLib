import GameTheoryLib.Information.Communication.CheapTalkEquilibrium

assert_not_imported GameTheoryLib.Information.Communication.Persuasion
assert_not_imported GameTheoryLib.Information.Communication.PolicyGame
assert_not_imported GameTheoryLib.Information.Communication.WeakPerfectBayesian
assert_not_imported GameTheoryLib.Information.Communication.CheapTalkSplitting
assert_not_imported GameTheoryLib.Information.Communication.OptimalCheapTalk
assert_not_imported GameTheoryLib.MathlibExtras.ConcaveEnvelope
assert_not_imported GameTheoryLib.NormalForm.TwoPlayer

open GameTheoryLib Convexity

-- A consumer can derive receiver obedience with just the cheap-talk theory.
example {Ω M A : Type*} {G : SenderReceiverGame Ω A} {μ : StdSimplex ℝ Ω}
    {σ : Experiment Ω M} {ρ : Experiment M A} (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    G.IsOptimalRule μ (σ.postprocess ρ) id :=
  h.isOptimalRule

-- The named sender predicate still accepts a full policy deviation directly.
example {Ω M A : Type*} {G : SenderReceiverGame Ω A} {μ : StdSimplex ℝ Ω}
    {σ : Experiment Ω M} {ρ : Experiment M A} (h : G.IsCheapTalkEquilibrium μ σ ρ)
    (σ' : Experiment Ω M) : G.senderPolicyPayoff μ σ' ρ ≤ G.senderPolicyPayoff μ σ ρ :=
  h.1 σ'

-- A deviation can use a message that has zero probability under the given policies.
example {Ω M A : Type*} {G : SenderReceiverGame Ω A} {μ : StdSimplex ℝ Ω}
    {σ : Experiment Ω M} {ρ : Experiment M A} (h : G.IsCheapTalkEquilibrium μ σ ρ)
    {ω : Ω} (hω : ω ∈ μ.weights.support) (m : M) :
    (ρ m).iConvexComb (G.senderPayoff ω) ≤
      (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω) :=
  h.1.payoff_le hω m
