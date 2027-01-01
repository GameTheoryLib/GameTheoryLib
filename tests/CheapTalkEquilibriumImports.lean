import GameTheoryLib.Information.Communication.CheapTalkEquilibrium

assert_not_imported GameTheoryLib.Information.Communication.Persuasion
assert_not_imported GameTheoryLib.MathlibExtras.ConcaveEnvelope

open GameTheoryLib Convexity

-- A consumer can derive receiver obedience with just the cheap-talk theory.
example {Ω M A : Type*} {G : SenderReceiverGame Ω A} {μ : StdSimplex ℝ Ω}
    {σ : Experiment Ω M} {ρ : Experiment M A} (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    G.IsOptimalRule μ (σ.postprocess ρ) id :=
  h.isOptimalRule
