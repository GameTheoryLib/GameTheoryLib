import GameTheoryLib.Information.Communication.PolicyGame

assert_not_imported GameTheoryLib.Information.Communication.Persuasion
assert_not_imported GameTheoryLib.MathlibExtras.ConcaveEnvelope

open GameTheoryLib Convexity

-- The policy game exposes Nash and Stackelberg without the persuasion value theorem.
universe u v

example {Ω A : Type u} {M : Type v} {G : SenderReceiverGame Ω A} {μ : StdSimplex ℝ Ω}
    {σ σ' : Experiment Ω M} {ρ ρ' : Experiment M A}
    (hn : (G.policyGame μ M).toStrategicGame.IsNashEquilibrium ((G.policyGame μ M).profile σ ρ))
    (hs : (G.policyGame μ M).IsStackelbergEquilibrium .optimistic σ' ρ') :
    G.senderPolicyPayoff μ σ ρ ≤ G.senderPolicyPayoff μ σ' ρ' :=
  ((G.isNashEquilibrium_iff_isCheapTalkEquilibrium μ σ ρ).mp hn).2.le_of_isStackelbergEquilibrium hs
