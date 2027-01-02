import GameTheoryLib.Information.Communication.Commitment

assert_not_imported GameTheoryLib.Information.Communication.CheapTalkSplitting
assert_not_imported GameTheoryLib.Information.Communication.OptimalCheapTalk
assert_not_imported GameTheoryLib.Information.Communication.SequentialOutcome
assert_not_imported GameTheoryLib.Information.Communication.CommitmentComparison
assert_not_imported GameTheoryLib.Information.Communication.Quadratic

open GameTheoryLib Convexity

-- Infinite state and message types. The normal-form finite-game value does not apply.
example (G : SenderReceiverGame ℕ Bool) (μ : StdSimplex ℝ ℕ) :
    ∃ σ δ, (G.policyGame μ ℕ).IsStackelbergEquilibrium .optimistic σ (.deterministic δ) :=
  G.exists_isStackelbergEquilibrium_optimistic μ ℕ

example (G : SenderReceiverGame ℕ Bool) (μ : StdSimplex ℝ ℕ) (rule : TieBreaking) :
    G.commitmentValue μ ℕ rule = MathlibExtras.concaveEnvelope (G.senderValueFor rule) μ :=
  G.commitmentValue_eq_concaveEnvelope Fin.valEmbedding rule
