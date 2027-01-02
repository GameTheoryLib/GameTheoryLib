import GameTheoryLib.Information.Communication.Persuasion

assert_not_imported GameTheoryLib.Information.Communication.CheapTalkEquilibrium
assert_not_imported GameTheoryLib.Information.Communication.PolicyGame
assert_not_imported GameTheoryLib.NormalForm.TwoPlayer

open GameTheoryLib GameTheoryLib.MathlibExtras Convexity

variable {Ω A M : Type*} [Finite A] {μ : StdSimplex ℝ Ω}
  {σ : Experiment Ω M} {ρ : Experiment M A}

-- A randomized best reply satisfies the commitment bound without a cheap-talk hypothesis.
example {G : SenderReceiverGame Ω A} (h : G.IsReceiverBestResponse μ σ ρ) :
    G.senderPolicyPayoff μ σ ρ ≤ concaveEnvelope G.senderValue μ :=
  h.le_concaveEnvelope

-- The original import still provides the deterministic persuasion API on its own.
example (G : PersuasionGame Ω A) {δ : M → A} (h : PersuasionGame.IsOptimalRule G μ σ δ) :
    G.expectedSenderPayoff μ σ δ ≤ concaveEnvelope G.senderValue μ :=
  PersuasionGame.expectedSenderPayoff_le G h

example [Nonempty A] (G : PersuasionGame Ω A)
    (h : G.senderValue μ < concaveEnvelope G.senderValue μ) :
    ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
      G.senderValue μ < G.expectedSenderPayoff μ P id :=
  (G.exists_senderValue_lt_iff μ).mpr h
