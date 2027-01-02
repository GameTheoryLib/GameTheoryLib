import GameTheoryLib.Information.Communication.PersuasionSupport

assert_not_imported GameTheoryLib.Information.Communication.CheapTalkEquilibrium
assert_not_imported GameTheoryLib.Information.Communication.Persuasion
assert_not_imported GameTheoryLib.Information.Communication.PolicyGame
assert_not_imported GameTheoryLib.MathlibExtras.ConcaveEnvelope
assert_not_imported GameTheoryLib.NormalForm.TwoPlayer

open GameTheoryLib Convexity

-- A fixed receiver policy may use infinitely many actions across labels.
example {G : SenderReceiverGame ℕ ℝ} {μ : StdSimplex ℝ ℕ}
    {P : Experiment ℕ ℕ} {ρ : Experiment ℕ ℝ} (h : G.IsReceiverBestResponse μ P ρ) :
    ∃ Q, G.IsReceiverBestResponse μ Q ρ ∧
      {s | ∃ ω, (Q ω).weights s ≠ 0}.ncard ≤ μ.weights.support.card := by
  obtain ⟨Q, hQ⟩ := h.exists_small_support
  exact ⟨Q, hQ.bestResponse, hQ.ncard_le⟩
