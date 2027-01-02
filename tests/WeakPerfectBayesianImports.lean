import GameTheoryLib.Information.Communication.WeakPerfectBayesian

assert_not_imported GameTheoryLib.Information.Communication.Persuasion
assert_not_imported GameTheoryLib.Information.Communication.PolicyGame
assert_not_imported GameTheoryLib.Information.Communication.SequentialEquilibrium
assert_not_imported GameTheoryLib.Information.Experiments.Consistency
assert_not_imported GameTheoryLib.MathlibExtras.ConcaveEnvelope
assert_not_imported GameTheoryLib.NormalForm.TwoPlayer

open GameTheoryLib Convexity

-- A user can obtain an assessment from the existence theorem without a finite message space.
example {Ω A : Type*} [Finite A] [Nonempty A] (G : SenderReceiverGame Ω A)
    (μ : StdSimplex ℝ Ω) :
    ∃ (σ : Experiment Ω ℕ) (ρ : Experiment ℕ A) (q : ℕ → StdSimplex ℝ Ω),
      G.IsWeakPerfectBayesianEquilibrium μ σ ρ q := by
  obtain ⟨σ, ρ, h⟩ := G.exists_isCheapTalkEquilibrium (M := ℕ) μ
  obtain ⟨σ', ρ', q, hp, -⟩ := h.exists_isWeakPerfectBayesianEquilibrium
  exact ⟨σ', ρ', q, hp⟩
