import GameTheoryLib.Information.Communication.OptimalCheapTalk

assert_not_imported GameTheoryLib.Information.Communication.Persuasion
assert_not_imported GameTheoryLib.Information.Communication.WeakPerfectBayesian
assert_not_imported GameTheoryLib.Information.Communication.PolicyGame
assert_not_imported GameTheoryLib.MathlibExtras.ConcaveEnvelope
assert_not_imported GameTheoryLib.NormalForm.TwoPlayer

open GameTheoryLib Convexity

-- A receiver optimum can use the sharper support bound without losing optimality.
example {Ω A M : Type*} [Finite A] [Nonempty A] [Nonempty M] (G : SenderReceiverGame Ω A)
    (μ : StdSimplex ℝ Ω) :
    ∃ (σ : Experiment Ω M) (ρ : Experiment M A), G.IsCheapTalkEquilibrium μ σ ρ ∧
      (μ.iConvexComb σ).weights.support.card ≤ μ.weights.support.card ∧
      ∀ (σ' : Experiment Ω M) (ρ' : Experiment M A), G.IsCheapTalkEquilibrium μ σ' ρ' →
        G.receiverPolicyPayoff μ σ' ρ' ≤ G.receiverPolicyPayoff μ σ ρ := by
  obtain ⟨σ, ρ, h, hmax⟩ := G.exists_receiverOptimal_isCheapTalkEquilibrium μ M
  obtain ⟨σ₀, h₀⟩ := h.exists_small_support
  exact ⟨σ₀, ρ, h₀.equilibrium, h₀.card_le, fun σ' ρ' h' => (hmax σ' ρ' h').trans h₀.receiver_le⟩
