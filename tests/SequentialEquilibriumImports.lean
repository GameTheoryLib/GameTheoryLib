import GameTheoryLib.Information.Communication.SequentialOutcome

assert_not_imported GameTheoryLib.Information.Communication.Persuasion
assert_not_imported GameTheoryLib.Information.Communication.PolicyGame
assert_not_imported GameTheoryLib.Information.Communication.Commitment
assert_not_imported GameTheoryLib.Information.Communication.Quadratic
assert_not_imported GameTheoryLib.MathlibExtras.ConcaveEnvelope
assert_not_imported GameTheoryLib.NormalForm.TwoPlayer

open GameTheoryLib Convexity

-- Neither a finite ambient state type nor a normal-form bridge is required.
example (G : SenderReceiverGame ℕ Bool) (μ : StdSimplex ℝ ℕ) :
    ∃ (σ : Experiment ℕ Bool) (ρ : Experiment Bool Bool) (q : Bool → StdSimplex ℝ ℕ),
      G.IsSequentialEquilibrium μ σ ρ q :=
  G.exists_isSequentialEquilibrium μ Bool

example (G : SenderReceiverGame ℕ Bool) (μ : StdSimplex ℝ ℕ)
    (π : StdSimplex ℝ (ℕ × Bool × Bool)) :
    (∃ σ ρ q, G.IsSequentialEquilibrium μ σ ρ q ∧ SenderReceiverGame.outcomeLaw μ σ ρ = π) ↔
      ∃ σ ρ, G.IsCheapTalkEquilibrium μ σ ρ ∧ SenderReceiverGame.outcomeLaw μ σ ρ = π :=
  G.exists_isSequentialEquilibrium_outcomeLaw_iff μ π
