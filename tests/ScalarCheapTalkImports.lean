import GameTheoryLib.Information.Communication.ScalarCheapTalk

assert_not_imported GameTheoryLib.Information.Communication.CheapTalkSplitting
assert_not_imported GameTheoryLib.Information.Communication.Persuasion
assert_not_imported GameTheoryLib.Information.Communication.PolicyGame
assert_not_imported GameTheoryLib.Information.Communication.OptimalCheapTalk
assert_not_imported GameTheoryLib.MathlibExtras.ConcaveEnvelope
assert_not_imported GameTheoryLib.NormalForm.TwoPlayer

open GameTheoryLib GameTheoryLib.SenderReceiverGame Convexity

-- No choice of posterior, state enumeration or message enumeration is required.
example {μ : StdSimplex ℝ ℝ} {σ : Experiment ℝ ℕ} {ρ : Experiment ℕ ℝ} {b u v : ℝ}
    (h : (quadratic id b).IsCheapTalkEquilibrium μ σ ρ)
    (hu : u ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support)
    (hv : v ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support) (huv : u < v) :
    2 * |b| ≤ v - u :=
  h.quadratic_spacing hu hv huv
