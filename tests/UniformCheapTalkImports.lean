import GameTheoryLib.Information.Communication.UniformBinCount

assert_not_imported GameTheoryLib.Information.Communication.KernelBridge
assert_not_imported GameTheoryLib.Information.Communication.Persuasion
assert_not_imported GameTheoryLib.Information.Communication.PolicyGame
assert_not_imported GameTheoryLib.Information.Communication.Commitment
assert_not_imported GameTheoryLib.Information.Communication.SequentialEquilibrium
assert_not_imported GameTheoryLib.MathlibExtras.ConcaveEnvelope
assert_not_imported GameTheoryLib.NormalForm.TwoPlayer

open GameTheoryLib.SenderReceiverGame GameTheoryLib.SenderReceiverGame.IntervalPartition

-- Recover an actual equilibrium directly from the strict feasibility test.
example {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 2 * |b| * n * ((n : ℝ) - 1) < 1) :
    (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior (uniformPartition hn hb).encoder
      (decoder (uniformPartition hn hb).midpoint) 0 0 :=
  uniformPartition_equilibrium hn hb

example {n : ℕ} (hn : 0 < n) (b : ℝ) :
    (∀ i, i < n → uniformCut b n i < uniformCut b n (i + 1)) ↔
      2 * |b| * n * ((n : ℝ) - 1) < 1 :=
  uniformCut_strict_iff hn b

example {n : ℕ} (P : IntervalPartition n) (b : ℝ)
    (h : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder
      (decoder P.midpoint) 0 0) : ∀ i ≤ n, P.cut i = uniformCut b n i :=
  P.hasIndifferentCuts_iff_cut.mp (hasIndifferentCuts_of_equilibrium h)

-- This leaf handles unrestricted replies independently of the discrete bridge.
example {n : ℕ} (P : IntervalPartition n) (b : ℝ) (ρ : ProbabilityTheory.Kernel (Fin n) ℝ)
    [ProbabilityTheory.IsMarkovKernel ρ]
    (h : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder ρ 0 0) :
    ρ = decoder P.midpoint :=
  ((P.equilibrium_iff_kernel b ρ).mp h).1
