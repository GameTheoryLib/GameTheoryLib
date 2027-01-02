module

public import GameTheoryLib.Examples.Information.BiasedAdvice
public import GameTheoryLib.Information.Communication.Persuasion

import GameTheoryLib.Examples.Information.BiasedAdviceCheapTalk
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The value of commitment in biased advice

With the five feasible actions, the receiver may have to round a posterior mean.
A noisy report can therefore beat full revelation for the sender even with a
unique best reply. With sender-favorable tie breaking the exact gain from
commitment over the best cheap-talk equilibrium is `13/60`.

The unrestricted mean action in the proof of Theorem 18.2.16 of Yüksel & Başar,
*Stochastic Teams, Games, and Control under Information Constraints* (2024),
need not be available in this example.
-/

namespace GameTheoryLib.Examples.BiasedAdvice

public section

open Convexity MathlibExtras SenderReceiverGame

variable {M : Type*} {σ : Experiment (Fin 3) M} {ρ : Experiment M (Fin 5)}

/-- Even sender-favorable tie breaking at the prior gives the babbling payoff. -/
theorem senderValue_prior : game.senderValue prior = -77 / 75 := by
  obtain ⟨a, ha, he⟩ := game.exists_isBestResponse_eq_senderValue prior
  have hb := ha 2
  rw [iConvexComb_prior, iConvexComb_prior] at hb
  have : a = 2 := by fin_cases a <;> first | rfl | norm_num [game] at hb
  rw [← he, this, sender_payoffs.2]

/-- Every fully revealing experiment gives the sender the same payoff against
every best reply, independently of the size of the signal space. -/
theorem senderPolicyPayoff_of_reveals
    (hσ : ∀ m ω ω', ω ≠ ω' → (σ ω).weights m = 0 ∨ (σ ω').weights m = 0)
    (hr : game.IsReceiverBestResponse prior σ ρ) :
    game.senderPolicyPayoff prior σ ρ = -9 / 25 := by
  rw [senderPolicyPayoff, postprocess_of_reveals hσ hr, iConvexComb_prior]
  norm_num [Experiment.deterministic, truthReply, game]

/-- Revealing the state as its own label has a unique receiver best reply. -/
theorem isReceiverBestResponse_truth_iff {δ : Experiment (Fin 3) (Fin 5)} :
    game.IsReceiverBestResponse prior (.deterministic id) δ ↔ δ = .deterministic truthReply := by
  apply game.isReceiverBestResponse_iff_of_strict
  intro m a ha
  rw [iConvexComb_prior, iConvexComb_prior]
  fin_cases m <;> fin_cases a <;> simp [truthReply] at ha <;>
    norm_num [Experiment.deterministic, game, truthReply]

/-- Type 1 reports low with probability `2/5`. The two extreme types
report truthfully. -/
@[expose]
noncomputable def noisyReport : Experiment (Fin 3) (Fin 3) :=
  ![.single 0, .duple 0 1 (s := 2 / 5) (t := 3 / 5) (by norm_num) (by norm_num) (by norm_num),
    .single 2]

/-- The receiver rounds the low signal's posterior mean of `2/7` up to `1/2`. -/
@[expose]
def noisyReply : Fin 3 → Fin 5 := ![1, 2, 4]

/-- The improvement over disclosure does not rely on receiver indifference.
All three labels are reached and even a randomized best reply is pinned down. -/
theorem isReceiverBestResponse_noisyReport_iff {δ : Experiment (Fin 3) (Fin 5)} :
    game.IsReceiverBestResponse prior noisyReport δ ↔ δ = .deterministic noisyReply := by
  apply game.isReceiverBestResponse_iff_of_strict
  intro m a ha
  rw [iConvexComb_prior, iConvexComb_prior]
  fin_cases m <;> fin_cases a <;> simp [noisyReply] at ha <;>
    norm_num [noisyReport, noisyReply, StdSimplex.duple, Finsupp.single_apply, game]

/-- The noisy report earns the sender `1/300` more than full disclosure. -/
theorem senderPolicyPayoff_noisyReport {δ : Experiment (Fin 3) (Fin 5)}
    (hr : game.IsReceiverBestResponse prior noisyReport δ) :
    game.senderPolicyPayoff prior noisyReport δ = -107 / 300 := by
  rw [isReceiverBestResponse_noisyReport_iff.mp hr, senderPolicyPayoff_deterministic,
    expectedSenderPayoff, iConvexComb_prior]
  simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  norm_num [noisyReport, noisyReply, StdSimplex.duple, Finsupp.single_apply, game]

/-- Partial disclosure strictly beats every fully revealing policy on this menu,
for every selection among receiver best responses. -/
theorem senderPolicyPayoff_lt_noisyReport {δ : Experiment (Fin 3) (Fin 5)}
    (hσ : ∀ m ω ω', ω ≠ ω' → (σ ω).weights m = 0 ∨ (σ ω').weights m = 0)
    (hr : game.IsReceiverBestResponse prior σ ρ)
    (hδ : game.IsReceiverBestResponse prior noisyReport δ) :
    game.senderPolicyPayoff prior σ ρ < game.senderPolicyPayoff prior noisyReport δ := by
  rw [senderPolicyPayoff_of_reveals hσ hr, senderPolicyPayoff_noisyReport hδ]
  norm_num

/-- At every belief, even the most favorable best reply costs the sender
at least `31/100`. For each positive action compare the receiver payoff
with the next lower action. Action zero satisfies the bound directly. -/
theorem senderValue_le (q : StdSimplex ℝ (Fin 3)) : game.senderValue q ≤ -31 / 100 := by
  obtain ⟨a, ha, he⟩ := game.exists_isBestResponse_eq_senderValue q
  rw [← he]
  have hb := ha (a - 1)
  have ht := q.total_of_fintype
  simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_three] at ht hb ⊢
  fin_cases a <;> norm_num [game] at hb ⊢ <;>
    linarith [q.weights_nonneg 0, q.weights_nonneg 1, q.weights_nonneg 2]

/-- A three-signal experiment attaining the optimistic persuasion value.
Its posterior means are `1/4`, `5/4` and `7/4`. -/
@[expose]
noncomputable def optimalReport : Experiment (Fin 3) (Fin 3) :=
  ![.single 0,
    { weights := Finsupp.equivFunOnFinite.symm ![1 / 3, 3 / 8, 7 / 24]
      nonneg := fun i => by fin_cases i <;> norm_num
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_three]
        norm_num },
    .duple 1 2 (s := 1 / 8) (t := 7 / 8) (by norm_num) (by norm_num) (by norm_num)]

/-- Round each posterior mean up at the tie. -/
@[expose]
def optimalReply : Fin 3 → Fin 5 := ![1, 3, 4]

/-- Following the upward rounding rule is a receiver best response. -/
theorem isOptimalRule_optimalReport : game.IsOptimalRule prior optimalReport optimalReply := by
  intro m a
  rw [iConvexComb_prior, iConvexComb_prior]
  fin_cases m <;> fin_cases a <;>
    norm_num [game, optimalReport, optimalReply, StdSimplex.duple, Finsupp.single_apply]

/-- The proposed experiment and rule attain the uniform upper bound. -/
theorem expectedSenderPayoff_optimalReport :
    game.expectedSenderPayoff prior optimalReport optimalReply = -31 / 100 := by
  rw [expectedSenderPayoff, iConvexComb_prior]
  simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  norm_num [game, optimalReport, optimalReply, StdSimplex.duple, Finsupp.single_apply]

/-- Rounding down at every tie is also optimal for the receiver. This gives
the sender strictly less than the noisy report with its unique best reply. -/
theorem rounding_down :
    game.IsOptimalRule prior optimalReport ![0, 2, 3] ∧
      game.expectedSenderPayoff prior optimalReport ![0, 2, 3] = -91 / 100 := by
  constructor
  · intro m a
    rw [iConvexComb_prior, iConvexComb_prior]
    fin_cases m <;> fin_cases a <;>
      norm_num [game, optimalReport, StdSimplex.duple, Finsupp.single_apply]
  · rw [expectedSenderPayoff, iConvexComb_prior]
    simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_three]
    norm_num [game, optimalReport, StdSimplex.duple, Finsupp.single_apply]

/-- The exact optimistic value of commitment with the uniform prior. -/
theorem concaveEnvelope_eq : concaveEnvelope game.senderValue prior = -31 / 100 := by
  refine le_antisymm ?_ ?_
  · exact concaveEnvelope_le (g := fun _ => -31 / 100) (fun p =>
      (iConvexComb_const p _).le) senderValue_le prior
  · rw [← expectedSenderPayoff_optimalReport]
    exact game.expectedSenderPayoff_le isOptimalRule_optimalReport

/-- The commitment gain relative to any equilibrium is at least `13/60`. -/
theorem commitment_gap_le (h : game.IsCheapTalkEquilibrium prior σ ρ) :
    13 / 60 ≤ concaveEnvelope game.senderValue prior - game.senderPolicyPayoff prior σ ρ := by
  rw [concaveEnvelope_eq]
  linarith [senderPolicyPayoff_le h]

/-- The advice partition makes the lower bound on the commitment gain sharp. -/
theorem commitment_gap_eq :
    concaveEnvelope game.senderValue prior - game.senderPolicyPayoff prior advice
      (.deterministic reply) = 13 / 60 := by
  rw [concaveEnvelope_eq, senderPolicyPayoff_deterministic, sender_payoffs.1]
  norm_num

end

end GameTheoryLib.Examples.BiasedAdvice
