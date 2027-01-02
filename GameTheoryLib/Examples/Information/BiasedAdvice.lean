module

public import GameTheoryLib.Information.Communication.CheapTalkEquilibrium
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Biased advice

The state is `0`, `1` or `2`, with equal probabilities. The receiver chooses one of the actions
`0, 1/2, 1, 3/2, 2` and wants it to be close to the state. The sender knows the state and wants an
action close to the state plus `3/5`.

The sender cannot reveal the state: in state `0` they would claim that it is `1`. But they can say
whether the state is `0`. The receiver then plays `0` or `3/2`, and both players are better off than
without communication. Recommending the actions directly gives the sender an additional
option in state `0`, namely recommending the previously unavailable action `1/2`.
-/

namespace GameTheoryLib.Examples.BiasedAdvice

@[expose] public section

open Convexity MathlibExtras SenderReceiverGame

/-- Both players lose the squared distance between the action `a / 2` and the action that they like
best. This is the state for the receiver and the state plus `3 / 5` for the sender. -/
noncomputable def game : SenderReceiverGame (Fin 3) (Fin 5) where
  senderPayoff ω a := -((a : ℝ) / 2 - (ω + 3 / 5)) ^ 2
  receiverPayoff ω a := -((a : ℝ) / 2 - ω) ^ 2

/-- The three states have the same probability. -/
noncomputable def prior : StdSimplex ℝ (Fin 3) := .barycenter

/-- Every sender type has positive prior probability. -/
theorem mem_support_prior (ω : Fin 3) : ω ∈ prior.weights.support := by
  norm_num [prior, Finsupp.mem_support_iff, StdSimplex.weights_barycenter_apply]

/-- Average the three state payoffs with equal weights. -/
theorem iConvexComb_prior (f : Fin 3 → ℝ) :
    prior.iConvexComb f = (f 0 + f 1 + f 2) / 3 := by
  rw [iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  simp [prior, StdSimplex.weights_barycenter_apply]
  ring

/-- The sender only says whether the state is `0`. -/
noncomputable def advice : Experiment (Fin 3) (Fin 2) := .deterministic ![0, 1, 1]

/-- The receiver plays `0` or `3 / 2`. -/
def reply : Fin 2 → Fin 5 := ![0, 3]

/-- To say whether the state is `0` is an equilibrium. -/
theorem isCheapTalkEquilibrium_advice :
    game.IsCheapTalkEquilibrium prior advice (.deterministic reply) := by
  refine IsOptimalRule.isCheapTalkEquilibrium (fun m b => ?_) fun ω _ m m' hm => ?_
  · rw [iConvexComb_prior, iConvexComb_prior]
    fin_cases m <;> fin_cases b <;>
      norm_num [advice, Experiment.deterministic, reply, game]
  · obtain rfl : ![0, 1, 1] ω = m := by
      by_contra h
      exact hm (by simp [advice, Experiment.deterministic, h])
    fin_cases ω <;> fin_cases m' <;> norm_num [reply, game]

/-- The receiver would obey direct recommendations, but they allow a profitable sender
deviation. In state `0` the sender can recommend `1/2` instead of `0`. -/
theorem not_isCheapTalkEquilibrium_direct :
    ¬ game.IsCheapTalkEquilibrium prior (advice.postprocess (.deterministic reply))
      (.deterministic id) := by
  intro h
  have hs := isCheapTalkEquilibrium_advice.2.isCheapTalkEquilibrium_postprocess_iff.mp h
  have hbad := hs 0 (mem_support_prior 0) 0
    (by simp [advice, Experiment.postprocess, Experiment.deterministic, reply]) 1
  norm_num [game] at hbad

/-- The receiver's ideal action in each state, encoded as an index in the menu. -/
def truthReply : Fin 3 → Fin 5 := ![0, 2, 4]

/-- Every fully revealing experiment followed by a best reply induces the ideal action
in each state. Both policies may be randomized. -/
theorem postprocess_of_reveals {M : Type*} {σ : Experiment (Fin 3) M} {ρ : Experiment M (Fin 5)}
    (hσ : ∀ m ω ω', ω ≠ ω' → (σ ω).weights m = 0 ∨ (σ ω').weights m = 0)
    (hr : game.IsReceiverBestResponse prior σ ρ) :
    σ.postprocess ρ = .deterministic truthReply := by
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior prior σ
  funext ω
  refine eq_single_iff_forall_mem_support.mpr fun a ha => ?_
  obtain ⟨m, hm, ha⟩ := mem_support_iConvexComb_iff.mp ha
  have hp := (hq.mem_support_iff.mpr ⟨mem_support_prior ω, hm⟩).1
  have he : q m = .single ω := by
    refine eq_single_iff_forall_mem_support.mpr fun i hi => ?_
    by_contra hne
    have hn := (hq.mem_support_iff.mp ⟨hp, hi⟩).2
    exact (hσ m i ω hne).elim (Finsupp.mem_support_iff.mp hn) (Finsupp.mem_support_iff.mp hm)
  have hb := (game.isReceiverBestResponse_iff_of_isPosterior hq).mp hr m hp a ha (truthReply ω)
  rw [he, iConvexComb_single, iConvexComb_single] at hb
  fin_cases ω <;> fin_cases a <;> norm_num [game, truthReply] at hb <;> rfl

/-- The sender does not reveal the state in any equilibrium, whatever the messages are. If no
message is used in two states, the receiver plays the state. But then the sender would rather send a
message for the state `1` when it is `0`. -/
theorem not_isCheapTalkEquilibrium_of_reveals {M : Type*} {σ : Experiment (Fin 3) M}
    (hσ : ∀ m ω ω', ω ≠ ω' → (σ ω).weights m = 0 ∨ (σ ω').weights m = 0)
    (ρ : Experiment M (Fin 5)) : ¬ game.IsCheapTalkEquilibrium prior σ ρ := by
  intro h
  have hs : (σ.postprocess ρ 1).iConvexComb (game.senderPayoff 0) ≤
      (σ.postprocess ρ 0).iConvexComb (game.senderPayoff 0) :=
    game.isSenderBestResponse_iff_interim.mp h.1 0 (mem_support_prior 0) (σ 1)
  rw [postprocess_of_reveals hσ h.2] at hs
  norm_num [Experiment.deterministic, truthReply, game] at hs

/-- Without communication, the best action is `1`. -/
theorem isBestResponse_prior : game.IsBestResponse prior 2 := by
  intro b
  rw [iConvexComb_prior, iConvexComb_prior]
  fin_cases b <;> norm_num [game]

/-- The sender gains from the advice: they get `-79 / 150` instead of `-77 / 75`. -/
theorem sender_payoffs : game.expectedSenderPayoff prior advice reply = -79 / 150 ∧
    (prior.iConvexComb fun ω => game.senderPayoff ω 2) = -77 / 75 := by
  constructor
  · rw [expectedSenderPayoff, iConvexComb_prior]
    norm_num [advice, Experiment.deterministic, reply, game]
  · rw [iConvexComb_prior]
    norm_num [game]

/-- The receiver gains from the advice: they get `-1 / 6` instead of `-2 / 3`. -/
theorem receiver_payoffs :
    (prior.iConvexComb fun ω => (advice ω).iConvexComb fun m => game.receiverPayoff ω (reply m)) =
      -1 / 6 ∧ (prior.iConvexComb fun ω => game.receiverPayoff ω 2) = -2 / 3 := by
  constructor
  · rw [iConvexComb_prior]
    norm_num [advice, Experiment.deterministic, reply, game]
  · rw [iConvexComb_prior]
    norm_num [game]

end

end GameTheoryLib.Examples.BiasedAdvice
