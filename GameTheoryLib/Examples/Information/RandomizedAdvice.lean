module

public import GameTheoryLib.Information.Communication.CheapTalkEquilibrium
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.NormNum

/-!
# A receiver lottery that no deterministic reply can reproduce

There is a single state. The receiver is indifferent and the sender strictly prefers
`true`. If both use independent fair coins, neither can gain by deviating. With any
deterministic reply, every message the sender uses must give the same payoff, either
zero or one. Enlarging the message space therefore cannot reproduce the fair lottery.
-/

namespace GameTheoryLib.Examples.RandomizedAdvice

@[expose] public section

open Convexity MathlibExtras SenderReceiverGame

/-- Only the sender cares about the binary decision. -/
noncomputable def game : SenderReceiverGame Unit Bool where
  senderPayoff _ a := if a then 1 else 0
  receiverPayoff _ _ := 0

/-- The fair lottery over the two messages or the two actions. -/
noncomputable def coin : StdSimplex ℝ Bool := .barycenter

/-- Both messages induce the same fair lottery over actions. -/
theorem isCheapTalkEquilibrium_coin :
    game.IsCheapTalkEquilibrium (.single ()) (fun _ => coin) (fun _ => coin) := by
  rw [game.isCheapTalkEquilibrium_const_iff]
  intro a _ b
  simp [game]

/-- The sender receives one half in this equilibrium. -/
theorem senderPolicyPayoff_coin :
    game.senderPolicyPayoff (.single ()) (fun _ => coin) (fun _ => coin) = 1 / 2 := by
  simp only [senderPolicyPayoff, Experiment.postprocess, iConvexComb_const, iConvexComb_single]
  rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
  norm_num [coin, StdSimplex.weights_barycenter_apply, game]

variable {M : Type*} {σ : Experiment Unit M} {r : M → Bool}

/-- Against a deterministic reply, even a randomized best response by the sender
gives a different payoff, whatever the message alphabet. -/
theorem expectedSenderPayoff_ne_half
    (h : game.IsSenderBestResponse (.single ()) σ (.deterministic r)) :
    game.expectedSenderPayoff (.single ()) σ r ≠ 1 / 2 := by
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr (σ ()).weights_ne_zero
  have heq := h.payoff_eq (ω := ()) (by simp) hm
  rw [← game.senderPolicyPayoff_deterministic, senderPolicyPayoff, iConvexComb_single, ← heq,
    Experiment.deterministic, iConvexComb_single]
  cases r m <;> norm_num [game]

/-- No deterministic reply can implement the fair action law when the sender best responds. -/
theorem postprocess_ne_coin
    (h : game.IsSenderBestResponse (.single ()) σ (.deterministic r)) :
    σ.postprocess (.deterministic r) ≠ fun _ => coin := by
  intro heq
  apply expectedSenderPayoff_ne_half h
  rw [← game.senderPolicyPayoff_deterministic, ← senderPolicyPayoff_coin,
    senderPolicyPayoff, heq, senderPolicyPayoff]
  simp [Experiment.postprocess]

end

end GameTheoryLib.Examples.RandomizedAdvice
