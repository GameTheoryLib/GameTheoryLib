module

public import GameTheoryLib.Information.Communication.BestResponse

import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Cheap-talk equilibrium

Neither player can gain by changing their policy. The receiver's policy matters for sender
deviations even at messages that are never sent. A prior-optimal action and a distribution
over messages suffice for a babbling equilibrium.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω A M : Type*} (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)

/-- Nash equilibrium in the two stochastic policies. The sender knows the state and the
receiver sees only the message.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, equation (18.1), with maximized payoffs. -/
@[expose]
def IsCheapTalkEquilibrium (σ : Experiment Ω M) (ρ : Experiment M A) : Prop :=
  (∀ σ', G.senderPolicyPayoff μ σ' ρ ≤ G.senderPolicyPayoff μ σ ρ) ∧
    G.IsReceiverBestResponse μ σ ρ

variable {G μ}

/-- **Babbling.** A state-independent message and a constant prior-optimal reply form an
equilibrium.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, Definition and Proposition 18.1.1, given a prior best action. -/
theorem IsBestResponse.isCheapTalkEquilibrium {a : A} (ha : G.IsBestResponse μ a)
    (ν : StdSimplex ℝ M) :
    G.IsCheapTalkEquilibrium μ (fun _ : Ω => ν) (fun _ : M => .single a) := by
  refine ⟨fun σ' => ?_, fun ρ' => ?_⟩
  · simp [senderPolicyPayoff, Experiment.postprocess]
  · simp only [receiverPolicyPayoff, Experiment.postprocess, iConvexComb_const, iConvexComb_single]
    rw [iConvexComb_comm]
    calc _ ≤ (ν.iConvexComb ρ').iConvexComb fun _ => μ.iConvexComb fun ω => G.receiverPayoff ω a :=
          iConvexComb_mono fun b _ => ha b
      _ = _ := iConvexComb_const _ _

/-- An optimal deterministic reply supports equilibrium if every message used in a
positive-prior state gives the sender at least as much as any alternative message. -/
theorem IsOptimalRule.isCheapTalkEquilibrium {σ : Experiment Ω M} {r : M → A}
    (hr : G.IsOptimalRule μ σ r)
    (hσ : ∀ ω, μ.weights ω ≠ 0 → ∀ m m', (σ ω).weights m ≠ 0 →
      G.senderPayoff ω (r m') ≤ G.senderPayoff ω (r m)) :
    G.IsCheapTalkEquilibrium μ σ (.deterministic r) := by
  refine ⟨fun σ' => ?_, G.isReceiverBestResponse_deterministic_iff.mpr hr⟩
  rw [senderPolicyPayoff_deterministic, senderPolicyPayoff_deterministic]
  refine iConvexComb_mono fun ω hω => ?_
  exact (iConvexComb_max_iff (σ ω) (fun m => G.senderPayoff ω (r m))).mpr
    (fun m hm m' => hσ ω (Finsupp.mem_support_iff.mp hω) m m' (Finsupp.mem_support_iff.mp hm))
    (σ' ω)

/-- If only the receiver's sampled action were announced, it would be optimal to follow it. -/
theorem IsCheapTalkEquilibrium.isOptimalRule {σ : Experiment Ω M} {ρ : Experiment M A}
    (h : G.IsCheapTalkEquilibrium μ σ ρ) : G.IsOptimalRule μ (σ.postprocess ρ) id :=
  h.2.isOptimalRule

end

end GameTheoryLib.SenderReceiverGame
