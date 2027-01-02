module

public import GameTheoryLib.Information.Communication.BestResponse
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Ring.Real

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Continuity of policy payoffs

Finite message and action types make the space of stochastic policy pairs compact.
Only finitely many state coordinates enter each expected payoff.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω A : Type*} (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω) (M : Type*)
  [Finite A] [Finite M]

private theorem continuous_policyPayoff (u : Ω → A → ℝ) :
    Continuous (fun p : Experiment Ω M × Experiment M A =>
      μ.iConvexComb fun ω => (p.1.postprocess p.2 ω).iConvexComb (u ω)) := by
  let := Fintype.ofFinite M
  let := Fintype.ofFinite A
  simp only [Experiment.postprocess, ← iConvexComb_assoc]
  simp only [iConvexComb_eq_sum μ, Finsupp.sum, smul_eq_mul, iConvexComb_eq_univ_sum]
  refine continuous_finsetSum _ fun ω _ => continuous_const.mul ?_
  refine continuous_finsetSum _ fun m _ => Continuous.mul ?_ ?_
  · exact (StdSimplex.continuous_weights_apply ℝ m).comp ((continuous_apply ω).comp continuous_fst)
  · exact continuous_finsetSum _ fun a _ =>
      ((StdSimplex.continuous_weights_apply ℝ a).comp
        ((continuous_apply m).comp continuous_snd)).mul continuous_const

/-- The sender payoff is jointly continuous in the two policies. -/
theorem continuous_senderPolicyPayoff :
    Continuous (fun p : Experiment Ω M × Experiment M A => G.senderPolicyPayoff μ p.1 p.2) :=
  continuous_policyPayoff μ M G.senderPayoff

/-- The receiver payoff is jointly continuous in the two policies. -/
theorem continuous_receiverPolicyPayoff :
    Continuous (fun p : Experiment Ω M × Experiment M A => G.receiverPolicyPayoff μ p.1 p.2) :=
  continuous_policyPayoff μ M G.receiverPayoff

/-- The graph of the receiver's best responses is compact. This allows infinitely
many states and places no restrictions on payoffs at states outside the prior support. -/
theorem isCompact_setOf_isReceiverBestResponse :
    IsCompact {p : Experiment Ω M × Experiment M A | G.IsReceiverBestResponse μ p.1 p.2} := by
  apply IsClosed.isCompact
  simp only [IsReceiverBestResponse, Set.ofPred_forall]
  have hr := G.continuous_receiverPolicyPayoff μ M
  refine isClosed_iInter fun ρ => isClosed_le ?_ hr
  exact hr.comp (f := fun p : Experiment Ω M × Experiment M A => (p.1, ρ))
    (continuous_fst.prodMk continuous_const)

end

end GameTheoryLib.SenderReceiverGame
