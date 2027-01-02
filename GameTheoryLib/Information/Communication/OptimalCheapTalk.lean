module

public import GameTheoryLib.Information.Communication.CheapTalkSupport
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Ring.Real

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Order.Compact

/-!
# Optimal cheap-talk equilibria

For finite actions the equilibrium payoff set is compact even on an infinite alphabet.
With finite messages the equilibrium set is closed in a compact product of simplices.
With infinite messages the same payoff pairs can be attained on a finite alphabet.
Only the prior's support needs to be finite.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω A : Type*} (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω) (M : Type*) [Finite A]

section FiniteMessages

variable [Finite M]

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

/-- For finite message and action types the equilibrium policy pairs form a compact set,
including when there are infinitely many states. -/
theorem isCompact_setOf_isCheapTalkEquilibrium :
    IsCompact {p : Experiment Ω M × Experiment M A | G.IsCheapTalkEquilibrium μ p.1 p.2} := by
  have hs : Continuous (fun p : Experiment Ω M × Experiment M A =>
      G.senderPolicyPayoff μ p.1 p.2) := continuous_policyPayoff μ M G.senderPayoff
  have hr : Continuous (fun p : Experiment Ω M × Experiment M A =>
      G.receiverPolicyPayoff μ p.1 p.2) := continuous_policyPayoff μ M G.receiverPayoff
  apply IsClosed.isCompact
  simp only [IsCheapTalkEquilibrium, IsSenderBestResponse, IsReceiverBestResponse,
    Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun σ => isClosed_le ?_ hs)
    (isClosed_iInter fun ρ => isClosed_le ?_ hr)
  · exact hs.comp (f := fun p : Experiment Ω M × Experiment M A => (σ, p.2))
      (continuous_const.prodMk continuous_snd)
  · exact hr.comp (f := fun p : Experiment Ω M × Experiment M A => (p.1, ρ))
      (continuous_fst.prodMk continuous_const)

private theorem isCompact_cheapTalkPayoffs_of_finite : IsCompact (G.cheapTalkPayoffs μ M) := by
  have hc := (continuous_policyPayoff μ M G.senderPayoff).prodMk
    (continuous_policyPayoff μ M G.receiverPayoff)
  convert (G.isCompact_setOf_isCheapTalkEquilibrium μ M).image hc using 1
  ext p
  exact ⟨fun ⟨σ, ρ, h, he⟩ => ⟨(σ, ρ), h, he⟩, fun ⟨x, h, he⟩ => ⟨x.1, x.2, h, he⟩⟩

end FiniteMessages

/-- With finite actions, the equilibrium payoff set is compact for every message alphabet.
For infinite alphabets the exact payoff bound reduces the proof to the finite case. -/
theorem isCompact_cheapTalkPayoffs : IsCompact (G.cheapTalkPayoffs μ M) := by
  cases finite_or_infinite M
  · exact G.isCompact_cheapTalkPayoffs_of_finite μ M
  · rw [G.cheapTalkPayoffs_eq_fin μ (Fin.valEmbedding.trans (Infinite.natEmbedding M))]
    exact G.isCompact_cheapTalkPayoffs_of_finite μ _

variable [Nonempty M] [Nonempty A]

private theorem cheapTalkPayoffs_nonempty : (G.cheapTalkPayoffs μ M).Nonempty := by
  obtain ⟨σ, ρ, h⟩ := G.exists_isCheapTalkEquilibrium (M := M) μ
  exact ⟨_, σ, ρ, h, rfl⟩

/-- A sender-optimal equilibrium exists on any nonempty message alphabet when the
action space is finite and nonempty. -/
theorem exists_senderOptimal_isCheapTalkEquilibrium :
    ∃ (σ : Experiment Ω M) (ρ : Experiment M A), G.IsCheapTalkEquilibrium μ σ ρ ∧
      ∀ (σ' : Experiment Ω M) (ρ' : Experiment M A), G.IsCheapTalkEquilibrium μ σ' ρ' →
        G.senderPolicyPayoff μ σ' ρ' ≤ G.senderPolicyPayoff μ σ ρ := by
  obtain ⟨_, ⟨σ, ρ, h, rfl⟩, hmax⟩ := (G.isCompact_cheapTalkPayoffs μ M).exists_isMaxOn
    (G.cheapTalkPayoffs_nonempty μ M) continuous_fst.continuousOn
  exact ⟨σ, ρ, h, fun σ' ρ' h' => hmax ⟨σ', ρ', h', rfl⟩⟩

/-- A receiver-optimal equilibrium exists under the same hypotheses. The two players'
maximizers need not coincide. -/
theorem exists_receiverOptimal_isCheapTalkEquilibrium :
    ∃ (σ : Experiment Ω M) (ρ : Experiment M A), G.IsCheapTalkEquilibrium μ σ ρ ∧
      ∀ (σ' : Experiment Ω M) (ρ' : Experiment M A), G.IsCheapTalkEquilibrium μ σ' ρ' →
        G.receiverPolicyPayoff μ σ' ρ' ≤ G.receiverPolicyPayoff μ σ ρ := by
  obtain ⟨_, ⟨σ, ρ, h, rfl⟩, hmax⟩ := (G.isCompact_cheapTalkPayoffs μ M).exists_isMaxOn
    (G.cheapTalkPayoffs_nonempty μ M) continuous_snd.continuousOn
  exact ⟨σ, ρ, h, fun σ' ρ' h' => hmax ⟨σ', ρ', h', rfl⟩⟩

end

end GameTheoryLib.SenderReceiverGame
