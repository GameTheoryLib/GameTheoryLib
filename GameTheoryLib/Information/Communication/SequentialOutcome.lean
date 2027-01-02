module

public import GameTheoryLib.Information.Communication.CheapTalkSupport
public import GameTheoryLib.Information.Communication.SequentialEquilibrium
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.OrderClosed

import GameTheoryLib.Information.Communication.OptimalCheapTalk
import Mathlib.Topology.Order.Compact

/-!
# Sequential implementation of cheap-talk outcomes

A reached posterior can be copied at any unused message without introducing
an impossible state. Copying its reply at the same time preserves the sender's
incentives. Thus the sequential and Nash outcome laws agree, even with null
states. This transfers optimal payoffs without changing the message alphabet.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity

variable {Ω A : Type*} {G : SenderReceiverGame Ω A} {μ : StdSimplex ℝ Ω}
  {M : Type*} [Finite M] [Finite A] {σ : Experiment Ω M} {ρ : Experiment M A}

/-- Copy any chosen reached belief and reply at each unused message. At null
states the sender may need to change policy. The outcome law stays fixed. -/
theorem IsCheapTalkEquilibrium.exists_isSequentialEquilibrium_of_retraction
    (h : G.IsCheapTalkEquilibrium μ σ ρ) {q : M → StdSimplex ℝ Ω}
    (hq : Experiment.IsPosterior μ σ q)
    (r : M → M) (hr : ∀ m, r m ∈ (μ.iConvexComb σ).weights.support)
    (hfix : ∀ m ∈ (μ.iConvexComb σ).weights.support, r m = m) :
    ∃ σ', G.IsSequentialEquilibrium μ σ' (ρ ∘ r) (q ∘ r) ∧
      outcomeLaw μ σ ρ = outcomeLaw μ σ' (ρ ∘ r) := by
  obtain ⟨σ', hp, he⟩ := h.exists_isWeakPerfectBayesianEquilibrium_of_retraction hq r hr hfix
  exact ⟨σ', isSequentialEquilibrium_iff.mpr ⟨hp, fun m => hq.support_subset (hr m)⟩, he⟩

/-- Every Nash outcome has a sequential implementation on the same alphabets,
preserving the entire joint law, including the actual message labels. -/
theorem IsCheapTalkEquilibrium.exists_isSequentialEquilibrium
    (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    ∃ σ' ρ' q, G.IsSequentialEquilibrium μ σ' ρ' q ∧
      outcomeLaw μ σ ρ = outcomeLaw μ σ' ρ' := by
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  let R := (μ.iConvexComb σ).weights.support
  have : Nonempty R := (μ.iConvexComb σ).support_weights_nonempty.to_subtype
  let r := Function.invFun (Subtype.val : R → M)
  have hfix (m : M) (hm : m ∈ R) : (r m).val = m :=
    congrArg Subtype.val (Function.leftInverse_invFun Subtype.val_injective (⟨m, hm⟩ : R))
  obtain ⟨σ', hp, he⟩ := h.exists_isSequentialEquilibrium_of_retraction hq
    (fun m => (r m).val) (fun m => (r m).property) hfix
  exact ⟨σ', _, _, hp, he⟩

/-- With full support the whole sender policy is preserved. -/
theorem IsCheapTalkEquilibrium.exists_isSequentialEquilibrium_of_fullSupport
    (h : G.IsCheapTalkEquilibrium μ σ ρ) (hμ : ∀ ω, ω ∈ μ.weights.support) :
    ∃ ρ' q, G.IsSequentialEquilibrium μ σ ρ' q ∧ outcomeLaw μ σ ρ = outcomeLaw μ σ ρ' := by
  obtain ⟨ρ', q, hp, he⟩ := h.exists_isWeakPerfectBayesianEquilibrium_of_fullSupport hμ
  exact ⟨ρ', q, (isSequentialEquilibrium_iff_of_fullSupport hμ).mpr hp, he⟩

variable (G μ)

/-- **Outcome equivalence.** Sequential equilibrium and policy Nash equilibrium
implement exactly the same joint laws in cheap talk. -/
theorem exists_isSequentialEquilibrium_outcomeLaw_iff (π : StdSimplex ℝ (Ω × M × A)) :
    (∃ σ ρ q, G.IsSequentialEquilibrium μ σ ρ q ∧ outcomeLaw μ σ ρ = π) ↔
      ∃ σ ρ, G.IsCheapTalkEquilibrium μ σ ρ ∧ outcomeLaw μ σ ρ = π := by
  constructor
  · rintro ⟨σ, ρ, q, h, he⟩
    exact ⟨σ, ρ, h.isCheapTalkEquilibrium, he⟩
  · rintro ⟨σ, ρ, h, rfl⟩
    obtain ⟨σ', ρ', q, hp, he⟩ := h.exists_isSequentialEquilibrium
    exact ⟨σ', ρ', q, hp, he.symm⟩

/-- The equilibrium payoff set consists exactly of sequential payoff pairs. -/
theorem mem_cheapTalkPayoffs_iff_exists_isSequentialEquilibrium {p : ℝ × ℝ} :
    p ∈ G.cheapTalkPayoffs μ M ↔
      ∃ (σ : Experiment Ω M) (ρ : Experiment M A) (q : M → StdSimplex ℝ Ω),
        G.IsSequentialEquilibrium μ σ ρ q ∧
        (G.senderPolicyPayoff μ σ ρ, G.receiverPolicyPayoff μ σ ρ) = p := by
  constructor
  · rintro ⟨σ, ρ, h, rfl⟩
    obtain ⟨σ', ρ', q, hp, he⟩ := h.exists_isSequentialEquilibrium
    exact ⟨σ', ρ', q, hp, Prod.ext (G.senderPolicyPayoff_eq_of_outcomeLaw_eq he.symm)
      (G.receiverPolicyPayoff_eq_of_outcomeLaw_eq he.symm)⟩
  · rintro ⟨σ, ρ, q, h, he⟩
    exact ⟨σ, ρ, h.isCheapTalkEquilibrium, he⟩

variable (M) [Nonempty M] [Nonempty A]

/-- Every finite nonempty pair of alphabets admits a sequential equilibrium
in cheap talk. The state type can be infinite.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Corollary 7.58,
specialized to cheap talk and extended to finitely supported priors. -/
theorem exists_isSequentialEquilibrium :
    ∃ (σ : Experiment Ω M) (ρ : Experiment M A) (q : M → StdSimplex ℝ Ω),
      G.IsSequentialEquilibrium μ σ ρ q := by
  obtain ⟨σ, ρ, h⟩ := G.exists_isCheapTalkEquilibrium (M := M) μ
  obtain ⟨σ', ρ', q, hp, -⟩ := h.exists_isSequentialEquilibrium
  exact ⟨σ', ρ', q, hp⟩

/-- Some sequential assessment maximizes any continuous objective on the entire
Nash payoff set. In particular either player's optimum can be attained. -/
theorem exists_isSequentialEquilibrium_isMaxOn {Y : Type*} [LinearOrder Y]
    [TopologicalSpace Y] [ClosedIciTopology Y] {f : ℝ × ℝ → Y}
    (hf : ContinuousOn f (G.cheapTalkPayoffs μ M)) :
    ∃ (σ : Experiment Ω M) (ρ : Experiment M A) (q : M → StdSimplex ℝ Ω),
      G.IsSequentialEquilibrium μ σ ρ q ∧ IsMaxOn f (G.cheapTalkPayoffs μ M)
        (G.senderPolicyPayoff μ σ ρ, G.receiverPolicyPayoff μ σ ρ) := by
  obtain ⟨σ, ρ, h⟩ := G.exists_isCheapTalkEquilibrium (M := M) μ
  obtain ⟨p, hp, hmax⟩ := (G.isCompact_cheapTalkPayoffs μ M).exists_isMaxOn
    ⟨_, σ, ρ, h, rfl⟩ hf
  obtain ⟨σ', ρ', q, h', rfl⟩ := (G.mem_cheapTalkPayoffs_iff_exists_isSequentialEquilibrium μ).mp hp
  exact ⟨σ', ρ', q, h', hmax⟩

end

end GameTheoryLib.SenderReceiverGame
