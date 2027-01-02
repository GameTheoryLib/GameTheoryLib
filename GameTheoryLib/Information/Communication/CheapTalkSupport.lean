module

public import GameTheoryLib.Information.Communication.CheapTalkSplitting

import GameTheoryLib.MathlibExtras.SmallSupport
import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Reducing the number of reached messages

In cheap talk one can reweight the reached posteriors while keeping the receiver's
entire policy. Every sender type of positive probability stays indifferent among its
remaining messages. Choosing the weights to favor the receiver gives an equilibrium
with at most as many reached messages as there are states of positive prior probability.
One more message suffices to keep both payoffs exactly. The distribution of actions can change.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω M N A : Type*} {G : SenderReceiverGame Ω A} {μ : StdSimplex ℝ Ω}
  {σ σ' : Experiment Ω M} {ρ : Experiment M A}

/-- Two best responses to the same receiver give each positive-prior type the same payoff. -/
theorem IsSenderBestResponse.interim_payoff_eq (h : G.IsSenderBestResponse μ σ ρ)
    (h' : G.IsSenderBestResponse μ σ' ρ) {ω : Ω} (hω : ω ∈ μ.weights.support) :
    (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω) =
      (σ'.postprocess ρ ω).iConvexComb (G.senderPayoff ω) :=
  ((G.isSenderBestResponse_iff_interim.mp h') ω hω (σ ω)).antisymm
    ((G.isSenderBestResponse_iff_interim.mp h) ω hω (σ' ω))

/-- An equilibrium obtained by reducing the support of the sender's message law.
The receiver keeps the same policy, including replies to messages no longer reached. -/
structure IsCheapTalkReduction (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)
    (σ : Experiment Ω M) (ρ : Experiment M A) (σ' : Experiment Ω M) (extra : ℕ := 0) : Prop where
  /-- The new policies are an equilibrium. -/
  equilibrium : G.IsCheapTalkEquilibrium μ σ' ρ
  /-- Only previously reached messages can be reached. -/
  support_subset : (μ.iConvexComb σ').weights.support ⊆ (μ.iConvexComb σ).weights.support
  /-- Every original system of posterior beliefs remains valid. -/
  isPosterior : ∀ {q}, Experiment.IsPosterior μ σ q → Experiment.IsPosterior μ σ' q
  /-- Each extra constraint allows one more message beyond the size of the prior support. -/
  card_le : (μ.iConvexComb σ').weights.support.card ≤ μ.weights.support.card + extra
  /-- Each sender type that can occur keeps its conditional payoff. -/
  sender_eq : ∀ ω ∈ μ.weights.support, (σ'.postprocess ρ ω).iConvexComb (G.senderPayoff ω) =
    (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω)
  /-- The receiver's payoff can only increase. -/
  receiver_le : G.receiverPolicyPayoff μ σ ρ ≤ G.receiverPolicyPayoff μ σ' ρ

variable {k : ℕ}

/-- Reducing the message support preserves the sender's ex ante payoff. -/
theorem IsCheapTalkReduction.senderPolicyPayoff_eq (h : G.IsCheapTalkReduction μ σ ρ σ' k) :
    G.senderPolicyPayoff μ σ' ρ = G.senderPolicyPayoff μ σ ρ :=
  iConvexComb_congr fun ω hω => h.sender_eq ω (Finsupp.mem_support_iff.mpr hω)

/-- A positive-prior type uses only messages it already used before reduction. -/
theorem IsCheapTalkReduction.support_subset_of_mem (h : G.IsCheapTalkReduction μ σ ρ σ' k)
    {ω : Ω} (hω : ω ∈ μ.weights.support) : (σ' ω).weights.support ⊆ (σ ω).weights.support := by
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  intro m hm
  obtain ⟨hm', hω'⟩ := (h.isPosterior hq).mem_support_iff.mpr ⟨hω, hm⟩
  exact (hq.mem_support_iff.mp ⟨h.support_subset hm', hω'⟩).2

/-- Preserve any `k` prescribed averages of functions of the message, allowing at
most `k` extra reached messages beyond the size of the prior support. -/
theorem IsCheapTalkEquilibrium.exists_small_support_of_moments
    (h : G.IsCheapTalkEquilibrium μ σ ρ) (u : Fin k → M → ℝ) :
    ∃ σ', G.IsCheapTalkReduction μ σ ρ σ' k ∧
      ∀ j, (μ.iConvexComb σ').iConvexComb (u j) = (μ.iConvexComb σ).iConvexComb (u j) := by
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  have hs := (G.isCheapTalkEquilibrium_iff_isCheapTalkSplitting hq).mp h
  obtain ⟨τ, ht, hu, hv⟩ := exists_isSupportReduction_of_moments (μ.iConvexComb σ) q u
    fun m => (ρ m).iConvexComb fun a => (q m).iConvexComb fun ω => G.receiverPayoff ω a
  have hs' := hs.reweight ht.support_subset (ht.iConvexComb_eq.trans hs.barycenter)
  obtain ⟨σ', he, hq', h'⟩ := G.isCheapTalkSplitting_iff.mp hs'
  have hsub : (μ.iConvexComb σ').weights.support ⊆ (μ.iConvexComb σ).weights.support :=
    he.symm ▸ ht.support_subset
  refine ⟨σ', ⟨h', hsub, ?_, ?_, fun _ hω => h'.1.interim_payoff_eq h.1 hω, ?_⟩, he.symm ▸ hu⟩
  · intro q' hq₀
    exact hq'.congr (fun _ _ => rfl) fun _ hm => hq₀.eq_of_mem_support hq (hsub hm)
  · rw [he, ← hs.barycenter] -- The mixture of the original posteriors is the prior.
    exact ht.card_le
  · rw [G.receiverPolicyPayoff_eq_of_isPosterior hq, G.receiverPolicyPayoff_eq_of_isPosterior hq',
      he]
    exact hv

/-- Every cheap-talk equilibrium admits a reduction on the original alphabet. The
bound uses only the prior support, even for infinite state, message and action types. -/
theorem IsCheapTalkEquilibrium.exists_small_support (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    ∃ σ', G.IsCheapTalkReduction μ σ ρ σ' := by
  obtain ⟨σ', h', -⟩ := h.exists_small_support_of_moments (k := 0) Fin.elim0
  exact ⟨σ', h'⟩

/-- Preserving the receiver's expected payoff exactly costs at most one extra message.
The sender's payoff is already preserved at each state of positive prior mass. -/
theorem IsCheapTalkEquilibrium.exists_small_support_eq (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    ∃ σ', G.IsCheapTalkReduction μ σ ρ σ' 1 ∧
      G.receiverPolicyPayoff μ σ' ρ = G.receiverPolicyPayoff μ σ ρ := by
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  obtain ⟨σ', h', he⟩ := h.exists_small_support_of_moments (k := 1)
    fun _ m => (ρ m).iConvexComb fun a => (q m).iConvexComb fun ω => G.receiverPayoff ω a
  refine ⟨σ', h', ?_⟩
  rw [G.receiverPolicyPayoff_eq_of_isPosterior (h'.isPosterior hq),
    G.receiverPolicyPayoff_eq_of_isPosterior hq]
  exact he 0

/-- Reproduce an equilibrium payoff pair on any alphabet into which the reached labels
embed. The new receiver uses the old replies, copying a reached reply at spare labels. -/
theorem IsCheapTalkEquilibrium.exists_relabel (h : G.IsCheapTalkEquilibrium μ σ ρ)
    (e : (μ.iConvexComb σ).weights.support ↪ N) :
    ∃ (σ' : Experiment Ω N) (g : N → M), G.IsCheapTalkEquilibrium μ σ' (ρ ∘ g) ∧
      (G.senderPolicyPayoff μ σ' (ρ ∘ g), G.receiverPolicyPayoff μ σ' (ρ ∘ g)) =
      (G.senderPolicyPayoff μ σ ρ, G.receiverPolicyPayoff μ σ ρ) := by
  classical
  let τ := μ.iConvexComb σ
  obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr τ.weights_ne_zero
  let : Nonempty τ.weights.support := ⟨⟨m₀, hm₀⟩⟩
  let f (m : M) := if hm : m ∈ τ.weights.support then e ⟨m, hm⟩ else e ⟨m₀, hm₀⟩
  let g (n : N) : M := (Function.invFun e n).val
  have hgf (m : M) (hm : m ∈ τ.weights.support) : g (f m) = m := by
    simp only [f, dite_eq_left hm, g, Function.leftInverse_invFun e.injective _]
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  have hs := (G.isCheapTalkEquilibrium_iff_isCheapTalkSplitting hq).mp h
  have hs' : G.IsCheapTalkSplitting μ (τ.map f) (q ∘ g) (ρ ∘ g) := by
    have hmem (n : N) : g n ∈ τ.weights.support := (Function.invFun e n).property
    refine ⟨?_, fun n _ ω hω j => hs.sender_optimal (g n) (hmem n) ω hω (g j),
      fun n _ => hs.receiver_optimal (g n) (hmem n)⟩
    rw [iConvexComb_map, ← hs.barycenter]
    exact iConvexComb_congr fun m hm => congrArg q (hgf m (Finsupp.mem_support_iff.mpr hm))
  obtain ⟨σ', he, hq', h'⟩ := G.isCheapTalkSplitting_iff.mp hs'
  refine ⟨σ', g, h', ?_⟩
  rw [G.senderPolicyPayoff_eq_of_isPosterior hq', G.senderPolicyPayoff_eq_of_isPosterior hq,
    G.receiverPolicyPayoff_eq_of_isPosterior hq', G.receiverPolicyPayoff_eq_of_isPosterior hq,
    he, iConvexComb_map, iConvexComb_map]
  apply Prod.ext <;> refine iConvexComb_congr fun m hm => ?_ <;>
    simp only [Function.comp_apply, hgf m (Finsupp.mem_support_iff.mpr hm)]

variable (G μ)

/-- Equilibrium payoff pairs on message alphabet `M`, sender first. -/
@[expose]
def cheapTalkPayoffs (M : Type*) : Set (ℝ × ℝ) :=
  {p | ∃ (σ : Experiment Ω M) (ρ : Experiment M A), G.IsCheapTalkEquilibrium μ σ ρ ∧
    (G.senderPolicyPayoff μ σ ρ, G.receiverPolicyPayoff μ σ ρ) = p}

/-- Enlarging the message alphabet preserves attainable equilibrium payoffs. -/
theorem cheapTalkPayoffs_mono (e : M ↪ N) :
    G.cheapTalkPayoffs μ M ⊆ G.cheapTalkPayoffs μ N := by
  rintro _ ⟨σ, ρ, h, rfl⟩
  obtain ⟨σ', g, h', he⟩ := h.exists_relabel (N := N)
    ⟨fun m => e m.val, fun _ _ h => Subtype.ext (e.injective h)⟩
  exact ⟨σ', ρ ∘ g, h', he⟩

/-- The payoff set stabilizes once the alphabet can hold one more message than
the number of states of positive prior probability. -/
theorem cheapTalkPayoffs_eq_fin (e : Fin (μ.weights.support.card + 1) ↪ M) :
    G.cheapTalkPayoffs μ M = G.cheapTalkPayoffs μ (Fin (μ.weights.support.card + 1)) := by
  refine Set.Subset.antisymm ?_ (G.cheapTalkPayoffs_mono μ e)
  rintro _ ⟨σ, ρ, h, rfl⟩
  obtain ⟨σ', h', hr⟩ := h.exists_small_support_eq
  obtain ⟨i⟩ : Nonempty ((μ.iConvexComb σ').weights.support ↪
      Fin (μ.weights.support.card + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h'.card_le)
  obtain ⟨σ'', g, h'', he⟩ := h'.equilibrium.exists_relabel i
  rw [h'.senderPolicyPayoff_eq, hr] at he
  exact ⟨σ'', ρ ∘ g, h'', he⟩

end

end GameTheoryLib.SenderReceiverGame
