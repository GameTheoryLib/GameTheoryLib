module

public import GameTheoryLib.Information.Communication.Commitment
public import GameTheoryLib.Information.Communication.OptimalCheapTalk

import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Comparing cheap talk with commitment

On a common alphabet, optimistic commitment weakly improves on the best
cheap-talk equilibrium for the sender. Equality is equivalent to an optimal
commitment satisfying the sender's incentives without commitment. The same
lower bound can fail under pessimism, as the `RandomizedAdvice` consumer shows.
See `IsReceiverBestResponse.le_commitmentValue_of_indifferent` for a sufficient
tie condition and `lt_pessimistic_commitmentValue_iff` for strict guarantees.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity

variable {Ω A M N : Type*} (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)

/-- Best equilibrium payoff for the sender without commitment on alphabet `M`.
Finite nonempty actions and nonempty messages ensure attainment. -/
@[expose]
noncomputable def senderCheapTalkValue (M : Type*) : ℝ :=
  sSup (Prod.fst '' G.cheapTalkPayoffs μ M)

variable [Finite A] {μ} {σ : Experiment Ω M} {ρ : Experiment M A}

/-- An equilibrium without commitment cannot beat the best such equilibrium. -/
theorem IsCheapTalkEquilibrium.le_senderCheapTalkValue {G : SenderReceiverGame Ω A}
    (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    G.senderPolicyPayoff μ σ ρ ≤ G.senderCheapTalkValue μ M :=
  le_csSup ((G.isCompact_cheapTalkPayoffs μ M).image continuous_fst).bddAbove
    ⟨_, ⟨σ, ρ, h, rfl⟩, rfl⟩

variable (μ) (M : Type*) [Nonempty A] [Nonempty M]

/-- The best cheap-talk sender payoff is realized by an equilibrium. -/
theorem exists_isCheapTalkEquilibrium_eq_senderCheapTalkValue :
    ∃ (σ : Experiment Ω M) (ρ : Experiment M A), G.IsCheapTalkEquilibrium μ σ ρ ∧
      G.senderPolicyPayoff μ σ ρ = G.senderCheapTalkValue μ M := by
  obtain ⟨σ, ρ, h, hmax⟩ := G.exists_senderOptimal_isCheapTalkEquilibrium μ M
  refine ⟨σ, ρ, h, h.le_senderCheapTalkValue.antisymm
    (csSup_le ⟨_, _, ⟨σ, ρ, h, rfl⟩, rfl⟩ ?_)⟩
  rintro _ ⟨_, ⟨σ', ρ', h', rfl⟩, rfl⟩
  exact hmax σ' ρ' h'

/-- The most favorable prior best action can be sustained by babbling. -/
theorem senderValue_le_senderCheapTalkValue :
    G.senderValue μ ≤ G.senderCheapTalkValue μ M := by
  obtain ⟨a, ha, he⟩ := G.exists_isBestResponse_eq_senderValue μ
  have h := ha.isCheapTalkEquilibrium (.single (Classical.arbitrary M))
  simpa only [senderPolicyPayoff, Experiment.postprocess, iConvexComb_const, iConvexComb_single,
    he] using h.le_senderCheapTalkValue

/-- Optimistic commitment dominates even the best cheap-talk equilibrium
on exactly the same alphabet, including when there are too few messages to
attain the unrestricted persuasion value. -/
theorem senderCheapTalkValue_le_optimistic :
    G.senderCheapTalkValue μ M ≤ G.commitmentValue μ M .optimistic := by
  obtain ⟨σ, ρ, h, he⟩ := G.exists_isCheapTalkEquilibrium_eq_senderCheapTalkValue μ M
  exact he.symm.trans_le h.2.le_optimistic_commitmentValue

variable {M}

/-- Extra messages cannot hurt the sender's best equilibrium payoff. -/
theorem senderCheapTalkValue_mono (e : M ↪ N) :
    G.senderCheapTalkValue μ M ≤ G.senderCheapTalkValue μ N := by
  obtain ⟨σ, ρ, h, he⟩ := G.exists_isCheapTalkEquilibrium_eq_senderCheapTalkValue μ M
  obtain ⟨σ', ρ', h', he'⟩ := G.cheapTalkPayoffs_mono μ e ⟨σ, ρ, h, rfl⟩
  rw [he] at he'
  exact (congrArg Prod.fst he').symm.trans_le h'.le_senderCheapTalkValue

omit [Nonempty M] in
/-- Preserving just the sender's optimum needs at most one label per
positive-prior state, even when the pair of payoffs needs one more. -/
theorem senderCheapTalkValue_eq_fin (e : Fin μ.weights.support.card ↪ M) :
    G.senderCheapTalkValue μ M = G.senderCheapTalkValue μ (Fin μ.weights.support.card) := by
  have : NeZero μ.weights.support.card :=
    ⟨Finset.card_ne_zero.mpr μ.support_weights_nonempty⟩
  have : Nonempty M := ⟨e 0⟩
  refine le_antisymm ?_ (G.senderCheapTalkValue_mono μ e)
  obtain ⟨σ, ρ, h, he⟩ := G.exists_isCheapTalkEquilibrium_eq_senderCheapTalkValue μ M
  obtain ⟨σ', hr⟩ := h.exists_small_support
  obtain ⟨i⟩ : Nonempty ((μ.iConvexComb σ').weights.support ↪ Fin μ.weights.support.card) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hr.card_le)
  obtain ⟨σ'', g, h', he'⟩ := hr.equilibrium.exists_relabel i
  rw [hr.senderPolicyPayoff_eq, he] at he'
  exact (congrArg Prod.fst he').symm.trans_le h'.le_senderCheapTalkValue

variable (M : Type*) [Nonempty M]

/-- No gain from optimistic commitment exactly when some optimal commitment
is also incentive compatible for the informed sender. -/
theorem senderCheapTalkValue_eq_optimistic_iff :
    G.senderCheapTalkValue μ M = G.commitmentValue μ M .optimistic ↔
      ∃ (σ : Experiment Ω M) (ρ : Experiment M A),
        (G.policyGame μ M).IsStackelbergEquilibrium .optimistic σ ρ ∧
        G.IsSenderBestResponse μ σ ρ := by
  constructor
  · intro he
    obtain ⟨σ, ρ, h, hv⟩ := G.exists_isCheapTalkEquilibrium_eq_senderCheapTalkValue μ M
    exact ⟨σ, ρ, G.isStackelbergEquilibrium_optimistic_iff.mpr ⟨h.2, hv.trans he⟩, h.1⟩
  · rintro ⟨σ, ρ, h, hs⟩
    obtain ⟨hr, hv⟩ := G.isStackelbergEquilibrium_optimistic_iff.mp h
    exact (G.senderCheapTalkValue_le_optimistic μ M).antisymm
      (hv.symm.trans_le (IsCheapTalkEquilibrium.le_senderCheapTalkValue ⟨hs, hr⟩))

/-- The commitment gain is positive exactly when one experiment and a best
reply beat every cheap-talk equilibrium on the given alphabet. -/
theorem senderCheapTalkValue_lt_optimistic_iff :
    G.senderCheapTalkValue μ M < G.commitmentValue μ M .optimistic ↔
      ∃ (σ : Experiment Ω M) (ρ : Experiment M A), G.IsReceiverBestResponse μ σ ρ ∧
        ∀ (σ' : Experiment Ω M) (ρ' : Experiment M A), G.IsCheapTalkEquilibrium μ σ' ρ' →
          G.senderPolicyPayoff μ σ' ρ' < G.senderPolicyPayoff μ σ ρ := by
  constructor
  · intro h
    obtain ⟨σ, ρ, hr, he⟩ := G.optimistic_commitmentValue_mem μ M
    exact ⟨σ, ρ, hr.1, fun _ _ h' => h'.le_senderCheapTalkValue.trans_lt (h.trans_eq he.symm)⟩
  · rintro ⟨σ, ρ, hr, h⟩
    obtain ⟨σ', ρ', h', he⟩ := G.exists_isCheapTalkEquilibrium_eq_senderCheapTalkValue μ M
    exact he.symm.trans_lt ((h _ _ h').trans_le hr.le_optimistic_commitmentValue)

end

end GameTheoryLib.SenderReceiverGame
