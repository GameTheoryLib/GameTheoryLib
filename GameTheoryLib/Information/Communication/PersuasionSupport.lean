module

public import GameTheoryLib.Information.Communication.BestResponse
public import Mathlib.Data.Set.Card

import GameTheoryLib.MathlibExtras.SmallSupport
import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Reducing the number of signals in persuasion

Reweight the reached posteriors to favor the sender while keeping the receiver's
policy optimal. The bound counts all signals used by the new experiment, even at
states of prior probability zero. No finiteness assumption on the types is needed.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω S A : Type*} {G : SenderReceiverGame Ω A} {μ : StdSimplex ℝ Ω}
  {P Q : Experiment Ω S} {ρ : Experiment S A}

/-- A smaller experiment that preserves posterior beliefs and the receiver's best
reply, and weakly improves the sender payoff. -/
structure IsPersuasionReduction (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)
    (P : Experiment Ω S) (ρ : Experiment S A) (Q : Experiment Ω S) : Prop where
  /-- The receiver can keep the entire policy, including replies at dropped labels. -/
  bestResponse : G.IsReceiverBestResponse μ Q ρ
  /-- Only previously reached signals can be reached. -/
  support_subset : (μ.iConvexComb Q).weights.support ⊆ (μ.iConvexComb P).weights.support
  /-- Even a null state uses only signals of positive ex ante probability. -/
  row_subset : ∀ ω, (Q ω).weights.support ⊆ (μ.iConvexComb Q).weights.support
  /-- Every original choice of posteriors remains valid. -/
  isPosterior : ∀ {q}, Experiment.IsPosterior μ P q → Experiment.IsPosterior μ Q q
  /-- At most one signal per state of positive prior probability is needed. -/
  card_le : (μ.iConvexComb Q).weights.support.card ≤ μ.weights.support.card
  /-- Reweighting favors the sender. -/
  sender_le : G.senderPolicyPayoff μ P ρ ≤ G.senderPolicyPayoff μ Q ρ

/-- Count signals across every row, including those at null states. -/
theorem IsPersuasionReduction.ncard_le (h : G.IsPersuasionReduction μ P ρ Q) :
    {s | ∃ ω, (Q ω).weights s ≠ 0}.ncard ≤ μ.weights.support.card := by
  have hs : {s | ∃ ω, (Q ω).weights s ≠ 0} ⊆ ((μ.iConvexComb Q).weights.support : Set S) := by
    rintro s ⟨ω, hω⟩
    exact h.row_subset ω (Finsupp.mem_support_iff.mpr hω)
  exact (Set.ncard_le_ncard hs).trans (by rw [Set.ncard_coe_finset]; exact h.card_le)

/-- Reweight the posteriors of an experiment facing a best response, possibly
randomized. The new experiment needs at most as many signals as the support
of the prior. This holds even with infinitely many available actions.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), online appendix
§4, Proposition 4, adapted to a given policy pair and finitely supported laws. -/
theorem IsReceiverBestResponse.exists_small_support (h : G.IsReceiverBestResponse μ P ρ) :
    ∃ Q, G.IsPersuasionReduction μ P ρ Q := by
  classical
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ P
  obtain ⟨τ, ht, hv⟩ := exists_isSupportReduction (μ.iConvexComb P) q
    fun s => (ρ s).iConvexComb fun a => (q s).iConvexComb fun ω => G.senderPayoff ω a
  obtain ⟨R, he, hr⟩ := Experiment.exists_isPosterior_of_iConvexComb_eq
    (ht.iConvexComb_eq.trans hq.iConvexComb_eq)
  -- A null state can transmit the new signal law itself.
  let Q : Experiment Ω S := fun ω => if ω ∈ μ.weights.support then R ω else τ
  have hrow (ω : Ω) (hω : ω ∈ μ.weights.support) : Q ω = R ω := ite_eq_left hω
  have hlaw : μ.iConvexComb Q = τ :=
    (iConvexComb_congr fun ω hω => hrow ω (Finsupp.mem_support_iff.mpr hω)).trans he
  have hQ : Experiment.IsPosterior μ Q q := hr.congr hrow fun _ _ => rfl
  have hsub : (μ.iConvexComb Q).weights.support ⊆ (μ.iConvexComb P).weights.support :=
    hlaw.symm ▸ ht.support_subset
  refine ⟨Q, ⟨?_, hsub, ?_, ?_, ?_, ?_⟩⟩
  · exact (G.isReceiverBestResponse_iff_of_isPosterior hQ).mpr fun s hs =>
      (G.isReceiverBestResponse_iff_of_isPosterior hq).mp h s (hsub hs)
  · intro ω
    by_cases hω : ω ∈ μ.weights.support
    · exact fun _ hs => mem_support_iConvexComb_iff.mpr ⟨ω, hω, hs⟩
    · rw [hlaw, show Q ω = τ from ite_eq_right hω]
  · intro q' hq'
    exact hQ.congr (fun _ _ => rfl) fun _ hs => hq'.eq_of_mem_support hq (hsub hs)
  · rw [hlaw, ← hq.iConvexComb_eq]
    exact ht.card_le
  · rw [G.senderPolicyPayoff_eq_of_isPosterior hq, G.senderPolicyPayoff_eq_of_isPosterior hQ,
      hlaw]
    exact hv

end

end GameTheoryLib.SenderReceiverGame
