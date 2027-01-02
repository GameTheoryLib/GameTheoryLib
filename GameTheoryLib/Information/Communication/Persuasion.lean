module

public import GameTheoryLib.Information.Communication.BestResponse
public import GameTheoryLib.MathlibExtras.ConcaveEnvelope

import GameTheoryLib.Information.Communication.PersuasionSupport
import GameTheoryLib.Information.Experiments.Blackwell
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Bayesian persuasion

A sender commits to an experiment about an unknown state. After each reached signal the
receiver chooses a best action. For finite nonempty actions, breaking ties
in the sender's favor gives an optimal experiment attaining the concave envelope of the
sender's value at the prior. The upper bound holds for every randomized best reply.
The state space can be arbitrary. Only the support of the prior enters the bound on
the number of recommendations, and the sender's payoff may be unbounded across states.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Section I.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras

namespace SenderReceiverGame

variable {Ω A S : Type*} (G : SenderReceiverGame Ω A)

/-- Supremum of the sender's payoffs over the receiver's best actions at belief `μ`.
For finite nonempty actions this is the payoff under sender-favorable tie breaking. -/
@[expose]
noncomputable def senderValue (μ : StdSimplex ℝ Ω) : ℝ :=
  ⨆ a : {a // G.IsBestResponse μ a}, μ.iConvexComb fun ω => G.senderPayoff ω a

variable [Finite A]

/-- Every best action of the receiver gives the sender at most their value at this belief. -/
theorem iConvexComb_le_senderValue {μ : StdSimplex ℝ Ω} {a : A} (ha : G.IsBestResponse μ a) :
    (μ.iConvexComb fun ω => G.senderPayoff ω a) ≤ G.senderValue μ :=
  le_ciSup (f := fun a : {a // G.IsBestResponse μ a} => μ.iConvexComb fun ω => G.senderPayoff ω a)
    (Set.finite_range _).bddAbove ⟨a, ha⟩

/-- Some best action of the receiver gives the sender their value at this belief. -/
theorem exists_isBestResponse_eq_senderValue [Nonempty A] (μ : StdSimplex ℝ Ω) :
    ∃ a, G.IsBestResponse μ a ∧ (μ.iConvexComb fun ω => G.senderPayoff ω a) = G.senderValue μ := by
  obtain ⟨a₀, ha₀⟩ := G.exists_isBestResponse μ
  have : Nonempty {a // G.IsBestResponse μ a} := ⟨⟨a₀, ha₀⟩⟩
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite
    (f := fun a : {a // G.IsBestResponse μ a} => μ.iConvexComb fun ω => G.senderPayoff ω a)
  exact ⟨a, a.2, ha⟩

/-- On the face spanned by a finite set of states, the sender's value is bounded
above, even when the payoffs across all states are unbounded. -/
theorem bddAbove_senderValue_of_support [Nonempty A] (s : Finset Ω) :
    BddAbove (G.senderValue '' {q | q.weights.support ⊆ s}) := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun x : s × A => G.senderPayoff x.1 x.2).bddAbove
  refine ⟨C, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨a, -, ha⟩ := G.exists_isBestResponse_eq_senderValue q
  rw [← ha]
  calc (q.iConvexComb fun ω => G.senderPayoff ω a) ≤ q.iConvexComb fun _ => C :=
        iConvexComb_mono fun ω hω => hC ⟨(⟨ω, hq hω⟩, a), rfl⟩
    _ = C := iConvexComb_const q C

/-- With finite states the bound holds over all beliefs at once. -/
theorem bddAbove_range_senderValue [Finite Ω] [Nonempty A] :
    BddAbove (Set.range G.senderValue) := by
  let := Fintype.ofFinite Ω
  simpa using G.bddAbove_senderValue_of_support Finset.univ

/-- The sender can always keep the value at the prior. -/
theorem senderValue_le_concaveEnvelope [Nonempty A] (μ : StdSimplex ℝ Ω) :
    G.senderValue μ ≤ concaveEnvelope G.senderValue μ :=
  le_concaveEnvelope_of_support (G.bddAbove_senderValue_of_support _)

variable {μ : StdSimplex ℝ Ω} {P : Experiment Ω S} {ρ : Experiment S A}
  {q : S → StdSimplex ℝ Ω}

/-- At a fixed experiment every best response gives at most the average
sender-favorable value at the reached posteriors.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, Remark 18.1.1, with the sender payoff averaged under each posterior. -/
theorem IsReceiverBestResponse.le_iConvexComb_senderValue {G : SenderReceiverGame Ω A}
    (h : G.IsReceiverBestResponse μ P ρ) (hq : Experiment.IsPosterior μ P q) :
    G.senderPolicyPayoff μ P ρ ≤ (μ.iConvexComb P).iConvexComb fun s => G.senderValue (q s) := by
  rw [G.senderPolicyPayoff_eq_of_isPosterior hq]
  refine iConvexComb_mono fun s hs => ?_
  exact (iConvexComb_mono fun a ha =>
    G.iConvexComb_le_senderValue
      ((G.isReceiverBestResponse_iff_of_isPosterior hq).mp h s hs a ha)).trans_eq
        (iConvexComb_const (ρ s) _)

/-- A deterministic rule can attain the optimistic value of any fixed experiment.
At a reached signal it maximizes the sender payoff among receiver best actions.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), §I.A–B. -/
theorem exists_isOptimalRule_eq_iConvexComb_senderValue [Nonempty A]
    (hq : Experiment.IsPosterior μ P q) :
    ∃ δ, G.IsOptimalRule μ P δ ∧ G.expectedSenderPayoff μ P δ =
      (μ.iConvexComb P).iConvexComb fun s => G.senderValue (q s) := by
  choose δ hδ hval using fun s => G.exists_isBestResponse_eq_senderValue (q s)
  refine ⟨δ, (G.isOptimalRule_iff_of_isPosterior hq).mpr fun s _ => hδ s, ?_⟩
  rw [expectedSenderPayoff, ← hq.iConvexComb_iConvexComb fun ω s => G.senderPayoff ω (δ s)]
  exact iConvexComb_congr fun s _ => hval s

/-- Recommending the sampled action of a sender-favorable best reply preserves
the optimistic value, even if several original signals induce the same action.
Any better best response after pooling could be simulated before pooling.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Proposition 1,
proof of (i) implies (ii), with randomized replies and explicit tie breaking. -/
theorem IsReceiverBestResponse.iConvexComb_senderValue_postprocess_eq
    {G : SenderReceiverGame Ω A} (h : G.IsReceiverBestResponse μ P ρ)
    (hq : Experiment.IsPosterior μ P q) {r : A → StdSimplex ℝ Ω}
    (hr : Experiment.IsPosterior μ (P.postprocess ρ) r)
    (hv : G.senderPolicyPayoff μ P ρ =
      (μ.iConvexComb P).iConvexComb fun s => G.senderValue (q s)) :
    ((μ.iConvexComb (P.postprocess ρ)).iConvexComb fun a => G.senderValue (r a)) =
      (μ.iConvexComb P).iConvexComb fun s => G.senderValue (q s) := by
  have : Nonempty A := (μ.iConvexComb (P.postprocess ρ)).nonempty
  refine le_antisymm ?_ ?_
  · obtain ⟨δ, hδ, he⟩ := G.exists_isOptimalRule_eq_iConvexComb_senderValue hr
    rw [← he, ← senderPolicyPayoff_deterministic]
    have hb := h.postprocess (G.isReceiverBestResponse_deterministic_iff.mpr hδ)
    simpa only [senderPolicyPayoff, Experiment.postprocess_assoc] using
      hb.le_iConvexComb_senderValue hq
  · rw [← hv]
    simpa only [senderPolicyPayoff_deterministic, expectedSenderPayoff_postprocess_id] using
      (G.isReceiverBestResponse_deterministic_iff.mpr h.isOptimalRule).le_iConvexComb_senderValue hr

/-- The value of any labeled splitting is at most the value of persuasion. -/
theorem iConvexComb_senderValue_le [Nonempty A] {τ : StdSimplex ℝ S}
    (h : τ.iConvexComb q = μ) :
    (τ.iConvexComb fun s => G.senderValue (q s)) ≤ concaveEnvelope G.senderValue μ :=
  iConvexComb_le_concaveEnvelope_of_support (G.bddAbove_senderValue_of_support _) h

/-- Every receiver best response, including a randomized one, gives the sender at most the
optimistic commitment value. This bound allows any resolution of receiver indifference. -/
theorem IsReceiverBestResponse.le_concaveEnvelope {G : SenderReceiverGame Ω A}
    {μ : StdSimplex ℝ Ω} {σ : Experiment Ω S} {ρ : Experiment S A}
    (h : G.IsReceiverBestResponse μ σ ρ) :
    G.senderPolicyPayoff μ σ ρ ≤ concaveEnvelope G.senderValue μ := by
  have : Nonempty A := (μ.iConvexComb (σ.postprocess ρ)).nonempty
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  exact (h.le_iConvexComb_senderValue hq).trans (G.iConvexComb_senderValue_le hq.iConvexComb_eq)

/-- A best reply attains the optimistic value of this experiment exactly when
every action it uses at a reached signal resolves ties in the sender's favor. -/
theorem IsReceiverBestResponse.senderPolicyPayoff_eq_iConvexComb_senderValue_iff
    {G : SenderReceiverGame Ω A} (h : G.IsReceiverBestResponse μ P ρ)
    (hq : Experiment.IsPosterior μ P q) :
    G.senderPolicyPayoff μ P ρ = (μ.iConvexComb P).iConvexComb (fun s => G.senderValue (q s)) ↔
      ∀ s ∈ (μ.iConvexComb P).weights.support, ∀ a ∈ (ρ s).weights.support,
        ((q s).iConvexComb fun ω => G.senderPayoff ω a) = G.senderValue (q s) := by
  have ha (s : S) (hs : s ∈ (μ.iConvexComb P).weights.support)
      (a : A) (ha : a ∈ (ρ s).weights.support) :
      ((q s).iConvexComb fun ω => G.senderPayoff ω a) ≤ G.senderValue (q s) :=
    G.iConvexComb_le_senderValue ((G.isReceiverBestResponse_iff_of_isPosterior hq).mp h s hs a ha)
  rw [G.senderPolicyPayoff_eq_of_isPosterior hq,
    iConvexComb_eq_iff_of_le _ (fun s hs =>
      (iConvexComb_mono (ha s hs)).trans_eq (iConvexComb_const (ρ s) _))]
  exact forall_congr' fun s => forall_congr' fun hs => by
    simpa only [iConvexComb_const] using
      iConvexComb_eq_iff_of_le (ρ s) (g := fun _ => G.senderValue (q s)) (ha s hs)

/-- A best reply attains the persuasion bound exactly when the posterior lottery
attains the envelope and every reached tie is resolved in the sender's favor. -/
theorem IsReceiverBestResponse.senderPolicyPayoff_eq_concaveEnvelope_iff
    {G : SenderReceiverGame Ω A} (h : G.IsReceiverBestResponse μ P ρ)
    (hq : Experiment.IsPosterior μ P q) :
    G.senderPolicyPayoff μ P ρ = concaveEnvelope G.senderValue μ ↔
      (μ.iConvexComb P).iConvexComb (fun s => G.senderValue (q s)) =
        concaveEnvelope G.senderValue μ ∧
      ∀ s ∈ (μ.iConvexComb P).weights.support, ∀ a ∈ (ρ s).weights.support,
        ((q s).iConvexComb fun ω => G.senderPayoff ω a) = G.senderValue (q s) := by
  have : Nonempty A := (μ.iConvexComb (P.postprocess ρ)).nonempty
  have h₁ := h.le_iConvexComb_senderValue hq
  have h₂ := G.iConvexComb_senderValue_le hq.iConvexComb_eq
  rw [← h.senderPolicyPayoff_eq_iConvexComb_senderValue_iff hq]
  exact ⟨fun he => ⟨h₂.antisymm (he ▸ h₁), h₁.antisymm (h₂.trans_eq he.symm)⟩,
    fun ⟨he, ht⟩ => ht.trans he⟩

/-- A strict gain over the prior needs at least two reached signals, even with
randomized replies. -/
theorem IsReceiverBestResponse.two_le_card_of_senderValue_lt {G : SenderReceiverGame Ω A}
    (h : G.IsReceiverBestResponse μ P ρ) (hlt : G.senderValue μ < G.senderPolicyPayoff μ P ρ) :
    2 ≤ (μ.iConvexComb P).weights.support.card := by
  by_contra! hcard
  obtain ⟨s, hs⟩ := (μ.iConvexComb P).support_weights_nonempty
  have he : μ.iConvexComb P = .single s :=
    eq_single_iff_forall_mem_support.mpr fun _ ht =>
      Finset.card_le_one_iff.mp (Nat.le_of_lt_succ hcard) ht hs
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ P
  have hm := hq.iConvexComb_eq
  have hu := h.le_iConvexComb_senderValue hq
  rw [he, iConvexComb_single] at hm hu
  rw [hm] at hu
  exact hlt.not_ge hu

/-- No experiment gives the sender more than the concave envelope of their value.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Corollary 2. -/
theorem expectedSenderPayoff_le {δ : S → A} (hδ : G.IsOptimalRule μ P δ) :
    G.expectedSenderPayoff μ P δ ≤ concaveEnvelope G.senderValue μ := by
  rw [← senderPolicyPayoff_deterministic]
  exact (G.isReceiverBestResponse_deterministic_iff.mpr hδ).le_concaveEnvelope

section Attainment

variable [Nonempty A]

/-- Among the experiments whose signals are recommendations that the receiver follows, one is the
best for the sender. -/
private theorem exists_isOptimalRule_forall_le (μ : StdSimplex ℝ Ω) :
    ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧ ∀ Q : Experiment Ω A, G.IsOptimalRule μ Q id →
      G.expectedSenderPayoff μ Q id ≤ G.expectedSenderPayoff μ P id := by
  let := Fintype.ofFinite A
  let K : Set (Ω → StdSimplex ℝ A) := {P | G.IsOptimalRule μ P id}
  have hw (ω : Ω) (a : A) : Continuous fun P : Ω → StdSimplex ℝ A => (P ω).weights a :=
    (StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply ω)
  have hK : IsClosed K := by
    simp only [K, IsOptimalRule, Set.ofPred_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    simp only [iConvexComb_eq_sum μ, Finsupp.sum, smul_eq_mul]
    exact isClosed_le
      (continuous_finsetSum _ fun ω _ => continuous_const.mul ((hw ω a).mul continuous_const))
      (continuous_finsetSum _ fun ω _ => continuous_const.mul ((hw ω a).mul continuous_const))
  have hne : K.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := G.exists_isBestResponse μ
    refine ⟨fun _ => .single a₀, fun a b => ?_⟩
    simp only [iConvexComb_const_mul]
    by_cases h : a = a₀
    · subst h
      exact mul_le_mul_of_nonneg_left (ha₀ b) (StdSimplex.weights_nonneg _)
    · simp [Ne.symm h]
  have hcont : Continuous fun P : Ω → StdSimplex ℝ A => G.expectedSenderPayoff μ P id := by
    simp only [expectedSenderPayoff, iConvexComb_eq_sum μ, Finsupp.sum, smul_eq_mul,
      iConvexComb_eq_univ_sum]
    exact continuous_finsetSum _ fun ω _ => continuous_const.mul
      (continuous_finsetSum _ fun a _ => (hw ω a).mul continuous_const)
  obtain ⟨P, hP, hmax⟩ := hK.isCompact.exists_isMaxOn hne hcont.continuousOn
  exact ⟨P, hP, fun Q hQ => hmax hQ⟩

/-- Some experiment gives the sender the concave envelope of their value at the prior. -/
private theorem exists_expectedSenderPayoff_eq_aux (μ : StdSimplex ℝ Ω) :
    ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
      G.expectedSenderPayoff μ P id = concaveEnvelope G.senderValue μ := by
  classical
  obtain ⟨P, hP, hmax⟩ := G.exists_isOptimalRule_forall_le μ
  refine ⟨P, hP, (G.expectedSenderPayoff_le hP).antisymm ?_⟩
  have : Nonempty {τ : StdSimplex ℝ (StdSimplex ℝ Ω) // τ.sConvexComb = μ} :=
    ⟨⟨.single μ, sConvexComb_single μ⟩⟩
  refine ciSup_le ?_
  rintro ⟨τ, rfl⟩
  obtain ⟨Q, hlaw, hQ⟩ := Experiment.exists_isPosterior_id τ
  obtain ⟨δ, hrule, hval⟩ := G.exists_isOptimalRule_eq_iConvexComb_senderValue hQ
  calc τ.iConvexComb G.senderValue = G.expectedSenderPayoff τ.sConvexComb Q δ := by
        rw [hval, hlaw]
        rfl
    _ = _ := (G.expectedSenderPayoff_postprocess _ Q δ).symm
    _ ≤ _ := hmax _ hrule.postprocess

/-- **Optimal persuasion on the prior support.** Some obedient experiment attains
the concave envelope and recommends at most as many actions as the number of
states of positive probability. The count includes all rows, even at null states.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Proposition 1, Corollary 2 and
online appendix §4, Proposition 4, for finite actions and a finitely supported prior. -/
theorem exists_expectedSenderPayoff_eq_small (μ : StdSimplex ℝ Ω) :
    ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
      G.expectedSenderPayoff μ P id = concaveEnvelope G.senderValue μ ∧
      {a | ∃ ω, (P ω).weights a ≠ 0}.ncard ≤ μ.weights.support.card := by
  obtain ⟨P, hP, hval⟩ := G.exists_expectedSenderPayoff_eq_aux μ
  obtain ⟨Q, hQ⟩ := (G.isReceiverBestResponse_deterministic_iff.mpr hP).exists_small_support
  have hr := G.isReceiverBestResponse_deterministic_iff.mp hQ.bestResponse
  have hle := hQ.sender_le
  rw [senderPolicyPayoff_deterministic, senderPolicyPayoff_deterministic, hval] at hle
  exact ⟨Q, hr, (G.expectedSenderPayoff_le hr).antisymm hle, hQ.ncard_le⟩

/-- An optimal posterior lottery needs at most the smaller of the size of the
prior support and the number of actions. Distinct actions may induce the same posterior.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), §I.B, Corollary 2
and online appendix §4, Proposition 4. -/
theorem exists_splitting_eq_concaveEnvelope (μ : StdSimplex ℝ Ω) :
    ∃ τ : StdSimplex ℝ (StdSimplex ℝ Ω), τ.sConvexComb = μ ∧
      τ.iConvexComb G.senderValue = concaveEnvelope G.senderValue μ ∧
      τ.weights.support.card ≤ min μ.weights.support.card (Nat.card A) := by
  classical
  obtain ⟨P, hP, hval, hc⟩ := G.exists_expectedSenderPayoff_eq_small μ
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ P
  let τ := μ.iConvexComb P
  refine ⟨τ.map q, hq.iConvexComb_eq, ?_, ?_⟩
  · rw [iConvexComb_map]
    have hr := G.isReceiverBestResponse_deterministic_iff.mpr hP
    exact ((hr.senderPolicyPayoff_eq_concaveEnvelope_iff hq).mp
      ((G.senderPolicyPayoff_deterministic μ P id).trans hval)).1
  · rw [show (τ.map q).weights.support = τ.weights.support.image q from
      Finsupp.support_mapDomain_of_nonneg τ.nonneg q]
    refine Finset.card_image_le.trans (le_min ?_ ?_)
    · have hsub : (τ.weights.support : Set A) ⊆ {a | ∃ ω, (P ω).weights a ≠ 0} := by
        intro a ha
        obtain ⟨ω, -, hω⟩ := mem_support_iConvexComb_iff.mp ha
        exact ⟨ω, Finsupp.mem_support_iff.mp hω⟩
      simpa only [Set.ncard_coe_finset] using (Set.ncard_le_ncard hsub).trans hc
    · let := Fintype.ofFinite A
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _

end Attainment

/-- **Optimal persuasion** with the original finite-state cardinality bound.
For arbitrary states use `exists_expectedSenderPayoff_eq_small`.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Proposition 1, Corollary 2 and
online appendix §4, Proposition 4, for finite actions. -/
theorem exists_expectedSenderPayoff_eq [Finite Ω] [Nonempty A] (μ : StdSimplex ℝ Ω) :
    ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
      G.expectedSenderPayoff μ P id = concaveEnvelope G.senderValue μ ∧
      {a | ∃ ω, (P ω).weights a ≠ 0}.ncard ≤ Nat.card Ω := by
  let := Fintype.ofFinite Ω
  obtain ⟨P, hP, hval, hc⟩ := G.exists_expectedSenderPayoff_eq_small μ
  exact ⟨P, hP, hval, hc.trans (by rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _)⟩

/-- The sender gains from some experiment if and only if the concave envelope of their value lies
above the value at the prior.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Corollary 2. -/
theorem exists_senderValue_lt_iff [Nonempty A] (μ : StdSimplex ℝ Ω) :
    (∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
      G.senderValue μ < G.expectedSenderPayoff μ P id) ↔
      G.senderValue μ < concaveEnvelope G.senderValue μ := by
  refine ⟨fun ⟨P, hP, h⟩ => h.trans_le (G.expectedSenderPayoff_le hP), fun h => ?_⟩
  obtain ⟨P, hP, hval, -⟩ := G.exists_expectedSenderPayoff_eq_small μ
  exact ⟨P, hP, hval ▸ h⟩

end SenderReceiverGame

end

/-! ### Compatibility with the original persuasion API

The constructor and eliminators can be exported directly. Field notation for a value whose
type is the abbreviation `PersuasionGame` needs a parameter with that type in this namespace.
-/

/-- The original name of the payoff environment for Bayesian persuasion. -/
public abbrev PersuasionGame (Ω A : Type*) := SenderReceiverGame Ω A

namespace PersuasionGame

@[expose] public section

open Convexity MathlibExtras

export SenderReceiverGame (mk rec recOn casesOn noConfusion noConfusionType)

namespace mk
export SenderReceiverGame.mk (inj injEq)
end mk

variable {Ω A S : Type*} (G : PersuasionGame Ω A)

/-- Original projection for the sender payoff. -/
@[simp]
abbrev senderPayoff (self : PersuasionGame Ω A) := SenderReceiverGame.senderPayoff self

/-- Original projection for the receiver payoff. -/
@[simp]
abbrev receiverPayoff (self : PersuasionGame Ω A) := SenderReceiverGame.receiverPayoff self

/-- Original name for a receiver best action. -/
abbrev IsBestResponse (μ : StdSimplex ℝ Ω) (a : A) := SenderReceiverGame.IsBestResponse G μ a

/-- Original name for optimality of a deterministic reply. -/
abbrev IsOptimalRule (μ : StdSimplex ℝ Ω) (P : Experiment Ω S) (δ : S → A) :=
  SenderReceiverGame.IsOptimalRule G μ P δ

/-- Deterministic sender payoff with the original unfolding equation for downstream rewrites. -/
noncomputable def expectedSenderPayoff (μ : StdSimplex ℝ Ω) (P : Experiment Ω S) (δ : S → A) : ℝ :=
  μ.iConvexComb fun ω => (P ω).iConvexComb fun s => G.senderPayoff ω (δ s)

/-- Original name for the optimistic payoff at a belief. -/
noncomputable abbrev senderValue (μ : StdSimplex ℝ Ω) := SenderReceiverGame.senderValue G μ

/-- Direct recommendations from a deterministic rule remain optimal. -/
theorem IsOptimalRule.postprocess {G : PersuasionGame Ω A} {μ : StdSimplex ℝ Ω}
    {P : Experiment Ω S} {δ : S → A} (hδ : G.IsOptimalRule μ P δ) :
    G.IsOptimalRule μ (P.postprocess (.deterministic δ)) id :=
  SenderReceiverGame.IsOptimalRule.postprocess hδ

/-- Direct recommendations preserve the sender payoff. -/
theorem expectedSenderPayoff_postprocess (μ : StdSimplex ℝ Ω) (P : Experiment Ω S) (δ : S → A) :
    G.expectedSenderPayoff μ (P.postprocess (.deterministic δ)) id =
      G.expectedSenderPayoff μ P δ :=
  SenderReceiverGame.expectedSenderPayoff_postprocess G μ P δ

variable [Finite A]

/-- A finite nonempty action space admits a best action. -/
theorem exists_isBestResponse [Nonempty A] (μ : StdSimplex ℝ Ω) : ∃ a, G.IsBestResponse μ a :=
  SenderReceiverGame.exists_isBestResponse G μ

/-- Any receiver best action gives at most the optimistic sender payoff. -/
theorem iConvexComb_le_senderValue {μ : StdSimplex ℝ Ω} {a : A} (ha : G.IsBestResponse μ a) :
    (μ.iConvexComb fun ω => G.senderPayoff ω a) ≤ G.senderValue μ :=
  SenderReceiverGame.iConvexComb_le_senderValue G ha

/-- Some receiver best action attains the optimistic sender payoff. -/
theorem exists_isBestResponse_eq_senderValue [Nonempty A] (μ : StdSimplex ℝ Ω) :
    ∃ a, G.IsBestResponse μ a ∧ (μ.iConvexComb fun ω => G.senderPayoff ω a) = G.senderValue μ :=
  SenderReceiverGame.exists_isBestResponse_eq_senderValue G μ

/-- A uniform upper bound for the sender's indirect payoff. -/
theorem bddAbove_range_senderValue [Finite Ω] [Nonempty A] :
    BddAbove (Set.range G.senderValue) :=
  SenderReceiverGame.bddAbove_range_senderValue G

/-- The concave envelope bounds every optimal reply. -/
theorem expectedSenderPayoff_le {μ : StdSimplex ℝ Ω} {P : Experiment Ω S} {δ : S → A}
    (hδ : G.IsOptimalRule μ P δ) :
    G.expectedSenderPayoff μ P δ ≤ concaveEnvelope G.senderValue μ :=
  SenderReceiverGame.expectedSenderPayoff_le G hδ

/-- An optimal experiment needs at most as many recommendations as states. -/
theorem exists_expectedSenderPayoff_eq [Finite Ω] [Nonempty A] (μ : StdSimplex ℝ Ω) :
    ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
      G.expectedSenderPayoff μ P id = concaveEnvelope G.senderValue μ ∧
      {a | ∃ ω, (P ω).weights a ≠ 0}.ncard ≤ Nat.card Ω :=
  SenderReceiverGame.exists_expectedSenderPayoff_eq G μ

/-- Strict benefit from persuasion is equivalent to strict gain by concavification. -/
theorem exists_senderValue_lt_iff [Nonempty A] (μ : StdSimplex ℝ Ω) :
    (∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
      G.senderValue μ < G.expectedSenderPayoff μ P id) ↔
      G.senderValue μ < concaveEnvelope G.senderValue μ :=
  SenderReceiverGame.exists_senderValue_lt_iff G μ

end

end PersuasionGame

end GameTheoryLib
