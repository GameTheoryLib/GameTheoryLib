module

public import GameTheoryLib.Information.Communication.StackelbergResponse

import GameTheoryLib.Information.Communication.PolicyTopology
import GameTheoryLib.MathlibExtras.SmallSupport
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Topology.Order.Compact

/-!
# Commitment on a fixed message alphabet

Both tie rules have a value, defined as a supremum of payoffs from announced
experiments. An equilibrium requires attainment. Optimistic commitment always
attains its value for finite nonempty actions and nonempty messages. With enough
messages the value for either rule is the concave envelope of its posterior value.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), Remark 9.2.4 and §18.1, with explicit receiver tie breaking.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω A M N : Type*} (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)

/-- Sender payoffs from announcing a policy on alphabet `M` when the receiver
uses the specified tie rule. The sender need not optimize yet. -/
@[expose]
def commitmentPayoffs (M : Type*) (rule : TieBreaking) : Set ℝ :=
  {v | ∃ (σ : Experiment Ω M) (ρ : Experiment M A),
    (G.policyGame μ M).IsStackelbergResponse rule σ ρ ∧ G.senderPolicyPayoff μ σ ρ = v}

/-- Supremum of the sender payoffs under the given tie rule. For finite nonempty
actions and nonempty messages the payoff set is nonempty and bounded above.
Under pessimism the sender can guarantee any strictly smaller payoff.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§4.4, equation (4.13), for the pessimistic rule with maximized payoffs. -/
@[expose]
noncomputable def commitmentValue (M : Type*) (rule : TieBreaking) : ℝ :=
  sSup (G.commitmentPayoffs μ M rule)

variable [Finite A] {μ} {rule : TieBreaking} {v : ℝ}
  {σ : Experiment Ω M} {ρ : Experiment M A}

/-- The posterior envelope bounds every feasible commitment payoff under its
own tie rule, even when the alphabet is too small to attain the envelope. -/
theorem le_concaveEnvelope_of_mem_commitmentPayoffs (hv : v ∈ G.commitmentPayoffs μ M rule) :
    v ≤ concaveEnvelope (G.senderValueFor rule) μ := by
  obtain ⟨σ, ρ, h, rfl⟩ := hv
  have : Nonempty A := (μ.iConvexComb (σ.postprocess ρ)).nonempty
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  rw [((G.isStackelbergResponse_policyGame_iff rule hq).mp h).2]
  refine iConvexComb_le_concaveEnvelope_of_support ?_ hq.iConvexComb_eq
  obtain ⟨C, hC⟩ := G.bddAbove_senderValue_of_support μ.weights.support
  refine ⟨C, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact (G.senderValueFor_le_senderValue rule r).trans (hC ⟨r, hr, rfl⟩)

/-- The policy payoff set is bounded above, even on an infinite alphabet. -/
theorem bddAbove_commitmentPayoffs (μ : StdSimplex ℝ Ω) (M : Type*) (rule : TieBreaking) :
    BddAbove (G.commitmentPayoffs μ M rule) :=
  ⟨_, fun _ hv => G.le_concaveEnvelope_of_mem_commitmentPayoffs hv⟩

/-- Each selected response gives at most the commitment value. -/
theorem senderPolicyPayoff_le_commitmentValue
    (h : (G.policyGame μ M).IsStackelbergResponse rule σ ρ) :
    G.senderPolicyPayoff μ σ ρ ≤ G.commitmentValue μ M rule :=
  le_csSup (G.bddAbove_commitmentPayoffs μ M rule) ⟨σ, ρ, h, rfl⟩

/-- If the sender is indifferent across all receiver best actions at each reached
posterior, the given reply satisfies either rule. Off-path replies can differ.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
Proposition 3.16, weakening uniqueness to equality of reached sender payoffs. -/
theorem IsReceiverBestResponse.le_commitmentValue_of_indifferent {G : SenderReceiverGame Ω A}
    (h : G.IsReceiverBestResponse μ σ ρ) {q : M → StdSimplex ℝ Ω}
    (hq : Experiment.IsPosterior μ σ q)
    (ht : ∀ m ∈ (μ.iConvexComb σ).weights.support, ∀ a b,
      G.IsBestResponse (q m) a → G.IsBestResponse (q m) b →
      ((q m).iConvexComb fun ω => G.senderPayoff ω a) =
        (q m).iConvexComb fun ω => G.senderPayoff ω b) (rule : TieBreaking) :
    G.senderPolicyPayoff μ σ ρ ≤ G.commitmentValue μ M rule := by
  have : Nonempty A := (μ.iConvexComb (σ.postprocess ρ)).nonempty
  refine G.senderPolicyPayoff_le_commitmentValue ((h.isStackelbergResponse_iff rule hq).mpr ?_)
  intro m hm a ha
  obtain ⟨b, hb, he⟩ := G.exists_isBestResponse_eq_senderValueFor rule (q m)
  exact (ht m hm a b ((G.isReceiverBestResponse_iff_of_isPosterior hq).mp h m hm a ha) hb).trans he

variable [Nonempty A]

/-- Feasible payoffs are exactly the averages of selected posterior values over
Bayes-plausible splittings labeled by the available messages.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, Remark 18.1.1, with finitely supported laws and either tie rule. -/
theorem mem_commitmentPayoffs_iff :
    v ∈ G.commitmentPayoffs μ M rule ↔
      ∃ (τ : StdSimplex ℝ M) (q : M → StdSimplex ℝ Ω), τ.iConvexComb q = μ ∧
        (τ.iConvexComb fun m => G.senderValueFor rule (q m)) = v := by
  constructor
  · rintro ⟨σ, ρ, h, rfl⟩
    obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
    exact ⟨_, q, hq.iConvexComb_eq, ((G.isStackelbergResponse_policyGame_iff rule hq).mp h).2.symm⟩
  · rintro ⟨τ, q, ht, rfl⟩
    obtain ⟨σ, he, hq⟩ := Experiment.exists_isPosterior_of_iConvexComb_eq ht
    obtain ⟨δ, hd⟩ := G.exists_isStackelbergResponse_policyGame μ rule σ
    refine ⟨σ, _, hd, ?_⟩
    rw [((G.isStackelbergResponse_policyGame_iff rule hq).mp hd).2, he]

/-- Implement a splitting whenever its positive-weight labels fit the alphabet.
Zero-weight labels require no messages. -/
theorem mem_commitmentPayoffs_of_embedding {τ : StdSimplex ℝ N} {q : N → StdSimplex ℝ Ω}
    (ht : τ.iConvexComb q = μ) (e : τ.weights.support ↪ M) (rule : TieBreaking) :
    (τ.iConvexComb fun i => G.senderValueFor rule (q i)) ∈ G.commitmentPayoffs μ M rule := by
  obtain ⟨r, g, hg, -⟩ := exists_map_eq_of_support_embedding τ e
  refine G.mem_commitmentPayoffs_iff.mpr ⟨r, q ∘ g, ?_, ?_⟩
  · rw [← hg, iConvexComb_map] at ht
    exact ht
  · simp only [← hg, iConvexComb_map, Function.comp_apply]

omit [Nonempty A] in
/-- Enlarging the alphabet preserves feasible payoffs under either rule. -/
theorem commitmentPayoffs_mono (μ : StdSimplex ℝ Ω) (rule : TieBreaking) (e : M ↪ N) :
    G.commitmentPayoffs μ M rule ⊆ G.commitmentPayoffs μ N rule := by
  intro v hv
  have : Nonempty A := by
    obtain ⟨σ, ρ, -⟩ := hv
    exact (μ.iConvexComb (σ.postprocess ρ)).nonempty
  obtain ⟨τ, q, ht, rfl⟩ := G.mem_commitmentPayoffs_iff.mp hv
  exact G.mem_commitmentPayoffs_of_embedding ht
    ⟨fun i => e i.val, fun _ _ h => Subtype.ext (e.injective h)⟩ rule

/-- A constant report gives the value at the prior under the same tie rule. -/
theorem senderValueFor_mem_commitmentPayoffs (μ : StdSimplex ℝ Ω) (M : Type*) [Nonempty M]
    (rule : TieBreaking) : G.senderValueFor rule μ ∈ G.commitmentPayoffs μ M rule := by
  let m := Classical.arbitrary M
  exact G.mem_commitmentPayoffs_iff.mpr ⟨.single m, fun _ => μ,
    iConvexComb_const _ _, iConvexComb_const _ _⟩

/-- Both tie rules admit a response payoff on every nonempty alphabet. -/
theorem commitmentPayoffs_nonempty (μ : StdSimplex ℝ Ω) (M : Type*) [Nonempty M]
    (rule : TieBreaking) : (G.commitmentPayoffs μ M rule).Nonempty :=
  ⟨_, G.senderValueFor_mem_commitmentPayoffs μ M rule⟩

/-- More messages can only help the sender. -/
theorem commitmentValue_mono (μ : StdSimplex ℝ Ω) (rule : TieBreaking) [Nonempty M] (e : M ↪ N) :
    G.commitmentValue μ M rule ≤ G.commitmentValue μ N rule :=
  csSup_le_csSup (G.bddAbove_commitmentPayoffs μ N rule) (G.commitmentPayoffs_nonempty μ M rule)
    (G.commitmentPayoffs_mono μ rule e)

/-- With just one signal, announcing an experiment cannot change the prior value. -/
theorem commitmentValue_of_subsingleton (μ : StdSimplex ℝ Ω) (M : Type*) [Nonempty M]
    [Subsingleton M] (rule : TieBreaking) :
    G.commitmentValue μ M rule = G.senderValueFor rule μ := by
  refine IsGreatest.csSup_eq ⟨G.senderValueFor_mem_commitmentPayoffs μ M rule, ?_⟩
  intro v hv
  obtain ⟨τ, q, ht, rfl⟩ := G.mem_commitmentPayoffs_iff.mp hv
  let m := Classical.arbitrary M
  have he : τ = .single m := eq_single_iff_forall_mem_support.mpr fun _ _ => Subsingleton.elim _ _
  rw [he, iConvexComb_single] at ht ⊢
  exact le_of_eq (congrArg _ ht)

/-- Any labeled splitting can be matched or improved with at most the smaller
of the number of actions and the size of the prior support. First recommend the
sampled action, then reweight its posteriors under the chosen tie rule. -/
theorem exists_ge_mem_commitmentPayoffs {τ : StdSimplex ℝ N} {q : N → StdSimplex ℝ Ω}
    (ht : τ.iConvexComb q = μ) (e : Fin (min μ.weights.support.card (Nat.card A)) ↪ M)
    (rule : TieBreaking) :
    ∃ v ∈ G.commitmentPayoffs μ M rule,
      (τ.iConvexComb fun i => G.senderValueFor rule (q i)) ≤ v := by
  obtain ⟨σ, ρ, hr, hv⟩ := (G.mem_commitmentPayoffs_iff (M := N)).mpr ⟨τ, q, ht, rfl⟩
  obtain ⟨r, hr'⟩ := Experiment.exists_isPosterior μ (σ.postprocess ρ)
  have he := ((G.isStackelbergResponse_policyGame_iff rule hr').mp
    (isStackelbergResponse_postprocess hr)).2
  rw [senderPolicyPayoff_deterministic, expectedSenderPayoff_postprocess_id, hv] at he
  obtain ⟨p, hp, hle⟩ := exists_isSupportReduction (μ.iConvexComb (σ.postprocess ρ)) r
    fun a => G.senderValueFor rule (r a)
  have hc : p.weights.support.card ≤ min μ.weights.support.card (Nat.card A) := by
    refine le_min ?_ ?_
    · simpa only [hr'.iConvexComb_eq, Nat.add_zero] using hp.card_le
    · let := Fintype.ofFinite A
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
  obtain ⟨i⟩ : Nonempty (p.weights.support ↪ Fin (min μ.weights.support.card (Nat.card A))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  exact ⟨_, G.mem_commitmentPayoffs_of_embedding (hp.iConvexComb_eq.trans hr'.iConvexComb_eq)
    (i.trans e) rule, he.trans_le hle⟩

/-- With enough messages the concave envelope is the least upper bound for
either rule. This statement does not assert that a maximizing policy exists. -/
theorem isLUB_commitmentPayoffs (e : Fin (min μ.weights.support.card (Nat.card A)) ↪ M)
    (rule : TieBreaking) :
    IsLUB (G.commitmentPayoffs μ M rule) (concaveEnvelope (G.senderValueFor rule) μ) := by
  refine ⟨fun _ hv => G.le_concaveEnvelope_of_mem_commitmentPayoffs hv, ?_⟩
  intro b hb
  have : Nonempty {τ : StdSimplex ℝ (StdSimplex ℝ Ω) // τ.sConvexComb = μ} :=
    ⟨⟨.single μ, sConvexComb_single μ⟩⟩
  refine ciSup_le ?_
  rintro ⟨τ, ht⟩
  obtain ⟨v, hv, hle⟩ := G.exists_ge_mem_commitmentPayoffs ((iConvexComb_id τ).trans ht) e rule
  exact hle.trans (hb hv)

/-- On a sufficiently large alphabet the value equals unrestricted persuasion,
including the pessimistic supremum when it is unattained. -/
theorem commitmentValue_eq_concaveEnvelope
    (e : Fin (min μ.weights.support.card (Nat.card A)) ↪ M) (rule : TieBreaking) :
    G.commitmentValue μ M rule = concaveEnvelope (G.senderValueFor rule) μ := by
  have h := G.isLUB_commitmentPayoffs e rule
  exact h.csSup_eq h.nonempty

/-- A target is strictly below the pessimistic value iff a single experiment
guarantees strictly more against every randomized best reply.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§4.4, Definition 4.7 and Property 4.2, with maximized payoffs. -/
theorem lt_pessimistic_commitmentValue_iff [Nonempty M] :
    v < G.commitmentValue μ M .pessimistic ↔
      ∃ σ : Experiment Ω M, ∀ ρ, G.IsReceiverBestResponse μ σ ρ →
        v < G.senderPolicyPayoff μ σ ρ := by
  rw [commitmentValue, lt_csSup_iff (G.bddAbove_commitmentPayoffs μ M .pessimistic)
    (G.commitmentPayoffs_nonempty μ M .pessimistic)]
  constructor
  · rintro ⟨_, ⟨σ, ρ, h, rfl⟩, hv⟩
    exact ⟨σ, fun κ hk => hv.trans_le (h.2 κ hk)⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨δ, hd⟩ := G.exists_isStackelbergResponse_policyGame μ .pessimistic σ
    exact ⟨_, ⟨σ, _, hd, rfl⟩, hσ _ hd.1⟩

omit [Nonempty A] in
/-- The equilibrium predicate for either rule is exactly a selected response
attaining the corresponding supremum. -/
theorem isStackelbergEquilibrium_policyGame_iff :
    (G.policyGame μ M).IsStackelbergEquilibrium rule σ ρ ↔
      (G.policyGame μ M).IsStackelbergResponse rule σ ρ ∧
        G.senderPolicyPayoff μ σ ρ = G.commitmentValue μ M rule := by
  constructor
  · intro h
    refine ⟨h.1, (G.senderPolicyPayoff_le_commitmentValue h.1).antisymm ?_⟩
    refine csSup_le ⟨_, σ, ρ, h.1, rfl⟩ ?_
    rintro _ ⟨σ', ρ', h', rfl⟩
    exact h.payoff_le h'
  · rintro ⟨hr, he⟩
    have : Nonempty A := (μ.iConvexComb (σ.postprocess ρ)).nonempty
    refine ⟨hr, fun σ' => ?_⟩
    obtain ⟨δ, hd⟩ := G.exists_isStackelbergResponse_policyGame μ rule σ'
    exact ⟨_, hd, (G.senderPolicyPayoff_le_commitmentValue hd).trans_eq he.symm⟩

omit [Nonempty A] in
/-- Existence of a Stackelberg equilibrium is equivalent to attainment of
the value under the given rule. -/
theorem exists_isStackelbergEquilibrium_policyGame_iff (μ : StdSimplex ℝ Ω) (M : Type*)
    (rule : TieBreaking) :
    (∃ σ ρ, (G.policyGame μ M).IsStackelbergEquilibrium rule σ ρ) ↔
      G.commitmentValue μ M rule ∈ G.commitmentPayoffs μ M rule := by
  simp only [isStackelbergEquilibrium_policyGame_iff]
  rfl

omit [Nonempty A] in
/-- Any receiver best reply is bounded by the optimistic commitment value
on the very same alphabet. With an optimistic equilibrium in hand,
`IsReceiverBestResponse.le_of_isStackelbergEquilibrium` allows arbitrary actions. -/
theorem IsReceiverBestResponse.le_optimistic_commitmentValue {G : SenderReceiverGame Ω A}
    (h : G.IsReceiverBestResponse μ σ ρ) :
    G.senderPolicyPayoff μ σ ρ ≤ G.commitmentValue μ M .optimistic := by
  have : Nonempty A := (μ.iConvexComb (σ.postprocess ρ)).nonempty
  obtain ⟨δ, hd⟩ := G.exists_isStackelbergResponse_policyGame μ .optimistic σ
  exact le_trans (hd.2 ρ h) (G.senderPolicyPayoff_le_commitmentValue hd)

omit [Nonempty A] in
/-- At the optimistic value any best reply already resolves all reached ties
in the sender's favor. -/
theorem isStackelbergEquilibrium_optimistic_iff :
    (G.policyGame μ M).IsStackelbergEquilibrium .optimistic σ ρ ↔
      G.IsReceiverBestResponse μ σ ρ ∧
        G.senderPolicyPayoff μ σ ρ = G.commitmentValue μ M .optimistic := by
  rw [G.isStackelbergEquilibrium_policyGame_iff]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hr, he⟩ => ⟨⟨hr, ?_⟩, he⟩⟩
  intro κ hκ
  change G.IsReceiverBestResponse μ σ κ at hκ
  exact hκ.le_optimistic_commitmentValue.trans_eq he.symm

omit [Nonempty A] in
/-- On a sufficiently large alphabet the optimistic policy equilibria are
exactly the best-response pairs attaining the persuasion envelope. -/
theorem isStackelbergEquilibrium_iff_eq_concaveEnvelope
    (e : Fin (min μ.weights.support.card (Nat.card A)) ↪ M) :
    (G.policyGame μ M).IsStackelbergEquilibrium .optimistic σ ρ ↔
      G.IsReceiverBestResponse μ σ ρ ∧
        G.senderPolicyPayoff μ σ ρ = concaveEnvelope G.senderValue μ := by
  have : Nonempty A := (μ.iConvexComb (σ.postprocess ρ)).nonempty
  rw [G.isStackelbergEquilibrium_optimistic_iff, G.commitmentValue_eq_concaveEnvelope e,
    senderValueFor_optimistic]

/-- A pessimistic equilibrium exists exactly when some policy guarantees
the full supremum against every best reply. Strictly smaller guarantees
alone do not suffice. -/
theorem exists_isStackelbergEquilibrium_pessimistic_iff (μ : StdSimplex ℝ Ω) (M : Type*) :
    (∃ σ ρ, (G.policyGame μ M).IsStackelbergEquilibrium .pessimistic σ ρ) ↔
      ∃ σ : Experiment Ω M, ∀ ρ, G.IsReceiverBestResponse μ σ ρ →
        G.commitmentValue μ M .pessimistic ≤ G.senderPolicyPayoff μ σ ρ := by
  rw [G.exists_isStackelbergEquilibrium_policyGame_iff]
  constructor
  · rintro ⟨σ, ρ, h, he⟩
    exact ⟨σ, fun κ hk => he.symm.trans_le (h.2 κ hk)⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨δ, hd⟩ := G.exists_isStackelbergResponse_policyGame μ .pessimistic σ
    exact ⟨σ, _, hd, (G.senderPolicyPayoff_le_commitmentValue hd).antisymm (hσ _ hd.1)⟩

variable (μ) (M : Type*) [Nonempty M]

/-- Favorable selection gives at least the guaranteed payoff. This comparison
does not require a pessimistic equilibrium. -/
theorem pessimistic_commitmentValue_le_optimistic :
    G.commitmentValue μ M .pessimistic ≤ G.commitmentValue μ M .optimistic := by
  refine csSup_le (G.commitmentPayoffs_nonempty μ M .pessimistic) ?_
  rintro _ ⟨σ, ρ, h, rfl⟩
  exact (show G.IsReceiverBestResponse μ σ ρ from h.1).le_optimistic_commitmentValue

private theorem optimistic_commitmentValue_mem_of_finite [Finite M] :
    G.commitmentValue μ M .optimistic ∈ G.commitmentPayoffs μ M .optimistic := by
  obtain ⟨_, σ₀, ρ₀, hr, -⟩ := G.commitmentPayoffs_nonempty μ M .optimistic
  obtain ⟨⟨σ, ρ⟩, h, hmax⟩ := (G.isCompact_setOf_isReceiverBestResponse μ M).exists_isMaxOn
    ⟨(σ₀, ρ₀), hr.1⟩ (G.continuous_senderPolicyPayoff μ M).continuousOn
  have hb : G.IsReceiverBestResponse μ σ ρ := h
  have he : G.senderPolicyPayoff μ σ ρ = G.commitmentValue μ M .optimistic := by
    refine hb.le_optimistic_commitmentValue.antisymm
      (csSup_le (G.commitmentPayoffs_nonempty μ M .optimistic) ?_)
    rintro _ ⟨σ', ρ', h', rfl⟩
    exact isMaxOn_iff.mp hmax (σ', ρ') h'.1
  exact (G.exists_isStackelbergEquilibrium_policyGame_iff μ M .optimistic).mp
    ⟨σ, ρ, G.isStackelbergEquilibrium_optimistic_iff.mpr ⟨hb, he⟩⟩

/-- **Optimistic attainment on every nonempty alphabet.** For finite alphabets
maximize on the compact best-response graph. Infinite alphabets can implement
the optimal posterior lottery from unrestricted persuasion. -/
theorem optimistic_commitmentValue_mem :
    G.commitmentValue μ M .optimistic ∈ G.commitmentPayoffs μ M .optimistic := by
  cases finite_or_infinite M
  · exact G.optimistic_commitmentValue_mem_of_finite μ M
  · let e := (Fin.valEmbedding (n := min μ.weights.support.card (Nat.card A))).trans
      (Infinite.natEmbedding M)
    obtain ⟨τ, ht, hv, hc⟩ := G.exists_splitting_eq_concaveEnvelope μ
    obtain ⟨i⟩ : Nonempty (τ.weights.support ↪ Fin (min μ.weights.support.card (Nat.card A))) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hc)
    rw [G.commitmentValue_eq_concaveEnvelope e, senderValueFor_optimistic, ← hv]
    exact G.mem_commitmentPayoffs_of_embedding ((iConvexComb_id τ).trans ht) (i.trans e) .optimistic

/-- The policy game admits an optimistic Stackelberg equilibrium with a
deterministic receiver on every nonempty message alphabet. -/
theorem exists_isStackelbergEquilibrium_optimistic :
    ∃ σ δ, (G.policyGame μ M).IsStackelbergEquilibrium .optimistic σ (.deterministic δ) := by
  obtain ⟨σ, ρ, h, he⟩ := G.optimistic_commitmentValue_mem μ M
  obtain ⟨δ, hd⟩ := G.exists_isStackelbergResponse_policyGame μ .optimistic σ
  exact ⟨σ, δ, G.isStackelbergEquilibrium_policyGame_iff.mpr
    ⟨hd, (hd.payoff_le h).antisymm (h.payoff_le hd) |>.trans he⟩⟩

/-- A target weakly below the optimistic value is feasible with some best
reply to a commitment on this alphabet. -/
theorem le_optimistic_commitmentValue_iff :
    v ≤ G.commitmentValue μ M .optimistic ↔
      ∃ (σ : Experiment Ω M) (ρ : Experiment M A), G.IsReceiverBestResponse μ σ ρ ∧
        v ≤ G.senderPolicyPayoff μ σ ρ := by
  obtain ⟨σ, ρ, h, he⟩ := G.optimistic_commitmentValue_mem μ M
  exact ⟨fun hv => ⟨σ, ρ, h.1, hv.trans_eq he.symm⟩,
    fun ⟨_, _, hr, hv⟩ => hv.trans hr.le_optimistic_commitmentValue⟩

end

end GameTheoryLib.SenderReceiverGame
