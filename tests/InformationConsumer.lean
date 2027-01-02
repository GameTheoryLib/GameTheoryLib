import GameTheoryLib.Information
import GameTheoryLib.Dynamic.Observation
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Tactic.NormNum

open GameTheoryLib

section Communication

open Convexity Experiment MathlibExtras SenderReceiverGame

variable {Ω A S M : Type*} (G : SenderReceiverGame Ω A)
  (μ : StdSimplex ℝ Ω)

-- A splitting preserves the labels even if two of them name the same belief.
example (τ : StdSimplex ℝ ℕ) :
    ∃ P : Experiment Ω ℕ, μ.iConvexComb P = τ ∧ IsPosterior μ P (fun _ => μ) :=
  exists_isPosterior_of_iConvexComb_eq (iConvexComb_const τ μ)

example (τ : StdSimplex ℝ (StdSimplex ℝ ℕ)) :
    ∃ P : Experiment ℕ (StdSimplex ℝ ℕ),
      τ.sConvexComb.iConvexComb P = τ ∧ IsPosterior τ.sConvexComb P id :=
  exists_isPosterior_id τ

-- A posterior for one channel is a channel with the original conditional laws in reverse.
example {P : Experiment Ω M} {q : M → StdSimplex ℝ Ω} (h : IsPosterior μ P q) :
    IsPosterior (μ.iConvexComb P) q P := h.reverse

-- The posterior beliefs average to the prior, for infinitely many signals too.
example (P : Experiment Ω S) : ∃ q : S → StdSimplex ℝ Ω, (μ.iConvexComb P).iConvexComb q = μ := by
  obtain ⟨q, hq⟩ := exists_isPosterior μ P
  exact ⟨q, hq.iConvexComb_eq⟩

variable {σ : Experiment Ω M} {ρ : Experiment M A} {q : M → StdSimplex ℝ Ω}

-- A common joint mass gives both conditionals even at zero-probability events.
example (hq : IsPosterior μ σ q) (ω : Ω) (m : M) (a : A) :
    (outcomeLaw μ σ ρ).weights (ω, m, a) =
      (μ.iConvexComb σ).weights m * (q m).weights ω * (ρ m).weights a := by
  rw [weights_outcomeLaw, hq.weights_mul_weights, mul_assoc]

example (hq : IsPosterior μ σ q) {ω : Ω} {m : M} (hω : ω ∈ μ.weights.support)
    (hm : m ∈ (σ ω).weights.support) : ω ∈ (q m).weights.support :=
  (hq.mem_support_iff.mpr ⟨hω, hm⟩).2

example {q' : M → StdSimplex ℝ Ω} (hq : IsPosterior μ σ q) (hq' : IsPosterior μ σ q')
    {m : M} (hm : m ∈ (μ.iConvexComb σ).weights.support) : q m = q' m :=
  hq.eq_of_mem_support hq' hm

example (hq : IsPosterior μ σ q) {σ' : Experiment Ω M} {q' : M → StdSimplex ℝ Ω}
    (hs : ∀ ω ∈ μ.weights.support, σ' ω = σ ω)
    (hb : ∀ m ∈ (μ.iConvexComb σ).weights.support, q' m = q m) :
    IsPosterior μ σ' q' :=
  hq.congr hs hb

example (hq : IsPosterior μ σ q) :
    G.receiverPolicyPayoff μ σ ρ = (μ.iConvexComb σ).iConvexComb fun m =>
      (ρ m).iConvexComb fun a => (q m).iConvexComb fun ω => G.receiverPayoff ω a :=
  G.receiverPolicyPayoff_eq_of_isPosterior hq ρ

example (hq : IsPosterior μ σ q) (h : G.IsReceiverBestResponse μ σ ρ)
    {m : M} (hm : m ∈ (μ.iConvexComb σ).weights.support)
    {a : A} (ha : a ∈ (ρ m).weights.support) : G.IsBestResponse (q m) a :=
  (G.isReceiverBestResponse_iff_of_isPosterior hq).mp h m hm a ha

example (hq : IsPosterior μ σ q) {δ : M → A}
    (h : ∀ m ∈ (μ.iConvexComb σ).weights.support, G.IsBestResponse (q m) (δ m)) :
    G.IsReceiverBestResponse μ σ (.deterministic δ) :=
  G.isReceiverBestResponse_deterministic_iff.mpr ((G.isOptimalRule_iff_of_isPosterior hq).mpr h)

-- A policy can be checked directly against weighted pure deviations, with no choice of beliefs.
example (h : ∀ m, ∀ a ∈ (ρ m).weights.support, ∀ b,
    (μ.iConvexComb fun ω => (σ ω).weights m * G.receiverPayoff ω b) ≤
      μ.iConvexComb fun ω => (σ ω).weights m * G.receiverPayoff ω a) :
    G.IsOptimalRule μ (σ.postprocess ρ) id :=
  (G.isReceiverBestResponse_iff.mpr h).isOptimalRule

-- Strict comparisons on the entire alphabet rule out other randomized replies.
example {δ : M → A} (hδ : ∀ m a, a ≠ δ m →
    (μ.iConvexComb fun ω => (σ ω).weights m * G.receiverPayoff ω a) <
      μ.iConvexComb fun ω => (σ ω).weights m * G.receiverPayoff ω (δ m)) :
    ∃! ρ, G.IsReceiverBestResponse μ σ ρ :=
  ⟨.deterministic δ, (G.isReceiverBestResponse_iff_of_strict hδ).mpr rfl,
    fun _ h => (G.isReceiverBestResponse_iff_of_strict hδ).mp h⟩

-- At the only reached message the receiver can randomize between two tied best actions.
-- The other messages all prescribe a strictly worse action.
example (μ : StdSimplex ℝ ℕ) :
    let G : SenderReceiverGame ℕ (Fin 3) := ⟨fun _ a => a.val, fun _ a => if a = 2 then 0 else 1⟩
    let σ : Experiment ℕ ℕ := fun _ => .single 0
    let ρ : Experiment ℕ (Fin 3) := fun m =>
      if m = 0 then .duple 0 1 (s := 1/2) (t := 1/2) (by norm_num) (by norm_num)
        (by norm_num) else .single 2
    G.IsReceiverBestResponse μ σ ρ := by
  intro G σ ρ
  apply G.isReceiverBestResponse_iff.mpr
  intro m a ha b
  by_cases hm : m = 0
  · subst m
    have ha₂ : a ≠ 2 := by
      rintro rfl
      simp [ρ, StdSimplex.duple, Finsupp.mem_support_iff] at ha
    by_cases hb : b = 2 <;> simp [σ, G, ha₂, hb]
  · simp [σ, hm]

-- Payoff maximization and the loss convention of the experiments API.
example : G.senderPolicyPayoff μ σ ρ = -σ.avgRisk (fun ω a => -G.senderPayoff ω a) μ ρ :=
  G.senderPolicyPayoff_eq_neg_avgRisk μ σ ρ

example : G.receiverPolicyPayoff μ σ ρ = -σ.avgRisk (fun ω a => -G.receiverPayoff ω a) μ ρ :=
  G.receiverPolicyPayoff_eq_neg_avgRisk μ σ ρ

-- At a positive-prior state the sender is indifferent between all used messages.
example (hs : G.IsSenderBestResponse μ σ ρ) {ω : Ω} (hω : ω ∈ μ.weights.support)
    {m n : M} (hm : m ∈ (σ ω).weights.support) (hn : n ∈ (σ ω).weights.support) :
    (ρ m).iConvexComb (G.senderPayoff ω) = (ρ n).iConvexComb (G.senderPayoff ω) :=
  (hs.payoff_eq hω hm).trans (hs.payoff_eq hω hn).symm

example (h : G.IsCheapTalkEquilibrium μ σ ρ) {ω : Ω} (hω : ω ∈ μ.weights.support)
    {m : M} (hm : m ∈ (σ ω).weights.support) (n : M) :
    (ρ n).iConvexComb (G.senderPayoff ω) ≤ (ρ m).iConvexComb (G.senderPayoff ω) :=
  G.isSenderBestResponse_iff.mp h.1 ω hω m hm n

-- A type can imitate the whole lottery of another type, even a null type.
example (h : G.IsCheapTalkEquilibrium μ σ ρ) {ω : Ω} (hω : ω ∈ μ.weights.support) (ω' : Ω) :
    (σ.postprocess ρ ω').iConvexComb (G.senderPayoff ω) ≤
      (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω) :=
  G.isSenderBestResponse_iff_interim.mp h.1 ω hω (σ ω')

-- Type true would prefer to send true, but only type false occurs. At the unused
-- message true, the receiver plays a strictly dominated action.
example :
    let G : SenderReceiverGame Bool Bool :=
      ⟨fun ω a => if ω = a then 1 else 0, fun _ a => if a then 0 else 1⟩
    G.IsCheapTalkEquilibrium (.single false) (fun _ => .single false) (.deterministic id) := by
  intro G
  rw [G.isCheapTalkEquilibrium_iff]
  norm_num [G, Experiment.deterministic, Bool.forall_bool]

-- Any assigned beliefs at null messages are allowed in the posterior test.
example (hq : IsPosterior μ σ q)
    (hs : ∀ ω ∈ μ.weights.support, ∀ m ∈ (σ ω).weights.support, ∀ n,
      (ρ n).iConvexComb (G.senderPayoff ω) ≤ (ρ m).iConvexComb (G.senderPayoff ω))
    (hr : ∀ m ∈ (μ.iConvexComb σ).weights.support, ∀ a ∈ (ρ m).weights.support,
      G.IsBestResponse (q m) a) : G.IsCheapTalkEquilibrium μ σ ρ :=
  (G.isCheapTalkEquilibrium_iff_of_isPosterior hq).mpr ⟨hs, hr⟩

example {s : Ω → M} {r : M → A} :
    G.IsCheapTalkEquilibrium μ (.deterministic s) (.deterministic r) ↔
      (∀ ω ∈ μ.weights.support, ∀ n, G.senderPayoff ω (r n) ≤ G.senderPayoff ω (r (s ω))) ∧
      G.IsOptimalRule μ (.deterministic s) r := by
  rw [G.isCheapTalkEquilibrium_deterministic_iff]
  simp [Experiment.deterministic]

example (h : G.IsCheapTalkEquilibrium μ σ ρ)
    (hs : ∀ ω ∈ μ.weights.support, ∀ a ∈ (σ.postprocess ρ ω).weights.support, ∀ b,
      G.senderPayoff ω b ≤ G.senderPayoff ω a) :
    G.IsCheapTalkEquilibrium μ (σ.postprocess ρ) (.deterministic id) :=
  h.2.isCheapTalkEquilibrium_postprocess_iff.mpr hs

example (ν : StdSimplex ℝ M) (p : StdSimplex ℝ A)
    (h : G.IsCheapTalkEquilibrium μ (fun _ => ν) (fun _ => p)) :
    ∀ a ∈ p.weights.support, G.IsBestResponse μ a :=
  (G.isCheapTalkEquilibrium_const_iff μ ν p).mp h

-- Cheap talk with any nonempty message type has an equilibrium given finite nonempty actions.
example [Finite A] [Nonempty A] [Nonempty M] : ∃ (σ : Experiment Ω M) (ρ : Experiment M A),
    G.IsCheapTalkEquilibrium μ σ ρ :=
  G.exists_isCheapTalkEquilibrium μ

-- The joint law also evaluates objectives that depend directly on the message.
example (f : M → ℝ) :
    ((outcomeLaw μ σ ρ).iConvexComb fun t => f t.2.1) = (μ.iConvexComb σ).iConvexComb f := by
  simp only [iConvexComb_outcomeLaw, iConvexComb_const, iConvexComb_assoc]

example (ω : Ω) (m : M) (a : A) (hm : (σ ω).weights m = 0) :
    (outcomeLaw μ σ ρ).weights (ω, m, a) = 0 := by
  rw [weights_outcomeLaw, hm, zero_mul, mul_zero]

-- Every Nash payoff pair can be implemented with rational behavior everywhere.
example (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    ∃ (σ' : Experiment Ω M) (ρ' : Experiment M A) (q : M → StdSimplex ℝ Ω),
      G.IsWeakPerfectBayesianEquilibrium μ σ' ρ' q ∧
      (G.senderPolicyPayoff μ σ' ρ', G.receiverPolicyPayoff μ σ' ρ') =
      (G.senderPolicyPayoff μ σ ρ, G.receiverPolicyPayoff μ σ ρ) := by
  obtain ⟨σ', ρ', q, hp, he⟩ := h.exists_isWeakPerfectBayesianEquilibrium
  exact ⟨σ', ρ', q, hp, Prod.ext (G.senderPolicyPayoff_eq_of_outcomeLaw_eq he.symm)
    (G.receiverPolicyPayoff_eq_of_outcomeLaw_eq he.symm)⟩

-- Even at unused messages, copied beliefs can be kept on the prior's support.
example (h : G.IsCheapTalkEquilibrium μ σ ρ) (hq : IsPosterior μ σ q)
    (r : M → M) (hr : ∀ m, r m ∈ (μ.iConvexComb σ).weights.support)
    (hfix : ∀ m ∈ (μ.iConvexComb σ).weights.support, r m = m) :
    ∃ σ', G.IsWeakPerfectBayesianEquilibrium μ σ' (ρ ∘ r) (q ∘ r) ∧
      ∀ m, ((q ∘ r) m).weights.support ⊆ μ.weights.support := by
  obtain ⟨σ', hp, -⟩ := h.exists_isWeakPerfectBayesianEquilibrium_of_retraction hq r hr hfix
  exact ⟨σ', hp, fun m => hq.support_subset (hr m)⟩

example (h : G.IsCheapTalkEquilibrium μ σ ρ) (hμ : ∀ ω, ω ∈ μ.weights.support) :
    ∃ ρ' q, G.IsWeakPerfectBayesianEquilibrium μ σ ρ' q ∧
      ∀ m ∈ (μ.iConvexComb σ).weights.support, ρ m = ρ' m := by
  obtain ⟨ρ', q, hp, he⟩ := h.exists_isWeakPerfectBayesianEquilibrium_of_fullSupport hμ
  exact ⟨ρ', q, hp, (outcomeLaw_eq_iff.mp he).2⟩

-- With full support and a justification for each unused reply, both policies stay fixed.
example (h : G.IsCheapTalkEquilibrium μ σ ρ) (hμ : ∀ ω, ω ∈ μ.weights.support)
    (hr : ∀ m ∉ (μ.iConvexComb σ).weights.support, ∃ ν : StdSimplex ℝ Ω,
      ∀ a ∈ (ρ m).weights.support, G.IsBestResponse ν a) :
    ∃ q, G.IsWeakPerfectBayesianEquilibrium μ σ ρ q :=
  h.exists_isWeakPerfectBayesianEquilibrium_iff.mpr ⟨fun ω hω => (hω (hμ ω)).elim, hr⟩

example (π : StdSimplex ℝ (Ω × M × A)) (h : ∃ σ ρ,
    G.IsCheapTalkEquilibrium μ σ ρ ∧ outcomeLaw μ σ ρ = π) :
    ∃ σ ρ q, G.IsWeakPerfectBayesianEquilibrium μ σ ρ q ∧ outcomeLaw μ σ ρ = π :=
  (G.exists_isCheapTalkEquilibrium_outcomeLaw_iff μ π).mp h

example (h : G.IsWeakPerfectBayesianEquilibrium μ σ ρ q) :
    G.IsOptimalRule μ (σ.postprocess ρ) id :=
  h.isCheapTalkEquilibrium.isOptimalRule

example (h : G.IsWeakPerfectBayesianEquilibrium μ σ ρ q) :
    G.IsSequentiallyRational σ ρ q :=
  h.rational

example (hp : Experiment.IsPosterior μ σ q) (hr : G.IsSequentiallyRational σ ρ q) :
    G.IsWeakPerfectBayesianEquilibrium μ σ ρ q :=
  isWeakPerfectBayesianEquilibrium_iff.mpr ⟨hp, hr⟩

-- A posterior lottery implements its sender payoff on the original alphabet.
example {τ : StdSimplex ℝ M} (h : G.IsCheapTalkSplitting μ τ q ρ) :
    ∃ σ, G.IsCheapTalkEquilibrium μ σ ρ ∧ G.senderPolicyPayoff μ σ ρ =
      τ.iConvexComb fun m => (ρ m).iConvexComb fun a => (q m).iConvexComb fun ω =>
        G.senderPayoff ω a := by
  obtain ⟨σ, he, hq, hn⟩ := G.isCheapTalkSplitting_iff.mp h
  exact ⟨σ, hn, by rw [G.senderPolicyPayoff_eq_of_isPosterior hq, he]⟩

example (h : G.IsCheapTalkEquilibrium μ σ ρ) (hq : IsPosterior μ σ q)
    {τ : StdSimplex ℝ M} (hsub : τ.weights.support ⊆ (μ.iConvexComb σ).weights.support)
    (hb : τ.iConvexComb q = μ) : G.IsCheapTalkSplitting μ τ q ρ :=
  ((G.isCheapTalkEquilibrium_iff_isCheapTalkSplitting hq).mp h).reweight hsub hb

-- Comparing only reached labels is sufficient when unused replies are free.
example {τ : StdSimplex ℝ M} (hb : τ.iConvexComb q = μ)
    (hr : ∀ m ∈ τ.weights.support, ∀ a ∈ (ρ m).weights.support, G.IsBestResponse (q m) a)
    (hs : ∀ m ∈ τ.weights.support, ∀ ω ∈ (q m).weights.support, ∀ n ∈ τ.weights.support,
      (ρ n).iConvexComb (G.senderPayoff ω) ≤ (ρ m).iConvexComb (G.senderPayoff ω)) :
    ∃ ρ', G.IsCheapTalkSplitting μ τ q ρ' ∧ ∀ m ∈ τ.weights.support, ρ' m = ρ m :=
  (G.exists_isCheapTalkSplitting_iff hb hr).mpr hs

-- The same deterministic receiver works after reduction.
example {r : M → A} (h : G.IsCheapTalkEquilibrium μ σ (.deterministic r)) :
    ∃ σ', G.IsCheapTalkEquilibrium μ σ' (.deterministic r) ∧
      G.expectedReceiverPayoff μ σ r ≤ G.expectedReceiverPayoff μ σ' r := by
  obtain ⟨σ', h'⟩ := h.exists_small_support
  exact ⟨σ', h'.equilibrium, by simpa using h'.receiver_le⟩

example {σ' : Experiment Ω M} (h : G.IsCheapTalkReduction μ σ ρ σ')
    (hq : IsPosterior μ σ q) {ω : Ω} (hω : ω ∈ μ.weights.support) :
    IsPosterior μ σ' q ∧ (σ' ω).weights.support ⊆ (σ ω).weights.support :=
  ⟨h.isPosterior hq, h.support_subset_of_mem hω⟩

example {σ' : Experiment Ω M} (h : G.IsCheapTalkEquilibrium μ σ ρ)
    (h' : G.IsCheapTalkEquilibrium μ σ' ρ) {ω : Ω} (hω : ω ∈ μ.weights.support) :
    (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω) =
      (σ'.postprocess ρ ω).iConvexComb (G.senderPayoff ω) :=
  h.1.interim_payoff_eq h'.1 hω

-- Preserve the probability of one event in addition to the prior.
example (h : G.IsCheapTalkEquilibrium μ σ ρ) (s : Set M) :
    ∃ σ', G.IsCheapTalkReduction μ σ ρ σ' 1 ∧
      eventWeight (μ.iConvexComb σ') s = eventWeight (μ.iConvexComb σ) s := by
  obtain ⟨σ', h', he⟩ := h.exists_small_support_of_moments (k := 1)
    (fun _ => s.indicator fun _ => 1)
  exact ⟨σ', h', he 0⟩

example (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    ∃ σ', G.IsCheapTalkReduction μ σ ρ σ' 1 ∧
      (G.senderPolicyPayoff μ σ' ρ, G.receiverPolicyPayoff μ σ' ρ) =
        (G.senderPolicyPayoff μ σ ρ, G.receiverPolicyPayoff μ σ ρ) := by
  obtain ⟨σ', h', he⟩ := h.exists_small_support_eq
  exact ⟨σ', h', Prod.ext h'.senderPolicyPayoff_eq he⟩

example (h : G.IsCheapTalkEquilibrium μ σ ρ) {N : Type*}
    (e : (μ.iConvexComb σ).weights.support ↪ N) :
    (G.senderPolicyPayoff μ σ ρ, G.receiverPolicyPayoff μ σ ρ) ∈ G.cheapTalkPayoffs μ N := by
  obtain ⟨σ', g, h', he⟩ := h.exists_relabel e
  exact ⟨σ', ρ ∘ g, h', he⟩

example (n : ℕ) : G.cheapTalkPayoffs μ (Fin n) ⊆ G.cheapTalkPayoffs μ ℕ :=
  G.cheapTalkPayoffs_mono μ Fin.valEmbedding

example : G.cheapTalkPayoffs μ ℕ = G.cheapTalkPayoffs μ (Fin (μ.weights.support.card + 1)) :=
  G.cheapTalkPayoffs_eq_fin μ Fin.valEmbedding

example [Finite A] [Finite M] :
    IsCompact {p : Experiment Ω M × Experiment M A | G.IsCheapTalkEquilibrium μ p.1 p.2} :=
  G.isCompact_setOf_isCheapTalkEquilibrium μ M

example [Finite A] : IsClosed (G.cheapTalkPayoffs μ ℕ) :=
  (G.isCompact_cheapTalkPayoffs μ ℕ).isClosed

-- Each player separately attains a maximum, even with arbitrarily many messages.
example [Finite A] [Nonempty A] :
    ∃ p ∈ G.cheapTalkPayoffs μ ℕ, ∀ r ∈ G.cheapTalkPayoffs μ ℕ, r.1 ≤ p.1 := by
  obtain ⟨σ, ρ, h, hmax⟩ := G.exists_senderOptimal_isCheapTalkEquilibrium μ ℕ
  refine ⟨_, ⟨σ, ρ, h, rfl⟩, ?_⟩
  rintro _ ⟨σ', ρ', h', rfl⟩
  exact hmax σ' ρ' h'

example [Finite A] [Nonempty A] [Nonempty M] :
    ∃ p ∈ G.cheapTalkPayoffs μ M, ∀ r ∈ G.cheapTalkPayoffs μ M, r.2 ≤ p.2 := by
  obtain ⟨σ, ρ, h, hmax⟩ := G.exists_receiverOptimal_isCheapTalkEquilibrium μ M
  refine ⟨_, ⟨σ, ρ, h, rfl⟩, ?_⟩
  rintro _ ⟨σ', ρ', h', rfl⟩
  exact hmax σ' ρ' h'

-- The follower optimizes the same payoff as the receiver. Neither policy space needs to
-- be finite, and the sender and receiver may have different universe levels.
example (h : G.IsReceiverBestResponse μ σ ρ) :
    (G.policyGame μ M).IsFollowerBestResponse σ ρ := by
  simpa using h

example : (G.policyGame μ M).payoff₁ σ ρ + (G.policyGame μ M).payoff₂ σ ρ =
    G.senderPolicyPayoff μ σ ρ + G.receiverPolicyPayoff μ σ ρ := by
  simp

example (h : G.IsCheapTalkEquilibrium μ σ ρ) {σ' : Experiment Ω M} {ρ' : Experiment M A}
    (hs : (G.policyGame μ M).IsStackelbergEquilibrium .optimistic σ' ρ') :
    G.senderPolicyPayoff μ σ ρ ≤ G.senderPolicyPayoff μ σ' ρ' :=
  h.2.le_of_isStackelbergEquilibrium hs

example {Ω A : Type} (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)
    (σ : Experiment Ω M) (ρ : Experiment M A) (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    (G.policyGame μ M).toStrategicGame.IsNashEquilibrium ((G.policyGame μ M).profile σ ρ) :=
  (G.isNashEquilibrium_iff_isCheapTalkEquilibrium μ σ ρ).mpr h

-- A second best reply after the action is recommended can be simulated before pooling.
example (h : G.IsReceiverBestResponse μ σ ρ) {κ : Experiment A A}
    (hκ : G.IsReceiverBestResponse μ (σ.postprocess ρ) κ) :
    G.IsReceiverBestResponse μ σ (ρ.postprocess κ) :=
  h.postprocess hκ

-- No state, action or message enumeration is needed for compression.
example (h : G.IsReceiverBestResponse μ σ ρ) (hq : IsPosterior μ σ q) :
    ∃ P, G.IsReceiverBestResponse μ P ρ ∧ IsPosterior μ P q ∧
      G.senderPolicyPayoff μ σ ρ ≤ G.senderPolicyPayoff μ P ρ ∧
      {s | ∃ ω, (P ω).weights s ≠ 0}.ncard ≤ μ.weights.support.card := by
  obtain ⟨P, hp⟩ := h.exists_small_support
  exact ⟨P, hp.bestResponse, hp.isPosterior hq, hp.sender_le, hp.ncard_le⟩

example {P : Experiment Ω M} (h : G.IsPersuasionReduction μ σ ρ P) (ω : Ω) :
    (P ω).weights.support ⊆ (μ.iConvexComb σ).weights.support :=
  (h.row_subset ω).trans h.support_subset

example [Finite A] (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    G.senderPolicyPayoff μ σ ρ ≤ concaveEnvelope G.senderValue μ :=
  h.le_concaveEnvelope

example [Finite A] (h : G.IsReceiverBestResponse μ σ ρ)
    (hlt : G.senderValue μ < G.senderPolicyPayoff μ σ ρ) :
    2 ≤ (μ.iConvexComb (σ.postprocess ρ)).weights.support.card := by
  apply (G.isReceiverBestResponse_deterministic_iff.mpr h.isOptimalRule).two_le_card_of_senderValue_lt
  simpa only [senderPolicyPayoff_deterministic, expectedSenderPayoff_postprocess_id] using hlt

example [Finite A] (h : G.IsReceiverBestResponse μ σ ρ) (hq : IsPosterior μ σ q)
    (he : G.senderPolicyPayoff μ σ ρ = concaveEnvelope G.senderValue μ) :
    G.senderPolicyPayoff μ σ ρ = (μ.iConvexComb σ).iConvexComb fun s => G.senderValue (q s) :=
  (h.senderPolicyPayoff_eq_iConvexComb_senderValue_iff hq).mpr
    ((h.senderPolicyPayoff_eq_concaveEnvelope_iff hq).mp he).2

section Persuasion

variable [Finite A] [Nonempty A]

-- The optimal rule for a given experiment dominates every stochastic best reply.
example (hq : IsPosterior μ σ q) :
    ∃ δ, G.IsOptimalRule μ σ δ ∧ ∀ ρ, G.IsReceiverBestResponse μ σ ρ →
      G.senderPolicyPayoff μ σ ρ ≤ G.expectedSenderPayoff μ σ δ := by
  obtain ⟨δ, hd, he⟩ := G.exists_isOptimalRule_eq_iConvexComb_senderValue hq
  exact ⟨δ, hd, fun _ h => (h.le_iConvexComb_senderValue hq).trans_eq he.symm⟩

-- Every labeled splitting has a direct implementation at the same optimistic value.
example {τ : StdSimplex ℝ M} (hb : τ.iConvexComb q = μ) :
    ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
      ∀ r, IsPosterior μ P r →
        ((μ.iConvexComb P).iConvexComb fun a => G.senderValue (r a)) =
          τ.iConvexComb fun s => G.senderValue (q s) := by
  obtain ⟨σ, he, hq⟩ := exists_isPosterior_of_iConvexComb_eq hb
  obtain ⟨δ, hd, hv⟩ := G.exists_isOptimalRule_eq_iConvexComb_senderValue hq
  have hr := G.isReceiverBestResponse_deterministic_iff.mpr hd
  refine ⟨_, hr.isOptimalRule, fun _ hr' => ?_⟩
  rw [hr.iConvexComb_senderValue_postprocess_eq hq hr', he]
  exact (G.senderPolicyPayoff_deterministic μ σ δ).trans hv

example (hq : IsPosterior μ σ q) :
    (μ.iConvexComb σ).iConvexComb (fun s => G.senderValue (q s)) ≤
      concaveEnvelope G.senderValue μ :=
  G.iConvexComb_senderValue_le hq.iConvexComb_eq

example : G.senderValue μ ≤ concaveEnvelope G.senderValue μ :=
  G.senderValue_le_concaveEnvelope μ

example (p : StdSimplex ℝ (StdSimplex ℝ Ω)) :
    p.iConvexComb (concaveEnvelope G.senderValue) ≤ concaveEnvelope G.senderValue p.sConvexComb :=
  iConvexComb_concaveEnvelope_le_of_support p (G.bddAbove_senderValue_of_support _)

example : ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
    {a | ∃ ω, (P ω).weights a ≠ 0}.ncard ≤ μ.weights.support.card ∧
    ∀ (σ : Experiment Ω M) (ρ : Experiment M A), G.IsReceiverBestResponse μ σ ρ →
      G.senderPolicyPayoff μ σ ρ ≤ G.expectedSenderPayoff μ P id := by
  obtain ⟨P, hP, heq, hc⟩ := G.exists_expectedSenderPayoff_eq_small μ
  exact ⟨P, hP, hc, fun _ _ h => h.le_concaveEnvelope.trans_eq heq.symm⟩

example (h : G.senderValue μ < concaveEnvelope G.senderValue μ) :
    ∃ τ : StdSimplex ℝ (StdSimplex ℝ Ω), τ.sConvexComb = μ ∧
      G.senderValue μ < τ.iConvexComb G.senderValue ∧ τ.weights.support.card ≤ Nat.card A := by
  obtain ⟨τ, he, hv, hc⟩ := G.exists_splitting_eq_concaveEnvelope μ
  exact ⟨τ, he, h.trans_eq hv.symm, (le_min_iff.mp hc).2⟩

end Persuasion

variable [Finite Ω] [Finite A] [Nonempty A]

-- An experiment never hurts a sender who can choose it.
example : ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
    G.senderValue μ ≤ G.expectedSenderPayoff μ P id := by
  obtain ⟨P, hP, h, -⟩ := G.exists_expectedSenderPayoff_eq μ
  exact ⟨P, hP, h ▸ le_concaveEnvelope G.bddAbove_range_senderValue μ⟩

-- A linear function above the sender's value bounds their payoff under every experiment.
example {P : Experiment Ω S} {δ : S → A} (hδ : G.IsOptimalRule μ P δ) {a : Ω → ℝ}
    (ha : ∀ q, G.senderValue q ≤ q.iConvexComb a) :
    G.expectedSenderPayoff μ P δ ≤ μ.iConvexComb a :=
  (G.expectedSenderPayoff_le hδ).trans (concaveEnvelope_le_iConvexComb ha μ)

end Communication

section Sequential

open Convexity Experiment Filter Topology SenderReceiverGame

variable {Ω M A : Type*} {μ : StdSimplex ℝ Ω} {σ : Experiment Ω M}
  {ρ : Experiment M A} {q : M → StdSimplex ℝ Ω} {G : SenderReceiverGame Ω A}

-- Reconstruct Bayes' rule on path directly from the defining sequence.
example (h : IsConsistentAssessment μ σ ρ q) : IsPosterior μ σ q := by
  obtain ⟨S, _, b, hb, hS, _, hq⟩ := h
  exact isPosterior_of_tendsto (fun n => (hb n).2.2) hS hq

example (h : IsConsistentAssessment μ σ ρ q) (m : M) {ω : Ω} (hω : μ.weights ω = 0) :
    (q m).weights ω = 0 :=
  Finsupp.notMem_support_iff.mp fun hw =>
    Finsupp.mem_support_iff.mp (h.isConsistentPosterior.support_subset m hw) hω

-- With finite-support rows, completely mixed policies rule out infinite output types.
example (h : G.IsSequentialEquilibrium μ σ ρ q) : Finite M ∧ Finite A :=
  h.consistent.finite

example (h : σ.IsCompletelyMixed) (hq : IsPosterior μ σ q) (m : M) :
    (q m).weights.support = μ.weights.support := by
  apply Finset.Subset.antisymm ((hq.isConsistentPosterior h).support_subset m)
  intro ω hω
  exact (hq.mem_support_iff.mpr ⟨hω, Finsupp.mem_support_iff.mpr (h ω m).ne'⟩).2

-- A signal with asymptotic likelihood t in each possible state reveals nothing in the limit.
example {t : ℕ → ℝ} {S : ℕ → Experiment Ω M} {b : ℕ → M → StdSimplex ℝ Ω}
    (m : M) (hS : ∀ n, (S n).IsCompletelyMixed) (hb : ∀ n, IsPosterior μ (S n) (b n))
    (h : ∀ ω ∈ μ.weights.support,
      Tendsto (fun n => (S n ω).weights m / t n) atTop (𝓝 1)) :
    Tendsto (fun n => b n m) atTop (𝓝 μ) := by
  refine tendsto_posterior_of_tendsto_scaled_joint (t := t) one_ne_zero (Finset.Subset.refl _)
    hb (fun n => (hS n).mem_support μ m) fun ω hω => ?_
  simpa using (h ω hω).const_mul (μ.weights ω)

-- Two different boundary beliefs at unused messages must come from the same sequence.
example (p : StdSimplex ℝ ℕ) (h : ∀ x : Bool, x.toNat ∈ p.weights.support) :
    IsConsistentPosterior p (fun _ => .single (none : Option Bool))
      (fun m => m.elim p fun x => .single x.toNat) := by
  apply IsPosterior.isConsistentPosterior_of_support_subset
  · intro m f
    rw [iConvexComb_const, MathlibExtras.iConvexComb_const_mul]
    cases m <;> simp
  · rintro (_ | x)
    · exact Finset.Subset.refl _
    · simpa using h x

variable [Finite M] [Finite A]

example (h : IsPosterior μ σ q) : IsConsistentAssessment μ σ ρ q ↔
    ∀ m, (q m).weights.support ⊆ μ.weights.support :=
  isConsistentAssessment_iff.trans (and_iff_right h)

example (h : IsConsistentPosterior μ σ q) :
    ∃ R : ℕ → Experiment M A, (∀ n, (R n).IsCompletelyMixed) ∧ Tendsto R atTop (𝓝 ρ) := by
  obtain ⟨_, R, _, hR, _, hlim, _⟩ :=
    (isConsistentAssessment_iff_isConsistentPosterior (ρ := ρ)).mpr h
  exact ⟨R, fun n => (hR n).2.1, hlim⟩

example (ω : Ω) (h : IsConsistentPosterior (.single ω) σ q) (m : M) :
    q m = .single ω :=
  congrFun (isConsistentPosterior_single_iff.mp h) m

example (p : StdSimplex ℝ M) (hq : IsPosterior μ (fun _ => p) q)
    (hs : ∀ m, (q m).weights.support ⊆ μ.weights.support) :
    IsConsistentPosterior μ (fun _ => p) q :=
  isConsistentPosterior_iff.mpr ⟨hq, hs⟩

example (π : StdSimplex ℝ (Ω × M × A)) :
    (∃ σ ρ q, G.IsSequentialEquilibrium μ σ ρ q ∧ outcomeLaw μ σ ρ = π) ↔
      ∃ σ ρ q, G.IsWeakPerfectBayesianEquilibrium μ σ ρ q ∧ outcomeLaw μ σ ρ = π :=
  (G.exists_isSequentialEquilibrium_outcomeLaw_iff μ π).trans
    (G.exists_isCheapTalkEquilibrium_outcomeLaw_iff μ π)

example (h : G.IsWeakPerfectBayesianEquilibrium μ σ ρ q)
    (hμ : ∀ ω, ω ∈ μ.weights.support) : G.IsSequentialEquilibrium μ σ ρ q :=
  (isSequentialEquilibrium_iff_of_fullSupport hμ).mpr h

example (h : G.IsSequentialEquilibrium μ σ ρ q) :
    Experiment.IsPosterior μ σ q ∧ G.IsSequentiallyRational σ ρ q :=
  isWeakPerfectBayesianEquilibrium_iff.mp h.isWeakPerfectBayesianEquilibrium

-- A single supported belief must work for all actions used in an unused reply.
example (h : G.IsCheapTalkEquilibrium μ σ ρ) (hs : ∃ q, G.IsSequentialEquilibrium μ σ ρ q)
    {m : M} (hm : m ∉ (μ.iConvexComb σ).weights.support) :
    ∃ ν : StdSimplex ℝ Ω, ν.weights.support ⊆ μ.weights.support ∧
      ∀ a ∈ (ρ m).weights.support, G.IsBestResponse ν a :=
  (h.exists_isSequentialEquilibrium_iff.mp hs).2 m hm

example (h : G.IsCheapTalkEquilibrium μ σ ρ) (hq : IsPosterior μ σ q)
    (r : M → M) (hr : ∀ m, r m ∈ (μ.iConvexComb σ).weights.support)
    (hfix : ∀ m ∈ (μ.iConvexComb σ).weights.support, r m = m) :
    ∃ σ', G.IsSequentialEquilibrium μ σ' (ρ ∘ r) (q ∘ r) ∧
      G.receiverPolicyPayoff μ σ ρ = G.receiverPolicyPayoff μ σ' (ρ ∘ r) := by
  obtain ⟨σ', hp, he⟩ := h.exists_isSequentialEquilibrium_of_retraction hq r hr hfix
  exact ⟨σ', hp, G.receiverPolicyPayoff_eq_of_outcomeLaw_eq he⟩

example (h : G.IsCheapTalkEquilibrium μ σ ρ) (hμ : ∀ ω, ω ∈ μ.weights.support) :
    ∃ ρ' q, G.IsSequentialEquilibrium μ σ ρ' q ∧
      G.senderPolicyPayoff μ σ ρ = G.senderPolicyPayoff μ σ ρ' := by
  obtain ⟨ρ', q, hp, he⟩ := h.exists_isSequentialEquilibrium_of_fullSupport hμ
  exact ⟨ρ', q, hp, G.senderPolicyPayoff_eq_of_outcomeLaw_eq he⟩

variable (G μ) (M : Type*) [Finite M] [Nonempty M] [Nonempty A]

-- Sequential implementation attains the best sender payoff used in the commitment comparison.
example : ∃ (σ : Experiment Ω M) (ρ : Experiment M A) (q : M → StdSimplex ℝ Ω),
    G.IsSequentialEquilibrium μ σ ρ q ∧ G.senderPolicyPayoff μ σ ρ = G.senderCheapTalkValue μ M := by
  obtain ⟨σ, ρ, h, hv⟩ := G.exists_isCheapTalkEquilibrium_eq_senderCheapTalkValue μ M
  obtain ⟨σ', ρ', q, hp, he⟩ := h.exists_isSequentialEquilibrium
  exact ⟨σ', ρ', q, hp, (G.senderPolicyPayoff_eq_of_outcomeLaw_eq he).symm.trans hv⟩

-- A payoff pair maximizing combined welfare has a sequential implementation.
example : ∃ p ∈ G.cheapTalkPayoffs μ M, ∀ r ∈ G.cheapTalkPayoffs μ M, r.1 + r.2 ≤ p.1 + p.2 := by
  obtain ⟨σ, ρ, q, h, hm⟩ :=
    G.exists_isSequentialEquilibrium_isMaxOn μ M (continuous_fst.add continuous_snd).continuousOn
  exact ⟨_, (G.mem_cheapTalkPayoffs_iff_exists_isSequentialEquilibrium μ).mpr
    ⟨σ, ρ, q, h, rfl⟩, fun _ hr => hm hr⟩

example : ∃ (σ : Experiment Ω M) (ρ : Experiment M A) (q : M → StdSimplex ℝ Ω),
    G.IsSequentialEquilibrium μ σ ρ q ∧ ∀ p ∈ G.cheapTalkPayoffs μ M,
      p.2 ≤ G.receiverPolicyPayoff μ σ ρ := by
  obtain ⟨σ, ρ, q, h, hm⟩ :=
    G.exists_isSequentialEquilibrium_isMaxOn μ M continuous_snd.continuousOn
  exact ⟨σ, ρ, q, h, fun _ hr => hm hr⟩

end Sequential

section Commitment

open Convexity Experiment MathlibExtras SenderReceiverGame

variable {Ω A M N : Type*} (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)
  {σ : Experiment Ω M} {ρ : Experiment M A} {q : M → StdSimplex ℝ Ω}
  {rule : TieBreaking} {v : ℝ}

-- Direct recommendations preserve both selections without any finite types.
example (h : (G.policyGame μ M).IsStackelbergResponse rule σ ρ) :
    (G.policyGame μ A).IsStackelbergResponse rule (σ.postprocess ρ) (.deterministic id) :=
  isStackelbergResponse_postprocess h

variable [Finite A]

example [Finite M] : IsCompact {p : Experiment Ω M × Experiment M A |
    G.IsReceiverBestResponse μ p.1 p.2 ∧ v ≤ G.senderPolicyPayoff μ p.1 p.2} := by
  simp only [Set.ofPred_and]
  exact (G.isCompact_setOf_isReceiverBestResponse μ M).inter_right
    (isClosed_le continuous_const (G.continuous_senderPolicyPayoff μ M))

example [Finite M] : Continuous (fun p : Experiment Ω M × Experiment M A =>
    G.senderPolicyPayoff μ p.1 p.2 + G.receiverPolicyPayoff μ p.1 p.2) :=
  (G.continuous_senderPolicyPayoff μ M).add (G.continuous_receiverPolicyPayoff μ M)

example {a : A} (ha : G.IsBestResponse μ a) :
    G.senderValueFor .pessimistic μ ≤ G.senderValueFor .optimistic μ :=
  (G.senderValueFor_pessimistic_le ha).trans (G.iConvexComb_le_senderValue ha)

example (h : G.IsReceiverBestResponse μ σ ρ) (hq : IsPosterior μ σ q) :
    ((μ.iConvexComb σ).iConvexComb fun m => G.senderValueFor .pessimistic (q m)) ≤
      G.commitmentValue μ M .optimistic :=
  (h.iConvexComb_senderValueFor_le hq).trans h.le_optimistic_commitmentValue

-- Uniqueness matters only at reached signals. No test is made at spare labels.
example (h : G.IsReceiverBestResponse μ σ ρ) (hq : IsPosterior μ σ q)
    (hu : ∀ m ∈ (μ.iConvexComb σ).weights.support, ∃! a, G.IsBestResponse (q m) a) :
    G.senderPolicyPayoff μ σ ρ ≤ G.commitmentValue μ M .pessimistic := by
  apply h.le_commitmentValue_of_indifferent hq
  intro m hm a b ha hb
  rw [(hu m hm).unique ha hb]

example (h : (G.policyGame μ M).IsStackelbergResponse rule σ ρ) (hq : IsPosterior μ σ q)
    {m : M} (hm : m ∈ (μ.iConvexComb σ).weights.support) {a : A} (ha : a ∈ (ρ m).weights.support) :
    ((q m).iConvexComb fun ω => G.senderPayoff ω a) = G.senderValueFor rule (q m) := by
  have hr := ((G.isStackelbergResponse_policyGame_iff rule hq).mp h).1
  exact (hr.isStackelbergResponse_iff rule hq).mp h m hm a ha

example (h : (G.policyGame μ M).IsStackelbergEquilibrium rule σ ρ) :
    G.senderPolicyPayoff μ σ ρ = G.commitmentValue μ M rule ∧
      G.senderPolicyPayoff μ σ ρ ≤ concaveEnvelope (G.senderValueFor rule) μ :=
  ⟨(G.isStackelbergEquilibrium_policyGame_iff.mp h).2,
    G.le_concaveEnvelope_of_mem_commitmentPayoffs ⟨σ, ρ, h.1, rfl⟩⟩

variable [Nonempty A]

example : G.senderValueFor rule μ ≤ G.senderValue μ :=
  G.senderValueFor_le_senderValue rule μ

example : ∃ a, G.IsBestResponse μ a ∧
    (μ.iConvexComb fun ω => G.senderPayoff ω a) = G.senderValueFor rule μ :=
  G.exists_isBestResponse_eq_senderValueFor rule μ

example (P : Experiment Ω M) :
    ∃ δ, G.expectedSenderPayoff μ P δ ≤ G.commitmentValue μ M rule := by
  obtain ⟨δ, hd⟩ := G.exists_isStackelbergResponse_policyGame μ rule P
  exact ⟨δ, (G.senderPolicyPayoff_deterministic μ P δ).symm.trans_le
    (G.senderPolicyPayoff_le_commitmentValue hd)⟩

example {τ : StdSimplex ℝ M} (ht : τ.iConvexComb q = μ) (e : τ.weights.support ↪ N) :
    ∃ (r : StdSimplex ℝ N) (p : N → StdSimplex ℝ Ω), r.iConvexComb p = μ ∧
      (r.iConvexComb fun i => G.senderValueFor rule (p i)) =
        τ.iConvexComb fun i => G.senderValueFor rule (q i) :=
  G.mem_commitmentPayoffs_iff.mp (G.mem_commitmentPayoffs_of_embedding ht e rule)

-- A posterior lottery on any alphabet can be weakly improved using a small alphabet.
example (e : Fin (min μ.weights.support.card (Nat.card A)) ↪ N)
    (hv : v ∈ G.commitmentPayoffs μ M rule) : v ≤ G.commitmentValue μ N rule := by
  obtain ⟨τ, q, ht, rfl⟩ := G.mem_commitmentPayoffs_iff.mp hv
  obtain ⟨w, hw, hle⟩ := G.exists_ge_mem_commitmentPayoffs ht e rule
  exact hle.trans (le_csSup (G.bddAbove_commitmentPayoffs μ N rule) hw)

example (e : Fin (min μ.weights.support.card (Nat.card A)) ↪ M) :
    (∃ σ ρ, (G.policyGame μ M).IsStackelbergEquilibrium rule σ ρ) ↔
      concaveEnvelope (G.senderValueFor rule) μ ∈ G.commitmentPayoffs μ M rule := by
  rw [G.exists_isStackelbergEquilibrium_policyGame_iff, G.commitmentValue_eq_concaveEnvelope e]

example (e : Fin (min μ.weights.support.card (Nat.card A)) ↪ M) :
    IsGreatest (G.commitmentPayoffs μ M .optimistic) (concaveEnvelope G.senderValue μ) := by
  have : Nonempty M := (G.isLUB_commitmentPayoffs e .optimistic).nonempty.elim
    fun _ ⟨σ, _, _, _⟩ => (μ.iConvexComb σ).nonempty
  have he := G.optimistic_commitmentValue_mem μ M
  rw [G.commitmentValue_eq_concaveEnvelope e] at he
  exact ⟨he, (G.isLUB_commitmentPayoffs e .optimistic).1⟩

example : G.commitmentValue μ Unit .optimistic = G.senderValue μ :=
  G.commitmentValue_of_subsingleton μ Unit .optimistic

example (e : Fin μ.weights.support.card ↪ M) :
    G.senderCheapTalkValue μ M = G.senderCheapTalkValue μ (Fin μ.weights.support.card) :=
  G.senderCheapTalkValue_eq_fin μ e

variable [Nonempty M]

example : G.senderValueFor rule μ ≤ G.commitmentValue μ M rule :=
  le_csSup (G.bddAbove_commitmentPayoffs μ M rule) (G.senderValueFor_mem_commitmentPayoffs μ M rule)

omit [Nonempty A] [Nonempty M] in
example (e : M ↪ N) (h : v ∈ G.commitmentPayoffs μ M rule) :
    v ∈ G.commitmentPayoffs μ N rule :=
  G.commitmentPayoffs_mono μ rule e h

example (e : M ↪ N) : G.senderCheapTalkValue μ M ≤ G.commitmentValue μ N .optimistic :=
  (G.senderCheapTalkValue_le_optimistic μ M).trans (G.commitmentValue_mono μ .optimistic e)

example (e : M ↪ N) : G.senderValue μ ≤ G.senderCheapTalkValue μ N :=
  (G.senderValue_le_senderCheapTalkValue μ M).trans (G.senderCheapTalkValue_mono μ e)

example : ∃ (σ : Experiment Ω M) (ρ : Experiment M A), G.IsReceiverBestResponse μ σ ρ ∧
    G.commitmentValue μ M .pessimistic ≤ G.senderPolicyPayoff μ σ ρ :=
  (G.le_optimistic_commitmentValue_iff μ M).mp (G.pessimistic_commitmentValue_le_optimistic μ M)

example (h : ¬ ∃ σ ρ, (G.policyGame μ M).IsStackelbergEquilibrium .pessimistic σ ρ)
    (P : Experiment Ω M) : ∃ ρ, G.IsReceiverBestResponse μ P ρ ∧
      G.senderPolicyPayoff μ P ρ < G.commitmentValue μ M .pessimistic := by
  by_contra! hle
  exact h ((G.exists_isStackelbergEquilibrium_pessimistic_iff μ M).mpr ⟨P, hle⟩)

-- Epsilon security even if there is no pessimistic Stackelberg equilibrium.
example {ε : ℝ} (hε : 0 < ε) : ∃ σ : Experiment Ω M, ∀ ρ, G.IsReceiverBestResponse μ σ ρ →
    G.commitmentValue μ M .pessimistic - ε < G.senderPolicyPayoff μ σ ρ :=
  G.lt_pessimistic_commitmentValue_iff.mp (sub_lt_self _ hε)

example : IsLUB (G.commitmentPayoffs μ M rule) (G.commitmentValue μ M rule) :=
  isLUB_csSup (G.commitmentPayoffs_nonempty μ M rule) (G.bddAbove_commitmentPayoffs μ M rule)

example (h : G.senderCheapTalkValue μ M = G.commitmentValue μ M .optimistic) :
    ∃ (σ : Experiment Ω M) (ρ : Experiment M A), G.IsCheapTalkEquilibrium μ σ ρ ∧
      G.senderPolicyPayoff μ σ ρ = G.commitmentValue μ M .optimistic := by
  obtain ⟨σ, ρ, he, hs⟩ := (G.senderCheapTalkValue_eq_optimistic_iff μ M).mp h
  obtain ⟨hr, hv⟩ := G.isStackelbergEquilibrium_optimistic_iff.mp he
  exact ⟨σ, ρ, ⟨hs, hr⟩, hv⟩

example (h : G.senderCheapTalkValue μ M < G.commitmentValue μ M .optimistic) :
    ∃ (σ : Experiment Ω M) (ρ : Experiment M A),
      G.IsReceiverBestResponse μ σ ρ ∧ ¬ G.IsCheapTalkEquilibrium μ σ ρ := by
  obtain ⟨σ, ρ, hr, hgt⟩ := (G.senderCheapTalkValue_lt_optimistic_iff μ M).mp h
  exact ⟨σ, ρ, hr, fun he => (hgt σ ρ he).false⟩

end Commitment

section Quadratic

open Convexity SenderReceiverGame
open scoped RealInnerProductSpace

-- Use the submodule's inherited average directly, without expanding either mean.
example (S : Submodule ℝ ℝ) (x : Bool → S) (a b : S) (μ : StdSimplex ℝ Bool) :
    (quadratic x b).IsBestResponse μ a ↔ a = μ.iConvexComb x :=
  isBestResponse_quadratic_iff

variable {Ω A M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ConvexSpace ℝ E] [IsModuleConvexSpace ℝ E]
  {x : Ω → E} {b : E} {μ : StdSimplex ℝ Ω} {σ : Experiment Ω M} {ρ : Experiment M E}

-- The menu may be discrete and the posterior mean may be infeasible.
example (y : A → E) (a : A) (ha : ∀ c, ‖μ.iConvexComb x - y a‖ ≤ ‖μ.iConvexComb x - y c‖) :
    (quadraticOn x y b).IsBestResponse μ a :=
  isBestResponse_quadraticOn_iff.mpr ha

-- A singleton menu can force the sender's ideal action, violating the unrestricted bound.
example : let G := quadraticOn (fun _ : Unit => (0 : ℝ)) (fun _ : Unit => 1) 1
    G.IsBestResponse (.single ()) () ∧ -‖(1 : ℝ)‖ ^ 2 < G.senderPayoff () () := by
  refine ⟨isBestResponse_quadraticOn_iff.mpr fun _ => le_rfl, ?_⟩
  norm_num [quadraticOn]

example (a : E) (ha : (quadratic x b).IsBestResponse μ a) : a = μ.iConvexComb x :=
  isBestResponse_quadratic_iff.mp ha

example (ν : StdSimplex ℝ M) :
    (quadratic x b).IsCheapTalkEquilibrium μ (fun _ => ν) (fun _ => .single (μ.iConvexComb x)) :=
  isCheapTalkEquilibrium_quadratic_const x b μ ν

-- An arbitrary stochastic reply must concentrate on the posterior mean on path.
example {q : M → StdSimplex ℝ Ω} (hq : Experiment.IsPosterior μ σ q)
    (h : (quadratic x b).IsReceiverBestResponse μ σ ρ)
    (m : M) (hm : m ∈ (μ.iConvexComb σ).weights.support) :
    ρ m = .single ((q m).iConvexComb x) :=
  (isReceiverBestResponse_quadratic_iff hq).mp h m hm

example {q : M → StdSimplex ℝ Ω} (hq : Experiment.IsPosterior μ σ q)
    (h : (quadratic x b).IsReceiverBestResponse μ σ ρ)
    (u : E) (hu : u ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support) :
    ∃ m ∈ (μ.iConvexComb σ).weights.support, u = (q m).iConvexComb x :=
  (h.quadratic_mem_iff hq).mp hu

-- The two players rank experiments the same way when the receiver best responds.
example {τ : Experiment Ω M} {δ : Experiment M E}
    (h : (quadratic x b).IsReceiverBestResponse μ σ ρ)
    (h' : (quadratic x b).IsReceiverBestResponse μ τ δ) :
    (quadratic x b).senderPolicyPayoff μ σ ρ ≤ (quadratic x b).senderPolicyPayoff μ τ δ ↔
      (quadratic x b).receiverPolicyPayoff μ σ ρ ≤ (quadratic x b).receiverPolicyPayoff μ τ δ := by
  rw [h.quadratic_payoff_eq, h'.quadratic_payoff_eq, sub_le_sub_iff_right]

example (h : (quadratic x b).IsReceiverBestResponse μ σ ρ) :
    (quadratic x b).senderPolicyPayoff μ σ ρ ≤ -‖b‖ ^ 2 :=
  h.quadratic_payoff_le

example (h : (quadratic x b).IsReceiverBestResponse μ σ ρ) :
    (quadratic x b).senderPolicyPayoff μ σ ρ = -‖b‖ ^ 2 ↔
      (quadratic x b).receiverPolicyPayoff μ σ ρ = 0 := by
  rw [h.quadratic_payoff_eq_iff, quadratic_receiverPolicyPayoff_eq_zero_iff]

example (he : ∀ ω ∈ μ.weights.support, σ.postprocess ρ ω = .single (x ω)) :
    (quadratic x b).IsReceiverBestResponse μ σ ρ :=
  fun _ => (quadratic_receiverPolicyPayoff_nonpos ..).trans_eq
    (quadratic_receiverPolicyPayoff_eq_zero_iff.mpr he).symm

variable (h : (quadratic x b).IsCheapTalkEquilibrium μ σ ρ)
  {u v : E} {ω : Ω} (hω : ω ∈ μ.weights.support)
  (hu : u ∈ (σ.postprocess ρ ω).weights.support)
  (hv : v ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support)

include h hω hu hv

example : (quadratic x b).senderPayoff ω v ≤ (quadratic x b).senderPayoff ω u :=
  h.quadratic_prefer hω hu hv

example : 2 * ⟪x ω + b - u, v - u⟫ ≤ ‖v - u‖ ^ 2 :=
  h.quadratic_halfspace hω hu hv

example : 2 * |⟪b, v - u⟫| ≤ ‖v - u‖ ^ 2 :=
  h.quadratic_projected_bias_le
    (MathlibExtras.mem_support_iConvexComb_iff.mpr ⟨ω, hω, hu⟩) hv

end Quadratic

section ScalarCheapTalk

open Convexity SenderReceiverGame

variable {Ω M : Type*} {x : Ω → ℝ} {μ : StdSimplex ℝ Ω} {σ : Experiment Ω M}
  {ρ : Experiment M ℝ} {ω z : Ω} {b u v l r : ℝ}

example (δ : M → ℝ) (h : (quadratic x b).IsOptimalRule μ σ δ) (m : M) :
    (μ.iConvexComb σ).weights m * δ m = μ.iConvexComb fun i => (σ i).weights m * x i :=
  isOptimalRule_quadratic_iff.mp h m

-- At the threshold the sender really is indifferent.
example (huv : u < v) (ht : x ω + b = (u + v) / 2) :
    (quadratic x b).senderPayoff ω u = (quadratic x b).senderPayoff ω v :=
  ((quadratic_prefer_upper_iff huv).mpr ht.ge).antisymm
    ((quadratic_prefer_lower_iff huv).mpr ht.le)

-- Even if there are null states, a code with room for all states suffices.
example (hgap : ∀ i ∈ μ.weights.support, ∀ j ∈ μ.weights.support,
    x i < x j → 2 * |b| ≤ x j - x i) :
    ∃ (s : Experiment Ω Ω) (d : Experiment Ω ℝ), (quadratic x b).IsCheapTalkEquilibrium μ s d ∧
      ∀ i ∈ μ.weights.support, s.postprocess d i = .single (x i) :=
  (exists_quadratic_recovery_iff id (fun _ _ _ _ he => congrArg x he)).mpr hgap

variable (h : (quadratic x b).IsCheapTalkEquilibrium μ σ ρ)

include h

example : (μ.iConvexComb (σ.postprocess ρ)).iConvexComb id = μ.iConvexComb x :=
  h.2.quadratic_mean_eq

example (hx : ∀ i ∈ μ.weights.support, x i ∈ Set.Icc l r)
    (hu : u ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support) : u ∈ Set.Icc l r :=
  h.2.quadratic_mem_Icc hx hu

example (hu : u ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support)
    (hv : v ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support) (huv : u < v) :
    2 * |b| ≤ v - u :=
  h.quadratic_spacing hu hv huv

example (hx : ∀ i ∈ μ.weights.support, x i ∈ Set.Icc l r) :
    (((μ.iConvexComb (σ.postprocess ρ)).weights.support.card - 1 : ℕ) : ℝ) *
      (2 * |b|) ≤ r - l :=
  h.quadratic_card_bound hx

example (hx : ∀ i ∈ μ.weights.support, x i ∈ Set.Icc l r) (hw : r - l < 2 * |b|) :
    ∀ i ∈ μ.weights.support, σ.postprocess ρ i = .single (μ.iConvexComb x) :=
  fun _ => h.quadratic_pooling hx hw

example (hω : ω ∈ μ.weights.support) : (σ.postprocess ρ ω).weights.support.card ≤ 2 :=
  h.quadratic_card_le_two hω

example (hω : ω ∈ μ.weights.support) (hz : z ∈ μ.weights.support)
    (he : ∀ i ∈ μ.weights.support, σ.postprocess ρ i = .single (x i)) (hlt : x ω < x z) :
    2 * |b| ≤ x z - x ω :=
  h.quadratic_spacing_of_recovery he hω hz hlt

variable (hω : ω ∈ μ.weights.support) (hu : u ∈ (σ.postprocess ρ ω).weights.support)

include hω hu

example (hv : v ∈ (σ.postprocess ρ ω).weights.support) (hne : u ≠ v) :
    x ω + b = (u + v) / 2 :=
  h.quadratic_tie hω hu hv hne

example (hv : v ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support)
    (hne : v ≠ u) (he : v - u = 2 * b) : x ω = u :=
  h.quadratic_eq_of_tight_spacing hω hu hv hne he

example (hz : z ∈ μ.weights.support) (hv : v ∈ (σ.postprocess ρ z).weights.support)
    (huv : u < v) : x ω + b ≤ (u + v) / 2 ∧ (u + v) / 2 ≤ x z + b :=
  h.quadratic_cutoff hω hz hu hv huv

example (hz : z ∈ μ.weights.support) (hv : v ∈ (σ.postprocess ρ z).weights.support)
    (hlt : x ω < x z) : u ≤ v :=
  h.quadratic_mono hω hz hu hv hlt

example (hz : z ∈ μ.weights.support) (hu' : u ∈ (σ.postprocess ρ z).weights.support)
    (i : Ω) (hi : i ∈ μ.weights.support) (hl : x ω < x i) (hr : x i < x z) :
    σ.postprocess ρ i = .single u :=
  h.quadratic_between hω hi hz hu hu' hl hr

end ScalarCheapTalk

section KernelCheapTalk

open Convexity MathlibExtras MeasureTheory ProbabilityTheory SenderReceiverGame
open scoped ENNReal

-- Countably many possible inputs and an infinite action space.
example (κ : Kernel ℕ Bool) [IsMarkovKernel κ] :
    ∃ P : Experiment ℕ Bool, P.toKernel = κ := Experiment.exists_toKernel_eq κ

example (σ : Experiment ℕ Bool) (x : ℕ) :
    σ.toKernel x = (toPMF (σ x)).toMeasure := σ.toKernel_apply x

example (μ : StdSimplex ℝ ℕ) (σ : Experiment ℕ Bool) (ρ : Experiment Bool ℝ)
    (G : SenderReceiverGame ℕ ℝ) (s : ℝ) (hs : ∀ x a, G.senderPayoff x a ≤ s) :
    kernelRisk (toPMF μ).toMeasure σ.toKernel ρ.toKernel s G.senderPayoff =
      ENNReal.ofReal (s - G.senderPolicyPayoff μ σ ρ) :=
  kernelRisk_toKernel μ σ ρ hs

example (μ : StdSimplex ℝ ℕ) (σ : Experiment ℕ Bool) (ρ : Experiment Bool ℝ)
    (G : SenderReceiverGame ℕ ℝ) (s : ℝ) (hs : ∀ x ∈ μ.weights.support, ∀ a, G.senderPayoff x a ≤ s) :
    kernelRisk (toPMF μ).toMeasure σ.toKernel ρ.toKernel s G.senderPayoff =
      ENNReal.ofReal (s - G.senderPolicyPayoff μ σ ρ) :=
  kernelRisk_toKernel_of_support μ σ ρ hs

example (G : SenderReceiverGame ℕ ℝ) (μ : StdSimplex ℝ ℕ)
    (σ : Experiment ℕ Bool) (ρ : Experiment Bool ℝ) (s r : ℝ)
    (h : G.IsKernelCheapTalkEquilibrium (toPMF μ).toMeasure σ.toKernel ρ.toKernel s r) :
    G.IsCheapTalkEquilibrium μ σ ρ := h.isCheapTalkEquilibrium

-- A finite action menu gives the converse, even with the infinite state type.
example (G : SenderReceiverGame ℕ Bool) (μ : StdSimplex ℝ ℕ)
    (σ : Experiment ℕ Bool) (ρ : Experiment Bool Bool) (s r : ℝ)
    (hs : ∀ x a, G.senderPayoff x a ≤ s) (hr : ∀ x a, G.receiverPayoff x a ≤ r)
    (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    G.IsKernelCheapTalkEquilibrium (toPMF μ).toMeasure σ.toKernel ρ.toKernel s r :=
  (G.isKernelCheapTalkEquilibrium_toKernel_iff μ σ ρ hs hr).mpr h

variable (G : SenderReceiverGame ℝ ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
  (σ : Kernel ℝ Bool) (ρ : Kernel Bool ℝ) [IsMarkovKernel σ] [IsMarkovKernel ρ]

example (h : G.IsKernelCheapTalkEquilibrium μ σ ρ 0 0) :
    G.IsKernelCheapTalkEquilibrium μ σ ρ 1 1 :=
  h.change_bounds_ae (h.sender_le.mono fun _ hx a => (hx a).trans zero_le_one)
    (h.receiver_le.mono fun _ hx a => (hx a).trans zero_le_one)

example (h : G.IsKernelCheapTalkEquilibrium μ σ ρ 0 0)
    (hs : ∀ x a, G.senderPayoff x a ≤ 1) (hr : ∀ x a, G.receiverPayoff x a ≤ 1) :
    G.IsKernelCheapTalkEquilibrium μ σ ρ 1 1 :=
  h.change_bounds hs hr

example (hs : ∀ x a, G.senderPayoff x a ≤ 0) :
    kernelRisk μ σ ρ 1 G.senderPayoff = kernelRisk μ σ ρ 0 G.senderPayoff + 1 := by
  simpa using kernelRisk_change_bound (μ := μ) (σ := σ) (ρ := ρ) hs zero_le_one

example (h : G.IsKernelCheapTalkEquilibrium μ σ ρ 0 0) :
    kernelRisk μ σ ρ 1 G.senderPayoff = kernelRisk μ σ ρ 0 G.senderPayoff + 1 := by
  simpa using kernelRisk_change_bound_ae (σ := σ) (ρ := ρ) h.sender_le zero_le_one

example (τ : Kernel ℝ Bool) [IsMarkovKernel τ] (h : G.IsKernelCheapTalkEquilibrium μ σ ρ 0 0)
    (he : ∀ᵐ x ∂μ, σ x = τ x) :
    G.IsKernelCheapTalkEquilibrium μ τ ρ 0 0 ∧
    kernelRisk μ σ ρ 0 G.senderPayoff = kernelRisk μ τ ρ 0 G.senderPayoff :=
  ⟨h.congr_ae_sender he, kernelRisk_congr_ae_sender ρ _ _ he⟩

example (f : ℝ → Bool) (hf : Measurable f) (ν : Bool → Measure ℝ)
    (hcell : ∀ m, ∀ᵐ x ∂ν m, f x = m) :
    kernelRisk (Measure.sum ν) (Kernel.deterministic f hf) ρ 0 G.receiverPayoff =
      ∑' m, ∫⁻ x, ∫⁻ a, ENNReal.ofReal (0 - G.receiverPayoff x a) ∂ρ m ∂ν m :=
  kernelRisk_eq_tsum hf ρ _ _ rfl hcell

-- A fixed pointwise alternative yields an almost sure comparison.
example (f : ℝ → Bool) (hf : Measurable f) (g : Bool → ℝ) (hg : Measurable g)
    (h : G.IsKernelCheapTalkEquilibrium μ (Kernel.deterministic f hf)
      (Kernel.deterministic g hg) 0 0) :
    ∀ᵐ x ∂μ, G.senderPayoff x (g true) ≤ G.senderPayoff x (g (f x)) :=
  h.ae_prefer true

-- The two inequalities for constant payoffs hold on every measurable fiber.
example (f : ℝ → Bool) (hf : Measurable f) (g : Bool → ℝ) (hg : Measurable g)
    (ν : Bool → Measure ℝ) (hsum : μ = Measure.sum ν)
    (hcell : ∀ i, ∀ᵐ x ∂ν i, f x = i) :
    (⟨fun _ _ => 0, fun _ _ => 0⟩ : SenderReceiverGame ℝ ℝ).IsKernelCheapTalkEquilibrium
      μ (Kernel.deterministic f hf) (Kernel.deterministic g hg) 0 0 :=
  isKernelCheapTalkEquilibrium_deterministic hf hg measurable_const measurable_const
    (ae_of_all _ fun _ _ => le_rfl) (ae_of_all _ fun _ _ => le_rfl)
    (by simp [kernelRisk]) (by simp [kernelRisk]) hsum hcell
    (ae_of_all _ fun _ _ => le_rfl) (fun _ _ => le_rfl)

end KernelCheapTalk

section UniformCheapTalk

open SenderReceiverGame SenderReceiverGame.IntervalPartition Set ProbabilityTheory MeasureTheory

variable {n k : ℕ} (P : IntervalPartition n) (Q : IntervalPartition k) (b : ℝ)

example : 0 < n := P.pos
example : StrictMonoOn P.cut (Iic n) := P.strictMonoOn_cut
example : StrictMono P.midpoint := P.strictMono_midpoint
example : ⋃ i, P.bin i = Ioc 0 1 := P.iUnion_bin
example : Pairwise (Function.onFun Disjoint P.bin) := P.pairwiseDisjoint_bin
example : Measurable P.encode := P.measurable_encode
example (i : Fin n) (x : ℝ) (hx : x ∈ P.bin i) : P.encode x = i := P.encode_eq hx
example (i : Fin n) : 0 < P.width i := P.width_pos i
example : ∑ i, P.width i = 1 := P.sum_width
example : 0 ≤ P.distortion := P.distortion_nonneg

-- Every bin is reached. Only the receiver's comparison with the midpoint rule is needed.
example (ρ : Kernel (Fin n) ℝ) [IsMarkovKernel ρ]
    (h : kernelRisk uniformPrior P.encoder ρ 0 (quadratic id b).receiverPayoff ≤
      kernelRisk uniformPrior P.encoder (decoder P.midpoint) 0 (quadratic id b).receiverPayoff) :
    ρ = decoder P.midpoint := eq_decoder_midpoint_of_le h

example (ρ : Kernel (Fin n) ℝ) [IsMarkovKernel ρ] :
    kernelRisk uniformPrior P.encoder ρ 0 (quadratic id b).receiverPayoff =
      ENNReal.ofReal P.distortion +
        ∑ i, ∫⁻ a, ENNReal.ofReal (P.width i * (P.midpoint i - a) ^ 2) ∂ρ i :=
  P.receiverRisk_kernel b ρ

example (ρ : Kernel (Fin n) ℝ) [IsMarkovKernel ρ]
    (h : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder ρ 0 0) :
    ρ = decoder P.midpoint ∧ ∀ i ≤ n, P.cut i = uniformCut b n i :=
  (P.equilibrium_iff_kernel b ρ).mp h

example (ρ : Kernel (Fin n) ℝ) (τ : Kernel (Fin k) ℝ) [IsMarkovKernel ρ] [IsMarkovKernel τ]
    (h : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder ρ 0 0)
    (hQ : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior Q.encoder τ 0 0)
    (hkn : k < n) :
    kernelRisk uniformPrior P.encoder ρ 0 (quadratic id b).receiverPayoff <
      kernelRisk uniformPrior Q.encoder τ 0 (quadratic id b).receiverPayoff :=
  (risk_lt_of_more_bins_kernel h hQ hkn).2

example : ¬ ∃ (P : IntervalPartition 2) (ρ : Kernel (Fin 2) ℝ) (_ : IsMarkovKernel ρ),
    (quadratic id (1 / 4 : ℝ)).IsKernelCheapTalkEquilibrium uniformPrior P.encoder ρ 0 0 := by
  rw [exists_uniform_kernel_equilibrium_iff (by decide)]
  norm_num

example (hb : b ≠ 0) (ρ : Kernel (Fin n) ℝ) [IsMarkovKernel ρ]
    (h : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder ρ 0 0) :
    n ≤ ⌈(Real.sqrt (1 + 2 / |b|) - 1) / 2⌉₊ :=
  (isGreatest_uniform_kernel_binCount hb).2 ⟨P, ρ, inferInstance, h⟩

example (h : P.HasIndifferentCuts b) (i : ℕ) (hi : i + 1 < n) :
    P.cut (i + 2) - P.cut (i + 1) = P.cut (i + 1) - P.cut i + 4 * b :=
  P.hasIndifferentCuts_iff_width.mp h i hi

example (h : P.HasIndifferentCuts b) (i : Fin n) (x : ℝ) (hx : x ∈ P.bin i) (j : Fin n) :
    (quadratic id b).senderPayoff x (P.midpoint j) ≤ (quadratic id b).senderPayoff x (P.midpoint i) :=
  P.hasIndifferentCuts_iff_prefer.mp h i x ⟨hx.1.le, hx.2⟩ j

example (h : P.HasIndifferentCuts b) :
    P.distortion = 1 / (12 * (n : ℝ) ^ 2) + ((n : ℝ) ^ 2 - 1) * b ^ 2 / 3 :=
  h.distortion_eq

example (g : Fin n → ℝ) :
    kernelRisk uniformPrior P.encoder (decoder g) 0 (quadratic id b).senderPayoff =
      ENNReal.ofReal (P.distortion + ∑ i, P.width i * (P.midpoint i + b - g i) ^ 2) :=
  P.senderRisk b g

example (g : Fin n → ℝ) :
    kernelRisk uniformPrior P.encoder (decoder g) 0 (quadratic id b).receiverPayoff =
      ENNReal.ofReal (P.distortion + ∑ i, P.width i * (P.midpoint i - g i) ^ 2) :=
  P.receiverRisk g

example : kernelRisk uniformPrior P.encoder (decoder P.midpoint) 0
    (quadratic id b).senderPayoff = ENNReal.ofReal (P.distortion + b ^ 2) :=
  P.senderRisk_midpoint b

example : kernelRisk uniformPrior P.encoder (decoder P.midpoint) 0
    (quadratic id b).receiverPayoff = ENNReal.ofReal P.distortion :=
  P.receiverRisk_midpoint b

example (g : Fin n → ℝ) (h : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder
    (decoder g) 0 0) : g = P.midpoint ∧ P.HasIndifferentCuts b :=
  ⟨eq_midpoint_of_equilibrium h, P.hasIndifferentCuts_iff_cut.mpr ((P.equilibrium_iff b g).mp h).2⟩

example (h : P.HasIndifferentCuts b) (hQ : Q.HasIndifferentCuts b) (hkn : k < n) :
    P.distortion < Q.distortion := h.distortion_lt hQ hkn

example (h : P.HasIndifferentCuts b) (hQ : Q.HasIndifferentCuts b) (hkn : k < n) :
    kernelRisk uniformPrior P.encoder (decoder P.midpoint) 0 (quadratic id b).senderPayoff <
      kernelRisk uniformPrior Q.encoder (decoder Q.midpoint) 0 (quadratic id b).senderPayoff :=
  (risk_lt_of_more_bins h.equilibrium hQ.equilibrium hkn).1

-- Strictness at the threshold matters for either sign of the bias.
example : ¬ ∃ (P : IntervalPartition 2) (g : Fin 2 → ℝ),
    (quadratic id (-1 / 4 : ℝ)).IsKernelCheapTalkEquilibrium uniformPrior P.encoder (decoder g) 0 0 := by
  rw [exists_two_bin_equilibrium_iff]
  norm_num

example (hn : 0 < n) : ∃ (P : IntervalPartition n) (g : Fin n → ℝ),
    (quadratic id (0 : ℝ)).IsKernelCheapTalkEquilibrium uniformPrior P.encoder (decoder g) 0 0 :=
  (exists_uniform_equilibrium_iff hn 0).mpr (by simp)

example (hb : b ≠ 0) : IsGreatest {n : ℕ | ∃ (P : IntervalPartition n) (g : Fin n → ℝ),
    (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder (decoder g) 0 0}
    ⌈(Real.sqrt (1 + 2 / |b|) - 1) / 2⌉₊ := isGreatest_uniform_binCount hb

example (hb : b ≠ 0) (h : P.HasIndifferentCuts b) :
    n ≤ ⌈(Real.sqrt (1 + 2 / |b|) - 1) / 2⌉₊ :=
  (exists_uniform_equilibrium_iff_le_ceil P.pos hb).mp ⟨P, _, h.equilibrium⟩

end UniformCheapTalk

section Teams

variable {N Ω : Type*} {Y E : N → Type*} (T : StaticTeam N Ω Y E)
  (γ : ∀ i, Y i → E i)

-- A deviation replaces an entire local rule. No finiteness is needed yet.
example [DecidableEq N] (σ : T.policyGame.toStrategicGame.Profile) :
    T.policyGame.toStrategicGame.IsNashEquilibrium σ ↔
      T.IsPersonByPersonOptimal (fun i => (σ i).val) :=
  T.isNashEquilibrium_iff_isPersonByPersonOptimal σ

example [DecidableEq N] (h : T.IsTeamOptimal γ) (i : N) (δ : Y i → E i)
    (hδ : δ ∈ T.admissible i) :
    T.expectedCost γ ≤ T.expectedCost (Function.update γ i δ) :=
  h.isPersonByPersonOptimal.2 i δ hδ

variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

example (hc : ∀ ω ∈ T.prior.weights.support, StrictConvexOn ℝ Set.univ (T.cost ω))
    (hs : ∀ i y, ∃ ω ∈ T.prior.weights.support, T.signal i ω = y) :
    StrictConvexOn ℝ Set.univ T.expectedCost :=
  T.strictConvexOn_expectedCost hc hs

variable [Finite N] [DecidableEq N] [∀ i, Finite (Y i)]

-- At a boundary, a derivative within the feasible set is enough.
example (hc : ConvexOn ℝ T.feasible T.expectedCost)
    (hd : DifferentiableWithinAt ℝ T.expectedCost T.feasible γ) :
    T.IsPersonByPersonOptimal γ ↔ T.IsTeamOptimal γ :=
  T.isPersonByPersonOptimal_iff_isTeamOptimal hc hd

-- Check only supported states and the actions realized at the candidate.
example (hs : ∀ i, Convex ℝ (T.admissible i))
    (hc : ∀ ω ∈ T.prior.weights.support, ConvexOn ℝ Set.univ (T.cost ω))
    (hd : ∀ ω ∈ T.prior.weights.support, DifferentiableAt ℝ (T.cost ω) (T.actionsAt γ ω))
    (hp : T.IsPersonByPersonOptimal γ) (δ : ∀ i, Y i → E i) (hδ : δ ∈ T.feasible) :
    T.expectedCost γ ≤ T.expectedCost δ := by
  have h := T.isPersonByPersonOptimal_iff_isTeamOptimal
    ((T.convexOn_expectedCost hc).subset (Set.subset_univ _) (T.convex_feasible hs))
    (T.differentiableAt_expectedCost hd).differentiableWithinAt
  exact isMinOn_iff.mp (h.mp hp).2 δ hδ

end Teams

section Experiments

open Convexity Experiment

-- States, signals and actions can all be infinite.
variable {Θ Y Z W A : Type*} (P : Experiment Θ Y) (K : Experiment Y Z)
  (δ : Experiment Z A) (loss : Θ → A → ℝ) (π : StdSimplex ℝ Θ)

example (y : Y) (a : A) :
    (K.postprocess δ y).weights a = (K y).iConvexComb fun z => (δ z).weights a :=
  K.weights_postprocess δ y a

example : (P.postprocess (deterministic id)).postprocess K = P.postprocess K := by
  simp

example (θ : Θ) : P.postprocess (K.postprocess δ) θ = (P.postprocess K).postprocess δ θ :=
  congrFun (P.postprocess_assoc K δ) θ

example (θ : Θ) : P.risk loss (K.postprocess δ) θ =
    (P.postprocess K θ).iConvexComb fun z => (δ z).iConvexComb (loss θ) := by
  rw [risk_postprocess, risk_eq]

example : P.IsGarblingOf P := IsGarblingOf.refl P

variable {Q : Experiment Θ Z} {R : Experiment Θ W}

example (h : Q.IsGarblingOf P) (g : R.IsGarblingOf Q) (τ : Experiment W A) :
    ∃ γ, P.risk loss γ = R.risk loss τ := by
  obtain ⟨L, rfl⟩ := g.trans h
  exact ⟨_, P.risk_postprocess L _ _⟩

example (h : Q.IsGarblingOf P) : ∃ γ, P.risk loss γ = Q.risk loss δ :=
  h.riskSet_subset loss (Set.mem_range_self δ)

example (h : Q.IsGarblingOf P) (F : (Θ → ℝ) → EReal) :
    (⨅ γ, F (P.risk loss γ)) ≤ ⨅ γ, F (Q.risk loss γ) :=
  h.iInf_le loss F

example (h : Q.IsGarblingOf P) : P.bayesRisk loss π ≤ Q.bayesRisk loss π :=
  h.bayesRisk_le loss π

example (h : Q.IsGarblingOf P) : P.minimaxRisk loss ≤ Q.minimaxRisk loss :=
  h.minimaxRisk_le loss

example : P.bayesRisk loss π ≤ P.minimaxRisk loss := P.bayesRisk_le_minimaxRisk loss π

-- A comparison with the signals of `Q` as actions extends to every action set and to minimax risk.
example [Finite Θ] [Finite Y] [Finite Z] (hπ : ∀ θ, 0 < π.weights θ)
    (h : ∀ ℓ : Θ → Z → ℝ, P.bayesRisk ℓ π ≤ Q.bayesRisk ℓ π) :
    P.minimaxRisk loss ≤ Q.minimaxRisk loss :=
  (isGarblingOf_of_forall_bayesRisk_le hπ h).minimaxRisk_le loss

example [Finite Θ] [Nonempty Θ] [Finite Y] [Finite Z]
    (h : ∀ (ℓ : Θ → Z → ℝ) (μ : StdSimplex ℝ Θ), P.bayesRisk ℓ μ ≤ Q.bayesRisk ℓ μ) :
    ∃ L, P.postprocess L = Q :=
  isGarblingOf_iff_forall_bayesRisk_le.mpr h

end Experiments

section Refinement

open Convexity DynamicGame Experiment

-- Specialize to a single time of a 3A refinement, with histories as states.
variable {T : ℕ} {X A U : Type*} {Y Z : Fin T → Type*}
  {fine : Observation X A Y} {coarse : Observation X A Z}
  (r : Refinement fine coarse) (t : Fin T)

include r in
example : (deterministic (coarse t)).IsGarblingOf (deterministic (fine t)) :=
  isGarblingOf_of_decode (r.decode t) (r.decode_observe t)

example (p : Policy Z (StdSimplex ℝ U)) :
    (deterministic (r.decode t)).postprocess (p t) = r.lift p t :=
  deterministic_postprocess _ _

end Refinement
