import GameTheoryLib.Information
import GameTheoryLib.Dynamic.Observation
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

variable [Finite Ω] [Finite A] [Nonempty A]

-- An experiment never hurts a sender who can choose it.
example : ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
    G.senderValue μ ≤ G.expectedSenderPayoff μ P id := by
  obtain ⟨P, hP, h, -⟩ := G.exists_expectedSenderPayoff_eq μ
  exact ⟨P, hP, h ▸ le_concaveEnvelope G.bddAbove_range_senderValue μ⟩

-- A single optimal experiment dominates every randomized best reply on this message space.
example : ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
    ∀ (σ : Experiment Ω M) (ρ : Experiment M A), G.IsReceiverBestResponse μ σ ρ →
      G.senderPolicyPayoff μ σ ρ ≤ G.expectedSenderPayoff μ P id := by
  obtain ⟨P, hP, heq, -⟩ := G.exists_expectedSenderPayoff_eq μ
  exact ⟨P, hP, fun _ _ h => h.le_concaveEnvelope.trans_eq heq.symm⟩

-- A linear function above the sender's value bounds their payoff under every experiment.
example {P : Experiment Ω S} {δ : S → A} (hδ : G.IsOptimalRule μ P δ) {a : Ω → ℝ}
    (ha : ∀ q, G.senderValue q ≤ q.iConvexComb a) :
    G.expectedSenderPayoff μ P δ ≤ μ.iConvexComb a :=
  (G.expectedSenderPayoff_le hδ).trans (concaveEnvelope_le_iConvexComb ha μ)

end Communication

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
