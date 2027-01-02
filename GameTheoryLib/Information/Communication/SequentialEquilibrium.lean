module

public import GameTheoryLib.Information.Communication.WeakPerfectBayesian
public import GameTheoryLib.Information.Experiments.Consistency

import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Sequential equilibrium in cheap talk

Both players tremble. The receiver moves last, so perturbing the receiver
cannot affect beliefs about the state. At a fixed prior, consistency requires
Bayes' rule on path and excludes impossible states even off path. With full
prior support weak perfect Bayesian and sequential assessments coincide.

We allow null states as an extension of the positive chance probabilities in
Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Remark 7.42. Nature never
trembles and the informed sender must optimize even at these states.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity Filter Topology

variable {Ω M A : Type*} {G : SenderReceiverGame Ω A} {μ : StdSimplex ℝ Ω}
  {σ : Experiment Ω M} {ρ : Experiment M A} {q : M → StdSimplex ℝ Ω}

/-- A sequence of completely mixed policy pairs and their induced beliefs
converges to the assessment. Perturbed policies need not be optimal.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definitions 7.48–7.49,
specialized to cheap talk with a fixed prior. -/
@[expose]
def IsConsistentAssessment (μ : StdSimplex ℝ Ω) (σ : Experiment Ω M) (ρ : Experiment M A)
    (q : M → StdSimplex ℝ Ω) : Prop :=
  ∃ (S : ℕ → Experiment Ω M) (R : ℕ → Experiment M A) (b : ℕ → M → StdSimplex ℝ Ω),
    (∀ n, (S n).IsCompletelyMixed ∧ (R n).IsCompletelyMixed ∧
      Experiment.IsPosterior μ (S n) (b n)) ∧
    Tendsto S atTop (𝓝 σ) ∧ Tendsto R atTop (𝓝 ρ) ∧ Tendsto b atTop (𝓝 q)

/-- Everyone optimizes at every information set, given the supplied beliefs.
In particular, each sender type can deviate to any message.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 7.43. -/
structure IsSequentiallyRational (G : SenderReceiverGame Ω A) (σ : Experiment Ω M)
    (ρ : Experiment M A) (q : M → StdSimplex ℝ Ω) : Prop where
  /-- All messages used in a row maximize that type's sender payoff. -/
  sender_optimal : ∀ ω, ∀ m ∈ (σ ω).weights.support, ∀ m',
    (ρ m').iConvexComb (G.senderPayoff ω) ≤ (ρ m).iConvexComb (G.senderPayoff ω)
  /-- All actions used after a message maximize payoff at its belief. -/
  receiver_optimal : ∀ m, ∀ a ∈ (ρ m).weights.support, G.IsBestResponse (q m) a

/-- A sequential equilibrium is a consistent, sequentially rational assessment.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 7.52. -/
structure IsSequentialEquilibrium (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)
    (σ : Experiment Ω M) (ρ : Experiment M A) (q : M → StdSimplex ℝ Ω) : Prop where
  /-- The assessment is a limit of completely mixed policies and Bayes beliefs. -/
  consistent : IsConsistentAssessment μ σ ρ q
  /-- Both policies are optimal at every information set. -/
  rational : G.IsSequentiallyRational σ ρ q

/-- Weak perfect Bayesian assessments combine on-path Bayes updating with
the same sequential rationality test as sequential equilibrium. -/
theorem isWeakPerfectBayesianEquilibrium_iff :
    G.IsWeakPerfectBayesianEquilibrium μ σ ρ q ↔
      Experiment.IsPosterior μ σ q ∧ G.IsSequentiallyRational σ ρ q :=
  ⟨fun h => ⟨h.isPosterior, h.sender_optimal, h.receiver_optimal⟩,
    fun h => ⟨h.1, h.2.sender_optimal, h.2.receiver_optimal⟩⟩

/-- Dropping the receiver sequence preserves all the posterior limits. -/
theorem IsConsistentAssessment.isConsistentPosterior (h : IsConsistentAssessment μ σ ρ q) :
    Experiment.IsConsistentPosterior μ σ q := by
  obtain ⟨S, _, b, hb, hS, _, hq⟩ := h
  exact ⟨S, b, fun n => ⟨(hb n).1, (hb n).2.2⟩, hS, hq⟩

/-- Finitely supported completely mixed policies require both alphabets to be finite.
This necessity concerns the policy representation, not the state space. -/
theorem IsConsistentAssessment.finite (h : IsConsistentAssessment μ σ ρ q) :
    Finite M ∧ Finite A := by
  obtain ⟨_, _, _, hb, _⟩ := h
  let := μ.nonempty
  let := (μ.iConvexComb σ).nonempty
  exact ⟨(hb 0).1.finite, (hb 0).2.1.finite⟩

/-- For finite actions, the receiver can be perturbed independently of the sender.
The same sequence of posterior beliefs still works. -/
theorem isConsistentAssessment_iff_isConsistentPosterior [Finite A] :
    IsConsistentAssessment μ σ ρ q ↔ Experiment.IsConsistentPosterior μ σ q := by
  refine ⟨IsConsistentAssessment.isConsistentPosterior, ?_⟩
  rintro ⟨S, b, hb, hS, hq⟩
  obtain ⟨R, hR, hlim⟩ := Experiment.exists_tendsto_isCompletelyMixed ρ
  exact ⟨S, R, b, fun n => ⟨(hb n).1, hR n, (hb n).2⟩, hS, hlim, hq⟩

/-- Sequential equilibrium implies weak perfect Bayesian equilibrium, with
exactly the same policies and beliefs. -/
theorem IsSequentialEquilibrium.isWeakPerfectBayesianEquilibrium
    (h : G.IsSequentialEquilibrium μ σ ρ q) : G.IsWeakPerfectBayesianEquilibrium μ σ ρ q :=
  isWeakPerfectBayesianEquilibrium_iff.mpr ⟨h.consistent.isConsistentPosterior.isPosterior,
    h.rational⟩

/-- A sequential assessment gives a Nash pair in the game of cheap-talk policies.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 7.54,
specialized to one decision per player. -/
theorem IsSequentialEquilibrium.isCheapTalkEquilibrium
    (h : G.IsSequentialEquilibrium μ σ ρ q) : G.IsCheapTalkEquilibrium μ σ ρ :=
  h.isWeakPerfectBayesianEquilibrium.isCheapTalkEquilibrium

/-- A Nash pair with completely mixed sender is sequential at its Bayes beliefs
when the prior has full support. The receiver need not mix.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 7.55,
with complete mixing needed only for the sender. -/
theorem IsCheapTalkEquilibrium.isSequentialEquilibrium_of_isCompletelyMixed [Finite A]
    (h : G.IsCheapTalkEquilibrium μ σ ρ) (hμ : ∀ ω, ω ∈ μ.weights.support)
    (hσ : σ.IsCompletelyMixed) (hq : Experiment.IsPosterior μ σ q) :
    G.IsSequentialEquilibrium μ σ ρ q := by
  obtain ⟨hs, hr⟩ := (G.isCheapTalkEquilibrium_iff_of_isPosterior hq).mp h
  exact ⟨isConsistentAssessment_iff_isConsistentPosterior.mpr (hq.isConsistentPosterior hσ),
    fun ω => hs ω (hμ ω), fun m => hr m (hσ.mem_support μ m)⟩

variable [Finite M] [Finite A]

/-- Consistency at every message amounts to Bayes' rule and prior support. -/
theorem isConsistentAssessment_iff :
    IsConsistentAssessment μ σ ρ q ↔
      Experiment.IsPosterior μ σ q ∧ ∀ m, (q m).weights.support ⊆ μ.weights.support :=
  isConsistentAssessment_iff_isConsistentPosterior.trans Experiment.isConsistentPosterior_iff

/-- **Sequential equilibrium test.** Beliefs at unused messages may differ
arbitrarily, subject only to prior support and the receiver's incentives. -/
theorem isSequentialEquilibrium_iff :
    G.IsSequentialEquilibrium μ σ ρ q ↔
      G.IsWeakPerfectBayesianEquilibrium μ σ ρ q ∧
        ∀ m, (q m).weights.support ⊆ μ.weights.support := by
  rw [isWeakPerfectBayesianEquilibrium_iff]
  exact ⟨fun h => ⟨⟨(isConsistentAssessment_iff.mp h.consistent).1, h.rational⟩,
    (isConsistentAssessment_iff.mp h.consistent).2⟩,
    fun h => ⟨isConsistentAssessment_iff.mpr ⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- With a full-support prior the weak and sequential tests agree even for
fixed beliefs at every unused message. -/
theorem isSequentialEquilibrium_iff_of_fullSupport (hμ : ∀ ω, ω ∈ μ.weights.support) :
    G.IsSequentialEquilibrium μ σ ρ q ↔ G.IsWeakPerfectBayesianEquilibrium μ σ ρ q :=
  isSequentialEquilibrium_iff.trans ⟨And.left, fun h => ⟨h, fun _ ω _ => hμ ω⟩⟩

/-- For a fixed Nash pair, also check the null sender types and find one
prior-supported belief justifying the entire reply at each unused message. -/
theorem IsCheapTalkEquilibrium.exists_isSequentialEquilibrium_iff
    (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    (∃ q, G.IsSequentialEquilibrium μ σ ρ q) ↔
      (∀ ω ∉ μ.weights.support, ∀ m ∈ (σ ω).weights.support, ∀ m',
        (ρ m').iConvexComb (G.senderPayoff ω) ≤ (ρ m).iConvexComb (G.senderPayoff ω)) ∧
      ∀ m ∉ (μ.iConvexComb σ).weights.support, ∃ ν : StdSimplex ℝ Ω,
        ν.weights.support ⊆ μ.weights.support ∧
          ∀ a ∈ (ρ m).weights.support, G.IsBestResponse ν a := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨fun ω _ => hq.rational.sender_optimal ω, fun m _ =>
      ⟨q m, hq.consistent.isConsistentPosterior.support_subset m, hq.rational.receiver_optimal m⟩⟩
  rintro ⟨hs, hr⟩
  obtain ⟨q, hq⟩ := h.exists_isWeakPerfectBayesianEquilibrium_iff.mpr
    ⟨hs, fun m hm => (hr m hm).imp fun _ h' => h'.2⟩
  have choose_belief (m : M) : ∃ ν : StdSimplex ℝ Ω,
      (m ∈ (μ.iConvexComb σ).weights.support → ν = q m) ∧
      ν.weights.support ⊆ μ.weights.support ∧
      ∀ a ∈ (ρ m).weights.support, G.IsBestResponse ν a := by
    by_cases hm : m ∈ (μ.iConvexComb σ).weights.support
    · exact ⟨q m, fun _ => rfl, hq.isPosterior.support_subset hm, hq.receiver_optimal m⟩
    obtain ⟨ν, hν⟩ := hr m hm
    exact ⟨ν, fun h' => (hm h').elim, hν⟩
  choose q' hfix hsub hbest using choose_belief
  exact ⟨q', isSequentialEquilibrium_iff.mpr ⟨⟨hq.isPosterior.congr (fun _ _ => rfl) hfix,
    hq.sender_optimal, hbest⟩, hsub⟩⟩

/-- A constant reply and constant prior belief sustain babbling precisely when
all actions in the reply are prior best actions. This holds even with null states.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, Proposition 18.1.1, strengthened to sequential assessments. -/
theorem isSequentialEquilibrium_const_iff (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)
    (p : StdSimplex ℝ M) (r : StdSimplex ℝ A) :
    G.IsSequentialEquilibrium μ (fun _ => p) (fun _ => r) (fun _ => μ) ↔
      ∀ a ∈ r.weights.support, G.IsBestResponse μ a := by
  refine ⟨fun h => (G.isCheapTalkEquilibrium_const_iff μ p r).mp h.isCheapTalkEquilibrium, ?_⟩
  intro hr
  refine isSequentialEquilibrium_iff.mpr ⟨⟨?_, fun _ _ _ _ => le_rfl, fun _ => hr⟩,
    fun _ => Finset.Subset.refl _⟩
  intro m f
  rw [iConvexComb_const, MathlibExtras.iConvexComb_const_mul]

end

end GameTheoryLib.SenderReceiverGame
