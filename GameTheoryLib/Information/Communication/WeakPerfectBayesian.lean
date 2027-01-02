module

public import GameTheoryLib.Information.Communication.CheapTalkEquilibrium
public import GameTheoryLib.Information.Communication.Outcome

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Data.Finset.Max

/-!
# Weak perfect Bayesian equilibrium in cheap talk

An assessment specifies beliefs at every message. Bayes' rule pins them down on the path
of play. Both players must optimize everywhere. Even if a Nash pair fails this test, it has
the same joint outcome as an assessment that passes it. The key is that copying a reached
reply at an unused message gives the sender no new payoff opportunity.

The weak notion leaves off-path beliefs free of the consistency condition involving
completely mixed strategies in sequential equilibrium.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω M A : Type*} (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)

/-- Both policies optimize at every information set, given the supplied beliefs.
Each sender type can deviate to any message, even at a null state.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 7.43. -/
structure IsSequentiallyRational (σ : Experiment Ω M) (ρ : Experiment M A)
    (q : M → StdSimplex ℝ Ω) : Prop where
  /-- All messages used in a row maximize that type's sender payoff. -/
  sender_optimal : ∀ ω, ∀ m ∈ (σ ω).weights.support, ∀ m',
    (ρ m').iConvexComb (G.senderPayoff ω) ≤ (ρ m).iConvexComb (G.senderPayoff ω)
  /-- All actions used after a message maximize payoff at its belief. -/
  receiver_optimal : ∀ m, ∀ a ∈ (ρ m).weights.support, G.IsBestResponse (q m) a

/-- Weak perfect Bayesian equilibrium of the two policies with beliefs `q`. The sender
observes the state, so even at a null state we can compare the payoffs of messages.
The receiver must justify the whole support of each reply by a single belief.
At unused messages this belief may assign positive probability to prior-null states.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §7.4, Definitions 7.41,
7.43 and 7.48, specializing rationality to cheap talk with Bayes' rule on path. -/
structure IsWeakPerfectBayesianEquilibrium (σ : Experiment Ω M) (ρ : Experiment M A)
    (q : M → StdSimplex ℝ Ω) : Prop extends rational : G.IsSequentiallyRational σ ρ q where
  /-- The receiver updates by Bayes' rule at reached messages. -/
  isPosterior : Experiment.IsPosterior μ σ q

variable {G μ} {σ : Experiment Ω M} {ρ : Experiment M A} {q : M → StdSimplex ℝ Ω}

/-- Weak perfect Bayesian equilibrium combines on-path Bayes updating with
sequential rationality at every information set. -/
theorem isWeakPerfectBayesianEquilibrium_iff :
    G.IsWeakPerfectBayesianEquilibrium μ σ ρ q ↔
      Experiment.IsPosterior μ σ q ∧ G.IsSequentiallyRational σ ρ q :=
  ⟨fun h => ⟨h.isPosterior, h.rational⟩, fun h => ⟨h.2, h.1⟩⟩

/-- Rationality everywhere implies the two on-path best-response tests for Nash.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 7.44,
specialized to the sender's and receiver's single decisions. -/
theorem IsWeakPerfectBayesianEquilibrium.isCheapTalkEquilibrium
    (h : G.IsWeakPerfectBayesianEquilibrium μ σ ρ q) : G.IsCheapTalkEquilibrium μ σ ρ :=
  (G.isCheapTalkEquilibrium_iff_of_isPosterior h.isPosterior).mpr
    ⟨fun ω _ => h.sender_optimal ω, fun m _ => h.receiver_optimal m⟩

/-- For a fixed Nash pair the only remaining tests concern null states and unused messages.
Each unused reply must be optimal for some belief, which may depend on the message. -/
theorem IsCheapTalkEquilibrium.exists_isWeakPerfectBayesianEquilibrium_iff
    (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    (∃ q, G.IsWeakPerfectBayesianEquilibrium μ σ ρ q) ↔
      (∀ ω ∉ μ.weights.support, ∀ m ∈ (σ ω).weights.support, ∀ m',
        (ρ m').iConvexComb (G.senderPayoff ω) ≤ (ρ m).iConvexComb (G.senderPayoff ω)) ∧
      ∀ m ∉ (μ.iConvexComb σ).weights.support, ∃ ν : StdSimplex ℝ Ω,
        ∀ a ∈ (ρ m).weights.support, G.IsBestResponse ν a := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨fun ω _ => hq.sender_optimal ω, fun m _ => ⟨q m, hq.receiver_optimal m⟩⟩
  rintro ⟨hσ, hρ⟩
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  obtain ⟨hs, hr⟩ := (G.isCheapTalkEquilibrium_iff_of_isPosterior hq).mp h
  have hbelief (m : M) : ∃ ν : StdSimplex ℝ Ω,
      (m ∈ (μ.iConvexComb σ).weights.support → ν = q m) ∧
      ∀ a ∈ (ρ m).weights.support, G.IsBestResponse ν a := by
    by_cases hm : m ∈ (μ.iConvexComb σ).weights.support
    · exact ⟨q m, fun _ => rfl, hr m hm⟩
    obtain ⟨ν, hν⟩ := hρ m hm
    exact ⟨ν, fun hmem => (hm hmem).elim, hν⟩
  choose q' hq' hr' using hbelief
  refine ⟨q', ⟨fun ω => ?_, hr'⟩, hq.congr (fun _ _ => rfl) hq'⟩
  by_cases hω : ω ∈ μ.weights.support
  · exact hs ω hω
  · exact hσ ω hω

/-- Copy the reply and posterior of any reached message at each unused message. A
retraction `r` specifies which reached message to copy. At null states the sender can
choose a best reached message since the reached set is finite and nonempty. -/
theorem IsCheapTalkEquilibrium.exists_isWeakPerfectBayesianEquilibrium_of_retraction
    (h : G.IsCheapTalkEquilibrium μ σ ρ) (hq : Experiment.IsPosterior μ σ q)
    (r : M → M) (hr : ∀ m, r m ∈ (μ.iConvexComb σ).weights.support)
    (hfix : ∀ m ∈ (μ.iConvexComb σ).weights.support, r m = m) :
    ∃ σ', G.IsWeakPerfectBayesianEquilibrium μ σ' (ρ ∘ r) (q ∘ r) ∧
      outcomeLaw μ σ ρ = outcomeLaw μ σ' (ρ ∘ r) := by
  classical
  let R := (μ.iConvexComb σ).weights.support
  have hR : R.Nonempty := Finsupp.support_nonempty_iff.mpr (μ.iConvexComb σ).weights_ne_zero
  choose b hb hmax using fun ω =>
    R.exists_max_image (fun m => (ρ m).iConvexComb (G.senderPayoff ω)) hR
  let σ' : Experiment Ω M := fun ω => if ω ∈ μ.weights.support then σ ω else .single (b ω)
  have heq (ω : Ω) (hω : ω ∈ μ.weights.support) : σ' ω = σ ω := ite_eq_left hω
  obtain ⟨hs, ha⟩ := (G.isCheapTalkEquilibrium_iff_of_isPosterior hq).mp h
  refine ⟨σ', ⟨⟨?_, fun m => ha (r m) (hr m)⟩,
    hq.congr heq (fun m hm => congrArg q (hfix m hm))⟩, outcomeLaw_eq_iff.mpr
      ⟨fun ω hω => (heq ω hω).symm, fun m hm => congrArg ρ (hfix m hm).symm⟩⟩
  intro ω m hm n
  by_cases hω : ω ∈ μ.weights.support
  · rw [heq ω hω] at hm
    rw [Function.comp_apply, Function.comp_apply,
      hfix m (mem_support_iConvexComb_iff.mpr ⟨ω, hω, hm⟩)]
    exact hs ω hω m hm (r n)
  · rw [show σ' ω = .single (b ω) from ite_eq_right hω] at hm
    have hm' : m = b ω := by simpa using hm
    subst m
    rw [Function.comp_apply, Function.comp_apply, hfix (b ω) (hb ω)]
    exact hmax ω (r n) (hr n)

/-- Every cheap-talk Nash outcome admits a weak perfect Bayesian assessment on the
same alphabets. Neither the prior nor any individual policy row needs full support. -/
theorem IsCheapTalkEquilibrium.exists_isWeakPerfectBayesianEquilibrium
    (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    ∃ σ' ρ' q, G.IsWeakPerfectBayesianEquilibrium μ σ' ρ' q ∧
      outcomeLaw μ σ ρ = outcomeLaw μ σ' ρ' := by
  classical
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr (μ.iConvexComb σ).weights_ne_zero
  let r (m : M) := if m ∈ (μ.iConvexComb σ).weights.support then m else m₀
  have hr (m : M) : r m ∈ (μ.iConvexComb σ).weights.support := by
    unfold r
    split
    · assumption
    · exact hm₀
  obtain ⟨σ', hp, he⟩ := h.exists_isWeakPerfectBayesianEquilibrium_of_retraction hq r hr
    fun _ hm => ite_eq_left hm
  exact ⟨σ', ρ ∘ r, q ∘ r, hp, he⟩

/-- With full support, only unused receiver replies can need changing. -/
theorem IsCheapTalkEquilibrium.exists_isWeakPerfectBayesianEquilibrium_of_fullSupport
    (h : G.IsCheapTalkEquilibrium μ σ ρ) (hμ : ∀ ω, ω ∈ μ.weights.support) :
    ∃ ρ' q, G.IsWeakPerfectBayesianEquilibrium μ σ ρ' q ∧
      outcomeLaw μ σ ρ = outcomeLaw μ σ ρ' := by
  obtain ⟨σ', ρ', q, hp, he⟩ := h.exists_isWeakPerfectBayesianEquilibrium
  have hσ : σ = σ' := funext fun ω => (outcomeLaw_eq_iff.mp he).1 ω (hμ ω)
  subst σ'
  exact ⟨ρ', q, hp, he⟩

/-- Policy Nash and weak perfect Bayesian equilibrium implement exactly the same joint
laws of state, message and action. The policies implementing a given law can differ. -/
theorem exists_isCheapTalkEquilibrium_outcomeLaw_iff (G : SenderReceiverGame Ω A)
    (μ : StdSimplex ℝ Ω) (π : StdSimplex ℝ (Ω × M × A)) :
    (∃ σ ρ, G.IsCheapTalkEquilibrium μ σ ρ ∧ outcomeLaw μ σ ρ = π) ↔
      ∃ σ ρ q, G.IsWeakPerfectBayesianEquilibrium μ σ ρ q ∧ outcomeLaw μ σ ρ = π := by
  constructor
  · rintro ⟨σ, ρ, h, rfl⟩
    obtain ⟨σ', ρ', q, hp, he⟩ := h.exists_isWeakPerfectBayesianEquilibrium
    exact ⟨σ', ρ', q, hp, he.symm⟩
  · rintro ⟨σ, ρ, q, hp, he⟩
    exact ⟨σ, ρ, hp.isCheapTalkEquilibrium, he⟩

end

end GameTheoryLib.SenderReceiverGame
