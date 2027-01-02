module

public import GameTheoryLib.Information.Communication.CheapTalkEquilibrium

/-!
# Cheap talk in posterior coordinates

Draw a label with law `τ`, then draw the state from the posterior `q` and the action from
the reply lottery `ρ` at that label. Both draws are conditionally independent. Labels
let two messages with identical posteriors induce different replies. For a fixed policy
even an unused reply is a possible deviation for the sender.

The posterior averaging in Yüksel & Başar, *Stochastic Teams, Games, and Control under
Information Constraints* (2024), §18.1, Remark 18.1.1, concerns commitment. The sender
inequalities here express the additional incentives in cheap talk.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity

variable {Ω M A : Type*} (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)

/-- A labeled lottery of posteriors and replies that satisfies Bayes plausibility and
both players' incentive constraints for a fixed receiver policy. -/
structure IsCheapTalkSplitting (τ : StdSimplex ℝ M) (q : M → StdSimplex ℝ Ω)
    (ρ : Experiment M A) : Prop where
  /-- The average posterior is the prior. -/
  barycenter : τ.iConvexComb q = μ
  /-- Every type possible at a reached label prefers its reply weakly to any other. -/
  sender_optimal : ∀ m ∈ τ.weights.support, ∀ ω ∈ (q m).weights.support, ∀ n,
    (ρ n).iConvexComb (G.senderPayoff ω) ≤ (ρ m).iConvexComb (G.senderPayoff ω)
  /-- At reached labels every action in the reply is a posterior best action. -/
  receiver_optimal : ∀ m ∈ τ.weights.support, ∀ a ∈ (ρ m).weights.support,
    G.IsBestResponse (q m) a

variable {μ} {σ : Experiment Ω M} {ρ : Experiment M A} {q : M → StdSimplex ℝ Ω}
  {τ : StdSimplex ℝ M}

/-- Evaluate the sender payoff by averaging the payoff at each posterior and reply
lottery over reached messages. -/
theorem senderPolicyPayoff_eq_of_isPosterior (hq : Experiment.IsPosterior μ σ q)
    (ρ : Experiment M A) :
    G.senderPolicyPayoff μ σ ρ = (μ.iConvexComb σ).iConvexComb fun m =>
      (ρ m).iConvexComb fun a => (q m).iConvexComb fun ω => G.senderPayoff ω a := by
  conv_lhs => simp only [senderPolicyPayoff, Experiment.postprocess, ← iConvexComb_assoc]
  rw [← hq.iConvexComb_iConvexComb fun ω m => (ρ m).iConvexComb (G.senderPayoff ω)]
  exact iConvexComb_congr fun m _ => iConvexComb_comm (q m) (ρ m) G.senderPayoff

/-- Given the posteriors, test Nash equilibrium entirely in posterior coordinates. -/
theorem isCheapTalkEquilibrium_iff_isCheapTalkSplitting (hq : Experiment.IsPosterior μ σ q) :
    G.IsCheapTalkEquilibrium μ σ ρ ↔ G.IsCheapTalkSplitting μ (μ.iConvexComb σ) q ρ := by
  rw [G.isCheapTalkEquilibrium_iff_of_isPosterior hq]
  constructor
  · rintro ⟨hs, hr⟩
    refine ⟨hq.iConvexComb_eq, fun m hm ω hω => ?_, hr⟩
    obtain ⟨hx, hy⟩ := hq.mem_support_iff.mp ⟨hm, hω⟩
    exact hs ω hx m hy
  · intro h
    refine ⟨fun ω hω m hm => ?_, h.receiver_optimal⟩
    obtain ⟨hy, hx⟩ := hq.mem_support_iff.mpr ⟨hω, hm⟩
    exact h.sender_optimal m hy ω hx

/-- A labeled posterior lottery is feasible in cheap talk exactly when it can be
implemented with the specified label law, posteriors and receiver policy.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33(b),
equation (14.132), applying the splitting construction with cheap-talk incentives. -/
theorem isCheapTalkSplitting_iff :
    G.IsCheapTalkSplitting μ τ q ρ ↔ ∃ σ, μ.iConvexComb σ = τ ∧
      Experiment.IsPosterior μ σ q ∧ G.IsCheapTalkEquilibrium μ σ ρ := by
  constructor
  · intro h
    obtain ⟨σ, he, hq⟩ := Experiment.exists_isPosterior_of_iConvexComb_eq h.barycenter
    exact ⟨σ, he, hq, (G.isCheapTalkEquilibrium_iff_isCheapTalkSplitting hq).mpr (he.symm ▸ h)⟩
  · rintro ⟨σ, rfl, hq, h⟩
    exact (G.isCheapTalkEquilibrium_iff_isCheapTalkSplitting hq).mp h

/-- If unused replies can be chosen freely, comparing reached labels suffices.
Assign every unused label the reply of a reached one. -/
theorem exists_isCheapTalkSplitting_iff (hμ : τ.iConvexComb q = μ)
    (hr : ∀ m ∈ τ.weights.support, ∀ a ∈ (ρ m).weights.support, G.IsBestResponse (q m) a) :
    (∃ ρ', G.IsCheapTalkSplitting μ τ q ρ' ∧ ∀ m ∈ τ.weights.support, ρ' m = ρ m) ↔
      ∀ m ∈ τ.weights.support, ∀ ω ∈ (q m).weights.support, ∀ n ∈ τ.weights.support,
        (ρ n).iConvexComb (G.senderPayoff ω) ≤ (ρ m).iConvexComb (G.senderPayoff ω) := by
  classical
  constructor
  · rintro ⟨ρ', h, he⟩ m hm ω hω n hn
    rw [← he m hm, ← he n hn]
    exact h.sender_optimal m hm ω hω n
  · intro hs
    obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr τ.weights_ne_zero
    let r (m : M) := if m ∈ τ.weights.support then m else m₀
    have he (m : M) (hm : m ∈ τ.weights.support) : r m = m := ite_eq_left hm
    refine ⟨ρ ∘ r, ⟨hμ, ?_, ?_⟩, fun m hm => congrArg ρ (he m hm)⟩
    · intro m hm ω hω n
      rw [Function.comp_apply, Function.comp_apply, he m hm]
      apply hs m hm ω hω
      unfold r
      split <;> assumption
    · intro m hm
      rw [Function.comp_apply, he m hm]
      exact hr m hm

/-- Changing the probabilities of existing labels preserves incentives as long as
the new posterior average is still the prior. -/
theorem IsCheapTalkSplitting.reweight {G : SenderReceiverGame Ω A}
    (h : G.IsCheapTalkSplitting μ τ q ρ) {τ' : StdSimplex ℝ M}
    (hsub : τ'.weights.support ⊆ τ.weights.support) (hμ : τ'.iConvexComb q = μ) :
    G.IsCheapTalkSplitting μ τ' q ρ :=
  ⟨hμ, fun m hm => h.sender_optimal m (hsub hm), fun m hm => h.receiver_optimal m (hsub hm)⟩

end

end GameTheoryLib.SenderReceiverGame
