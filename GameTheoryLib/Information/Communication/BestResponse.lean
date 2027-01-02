module

public import GameTheoryLib.Information.Communication.Basic
public import GameTheoryLib.Information.Experiments.Posterior

import GameTheoryLib.Information.Experiments.Blackwell
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Data.Fintype.Lattice

/-!
# Receiver best responses and obedient recommendations

A receiver can change the action law at one message without changing any other row.
Thus every action used after a reached message must maximize posterior expected payoff.
The equivalent weighted inequalities also hold at unused messages, where both sides vanish.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω A M : Type*} (G : SenderReceiverGame Ω A)

/-- A receiver action that maximizes expected payoff at the given belief. -/
@[expose]
def IsBestResponse (μ : StdSimplex ℝ Ω) (a : A) : Prop :=
  ∀ b, (μ.iConvexComb fun ω => G.receiverPayoff ω b) ≤ μ.iConvexComb fun ω => G.receiverPayoff ω a

/-- A deterministic rule is optimal when each prescribed action maximizes the receiver's
payoff weighted by the probability of its message. -/
@[expose]
def IsOptimalRule (μ : StdSimplex ℝ Ω) (P : Experiment Ω M) (δ : M → A) : Prop :=
  ∀ m b, (μ.iConvexComb fun ω => (P ω).weights m * G.receiverPayoff ω b) ≤
    μ.iConvexComb fun ω => (P ω).weights m * G.receiverPayoff ω (δ m)

/-- The receiver cannot gain by replacing their entire randomized policy. -/
@[expose]
def IsReceiverBestResponse (μ : StdSimplex ℝ Ω) (σ : Experiment Ω M) (ρ : Experiment M A) : Prop :=
  ∀ ρ', G.receiverPolicyPayoff μ σ ρ' ≤ G.receiverPolicyPayoff μ σ ρ

/-- A finite nonempty action space guarantees a best action at every belief. -/
theorem exists_isBestResponse [Finite A] [Nonempty A] (μ : StdSimplex ℝ Ω) :
    ∃ a, G.IsBestResponse μ a :=
  Finite.exists_max fun a => μ.iConvexComb fun ω => G.receiverPayoff ω a

variable {μ : StdSimplex ℝ Ω} {σ : Experiment Ω M} {ρ : Experiment M A} {q : M → StdSimplex ℝ Ω}

/-- Evaluate the sender payoff by averaging the payoff at each posterior and reply
lottery over reached messages. -/
theorem senderPolicyPayoff_eq_of_isPosterior (hq : Experiment.IsPosterior μ σ q)
    (ρ : Experiment M A) :
    G.senderPolicyPayoff μ σ ρ = (μ.iConvexComb σ).iConvexComb fun m =>
      (ρ m).iConvexComb fun a => (q m).iConvexComb fun ω => G.senderPayoff ω a := by
  conv_lhs => simp only [senderPolicyPayoff, Experiment.postprocess, ← iConvexComb_assoc]
  rw [← hq.iConvexComb_iConvexComb fun ω m => (ρ m).iConvexComb (G.senderPayoff ω)]
  exact iConvexComb_congr fun m _ => iConvexComb_comm (q m) (ρ m) G.senderPayoff

/-- Compute the receiver payoff by averaging posterior payoffs over the observed messages. -/
theorem receiverPolicyPayoff_eq_of_isPosterior (hq : Experiment.IsPosterior μ σ q)
    (ρ : Experiment M A) :
    G.receiverPolicyPayoff μ σ ρ = (μ.iConvexComb σ).iConvexComb fun m =>
      (ρ m).iConvexComb fun a => (q m).iConvexComb fun ω => G.receiverPayoff ω a := by
  conv_lhs => simp only [receiverPolicyPayoff, Experiment.postprocess, ← iConvexComb_assoc]
  rw [← hq.iConvexComb_iConvexComb fun ω m => (ρ m).iConvexComb (G.receiverPayoff ω)]
  exact iConvexComb_congr fun m _ => iConvexComb_comm (q m) (ρ m) G.receiverPayoff

/-- Only reached messages constrain the receiver. At each one, the receiver may mix over
posterior best actions.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorems 5.18 and 7.45,
adapted to a single receiver decision with finitely supported laws. -/
theorem isReceiverBestResponse_iff_of_isPosterior (hq : Experiment.IsPosterior μ σ q) :
    G.IsReceiverBestResponse μ σ ρ ↔ ∀ m ∈ (μ.iConvexComb σ).weights.support,
      ∀ a ∈ (ρ m).weights.support, G.IsBestResponse (q m) a := by
  simp_rw [IsReceiverBestResponse, G.receiverPolicyPayoff_eq_of_isPosterior hq]
  exact iConvexComb_iConvexComb_max_iff (μ.iConvexComb σ) ρ
    (fun m a => (q m).iConvexComb fun ω => G.receiverPayoff ω a)

/-- Check a stochastic rule without constructing posteriors. For each message, every action
in the support of the reply must maximize the weighted payoff. -/
theorem isReceiverBestResponse_iff :
    G.IsReceiverBestResponse μ σ ρ ↔ ∀ m, ∀ a ∈ (ρ m).weights.support, ∀ b,
      (μ.iConvexComb fun ω => (σ ω).weights m * G.receiverPayoff ω b) ≤
        μ.iConvexComb fun ω => (σ ω).weights m * G.receiverPayoff ω a := by
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  rw [G.isReceiverBestResponse_iff_of_isPosterior hq]
  constructor
  · intro h m a ha b
    rw [← hq, ← hq]
    by_cases hm : (μ.iConvexComb σ).weights m = 0
    · simp [hm]
    exact mul_le_mul_of_nonneg_left (h m (Finsupp.mem_support_iff.mpr hm) a ha b)
      (StdSimplex.weights_nonneg _)
  · intro h m hm a ha b
    have hab := h m a ha b
    rw [← hq, ← hq] at hab
    exact le_of_mul_le_mul_left hab
      (((μ.iConvexComb σ).weights_nonneg m).lt_of_ne' (Finsupp.mem_support_iff.mp hm))

@[simp]
theorem isReceiverBestResponse_deterministic_iff {δ : M → A} :
    G.IsReceiverBestResponse μ σ (.deterministic δ) ↔ G.IsOptimalRule μ σ δ := by
  rw [G.isReceiverBestResponse_iff]
  simp [Experiment.deterministic, IsOptimalRule]

/-- Strict weighted comparisons at every label determine the entire best reply,
even among randomized policies. If two actions are available, strictness implies
that every label is reached. -/
theorem isReceiverBestResponse_iff_of_strict {δ : M → A}
    (hδ : ∀ m a, a ≠ δ m →
      (μ.iConvexComb fun ω => (σ ω).weights m * G.receiverPayoff ω a) <
        μ.iConvexComb fun ω => (σ ω).weights m * G.receiverPayoff ω (δ m)) :
    G.IsReceiverBestResponse μ σ ρ ↔ ρ = .deterministic δ := by
  constructor
  · intro h
    funext m
    exact eq_single_iff_forall_mem_support.mpr fun a ha =>
      by_contra fun hne => (hδ m a hne).not_ge (G.isReceiverBestResponse_iff.mp h m a ha (δ m))
  · rintro rfl
    apply G.isReceiverBestResponse_deterministic_iff.mpr
    intro m a
    by_cases ha : a = δ m
    · rw [ha]
    exact (hδ m a ha).le

/-- A deterministic rule needs to be a posterior best response only at reached messages. -/
theorem isOptimalRule_iff_of_isPosterior (hq : Experiment.IsPosterior μ σ q) {δ : M → A} :
    G.IsOptimalRule μ σ δ ↔ ∀ m ∈ (μ.iConvexComb σ).weights.support,
      G.IsBestResponse (q m) (δ m) := by
  rw [← G.isReceiverBestResponse_deterministic_iff, G.isReceiverBestResponse_iff_of_isPosterior hq]
  simp [Experiment.deterministic]

variable {G}

/-- An optimal randomized reply can be sampled before sending the message. Following the
recommended action is then optimal since any deviation could be simulated after the original
reply. This uses only receiver optimality.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Proposition 1, direct
recommendations extended to randomized best responses. -/
theorem IsReceiverBestResponse.isOptimalRule (h : G.IsReceiverBestResponse μ σ ρ) :
    G.IsOptimalRule μ (σ.postprocess ρ) id := by
  rw [← G.isReceiverBestResponse_deterministic_iff]
  intro δ
  simpa only [receiverPolicyPayoff, Experiment.postprocess_assoc, Experiment.postprocess_id]
    using h (ρ.postprocess δ)

/-- If the receiver best responds a second time after seeing the recommended
action, the composed policy is still a best response to the original experiment. -/
theorem IsReceiverBestResponse.postprocess (h : G.IsReceiverBestResponse μ σ ρ)
    {κ : Experiment A A} (hκ : G.IsReceiverBestResponse μ (σ.postprocess ρ) κ) :
    G.IsReceiverBestResponse μ σ (ρ.postprocess κ) := by
  intro δ
  refine (h δ).trans ?_
  simpa only [receiverPolicyPayoff, Experiment.postprocess_id, Experiment.postprocess_assoc]
    using hκ (.deterministic id)

/-- Announcing a deterministic best response directly gives an obedient recommendation.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Proposition 1. -/
theorem IsOptimalRule.postprocess {δ : M → A} (hδ : G.IsOptimalRule μ σ δ) :
    G.IsOptimalRule μ (σ.postprocess (.deterministic δ)) id :=
  (G.isReceiverBestResponse_deterministic_iff.mpr hδ).isOptimalRule

end

end GameTheoryLib.SenderReceiverGame
