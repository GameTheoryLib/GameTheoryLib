module

public import GameTheoryLib.Information.Communication.BestResponse

import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Cheap-talk equilibrium

Neither player can gain by changing their policy. The sender compares all messages at
positive-prior states. The receiver compares all actions at reached messages. Thus a reply
at an unused message can deter or invite a sender deviation.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω A M : Type*} (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)

/-- The sender cannot gain by replacing the entire randomized message policy. -/
@[expose]
def IsSenderBestResponse (σ : Experiment Ω M) (ρ : Experiment M A) : Prop :=
  ∀ σ', G.senderPolicyPayoff μ σ' ρ ≤ G.senderPolicyPayoff μ σ ρ

/-- Nash equilibrium in the two stochastic policies. The sender knows the state and the
receiver sees only the message.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, equation (18.1), with maximized payoffs. -/
@[expose]
def IsCheapTalkEquilibrium (σ : Experiment Ω M) (ρ : Experiment M A) : Prop :=
  G.IsSenderBestResponse μ σ ρ ∧ G.IsReceiverBestResponse μ σ ρ

variable {μ} {σ : Experiment Ω M} {ρ : Experiment M A}

/-- In each positive-prior state, every message used by the sender must maximize the
expected payoff from the reply. Alternatives include messages unused in all states.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorems 5.18 and 9.53,
applying the single-type deviation argument on the support of the prior. -/
theorem isSenderBestResponse_iff :
    G.IsSenderBestResponse μ σ ρ ↔ ∀ ω ∈ μ.weights.support,
      ∀ m ∈ (σ ω).weights.support, ∀ m',
        (ρ m').iConvexComb (G.senderPayoff ω) ≤ (ρ m).iConvexComb (G.senderPayoff ω) := by
  simp only [IsSenderBestResponse, senderPolicyPayoff, Experiment.postprocess, ← iConvexComb_assoc]
  exact iConvexComb_iConvexComb_max_iff μ σ fun ω m => (ρ m).iConvexComb (G.senderPayoff ω)

/-- Test equilibrium by comparing individual messages and actions without choosing posteriors.
At unused messages the two weighted receiver payoffs are zero. -/
theorem isCheapTalkEquilibrium_iff :
    G.IsCheapTalkEquilibrium μ σ ρ ↔
      (∀ ω ∈ μ.weights.support, ∀ m ∈ (σ ω).weights.support, ∀ m',
        (ρ m').iConvexComb (G.senderPayoff ω) ≤ (ρ m).iConvexComb (G.senderPayoff ω)) ∧
      ∀ m, ∀ a ∈ (ρ m).weights.support, ∀ b,
        (μ.iConvexComb fun ω => (σ ω).weights m * G.receiverPayoff ω b) ≤
          μ.iConvexComb fun ω => (σ ω).weights m * G.receiverPayoff ω a :=
  and_congr G.isSenderBestResponse_iff G.isReceiverBestResponse_iff

/-- With posterior beliefs in hand, the receiver need only optimize at reached messages.
The sender can still deviate to any message.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorems 7.44–7.45,
specialized to one decision per player and finitely supported laws. -/
theorem isCheapTalkEquilibrium_iff_of_isPosterior {q : M → StdSimplex ℝ Ω}
    (hq : Experiment.IsPosterior μ σ q) :
    G.IsCheapTalkEquilibrium μ σ ρ ↔
      (∀ ω ∈ μ.weights.support, ∀ m ∈ (σ ω).weights.support, ∀ m',
        (ρ m').iConvexComb (G.senderPayoff ω) ≤ (ρ m).iConvexComb (G.senderPayoff ω)) ∧
      ∀ m ∈ (μ.iConvexComb σ).weights.support, ∀ a ∈ (ρ m).weights.support,
        G.IsBestResponse (q m) a :=
  and_congr G.isSenderBestResponse_iff (G.isReceiverBestResponse_iff_of_isPosterior hq)

/-- With a deterministic reply, the sender compares the actions prescribed by the rule. -/
theorem isCheapTalkEquilibrium_deterministic_iff {r : M → A} :
    G.IsCheapTalkEquilibrium μ σ (.deterministic r) ↔
      (∀ ω ∈ μ.weights.support, ∀ m ∈ (σ ω).weights.support, ∀ m',
        G.senderPayoff ω (r m') ≤ G.senderPayoff ω (r m)) ∧ G.IsOptimalRule μ σ r := by
  rw [IsCheapTalkEquilibrium, G.isSenderBestResponse_iff,
    G.isReceiverBestResponse_deterministic_iff]
  simp only [Experiment.deterministic, iConvexComb_single]

variable {G}

/-- Any single message earns at most the sender's conditional equilibrium payoff at a
positive-prior state. This only requires a sender best response. -/
theorem IsSenderBestResponse.payoff_le (h : G.IsSenderBestResponse μ σ ρ) {ω : Ω}
    (hω : ω ∈ μ.weights.support) (m : M) :
    (ρ m).iConvexComb (G.senderPayoff ω) ≤
      (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω) := by
  rw [Experiment.postprocess, ← iConvexComb_assoc]
  exact (iConvexComb_const (σ ω) _).symm.le.trans
    (iConvexComb_mono fun m' hm' => (G.isSenderBestResponse_iff.mp h) ω hω m' hm' m)

/-- A sender best responds before learning the state exactly when no alternative message
lottery improves the conditional payoff in any state of positive prior probability.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 9.53, adapted to
the sender's decision with a finitely supported prior. -/
theorem isSenderBestResponse_iff_interim (G : SenderReceiverGame Ω A) :
    G.IsSenderBestResponse μ σ ρ ↔ ∀ ω ∈ μ.weights.support, ∀ ν : StdSimplex ℝ M,
      (ν.iConvexComb ρ).iConvexComb (G.senderPayoff ω) ≤
        (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω) := by
  constructor
  · intro h ω hω ν
    rw [← iConvexComb_assoc]
    exact (iConvexComb_mono fun m _ => h.payoff_le hω m).trans (iConvexComb_const ν _).le
  · exact fun h σ' => iConvexComb_mono fun ω hω => h ω hω (σ' ω)

/-- Every message used at a positive-prior state earns the same conditional sender payoff.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 5.18, applied at a
single sender type. -/
theorem IsSenderBestResponse.payoff_eq (h : G.IsSenderBestResponse μ σ ρ) {ω : Ω}
    (hω : ω ∈ μ.weights.support) {m : M} (hm : m ∈ (σ ω).weights.support) :
    (ρ m).iConvexComb (G.senderPayoff ω) =
      (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω) := by
  refine (h.payoff_le hω m).antisymm ?_
  rw [Experiment.postprocess, ← iConvexComb_assoc]
  exact (iConvexComb_mono fun m' _ => (G.isSenderBestResponse_iff.mp h) ω hω m hm m').trans
    (iConvexComb_const (σ ω) _).le

/-- Sending the sampled action directly preserves receiver optimality. The resulting pair
is a cheap-talk equilibrium exactly when each recommended action also maximizes the sender's
payoff among all actions at every positive-prior state where it is recommended. -/
theorem IsReceiverBestResponse.isCheapTalkEquilibrium_postprocess_iff
    (h : G.IsReceiverBestResponse μ σ ρ) :
    G.IsCheapTalkEquilibrium μ (σ.postprocess ρ) (.deterministic id) ↔
      ∀ ω ∈ μ.weights.support, ∀ a ∈ (σ.postprocess ρ ω).weights.support, ∀ b,
        G.senderPayoff ω b ≤ G.senderPayoff ω a := by
  rw [G.isCheapTalkEquilibrium_deterministic_iff, and_iff_left h.isOptimalRule]
  rfl

variable (G μ)

/-- Babbling with a randomized constant reply is an equilibrium exactly when the receiver
mixes over best actions at the prior.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, Proposition 18.1.1, specialized to constant policies. -/
theorem isCheapTalkEquilibrium_const_iff (ν : StdSimplex ℝ M) (p : StdSimplex ℝ A) :
    G.IsCheapTalkEquilibrium μ (fun _ => ν) (fun _ => p) ↔
      ∀ a ∈ p.weights.support, G.IsBestResponse μ a := by
  have hq : Experiment.IsPosterior μ (fun _ => ν) (fun _ => μ) := by
    intro m f
    rw [iConvexComb_const, iConvexComb_const_mul]
  rw [G.isCheapTalkEquilibrium_iff_of_isPosterior hq]
  simp only [iConvexComb_const, le_refl, implies_true, true_and]
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr ν.weights_ne_zero
  exact ⟨fun h => h m hm, fun h _ _ => h⟩

variable {G μ}

/-- **Babbling.** A state-independent message and a constant prior-optimal reply form an
equilibrium.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, Definition and Proposition 18.1.1, given a prior best action. -/
theorem IsBestResponse.isCheapTalkEquilibrium {a : A} (ha : G.IsBestResponse μ a)
    (ν : StdSimplex ℝ M) :
    G.IsCheapTalkEquilibrium μ (fun _ : Ω => ν) (fun _ : M => .single a) := by
  simpa [G.isCheapTalkEquilibrium_const_iff] using ha

/-- Finite nonempty actions guarantee a prior best action, so every nonempty message
space admits a cheap-talk equilibrium.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, Proposition 18.1.1, for finite nonempty actions. -/
theorem exists_isCheapTalkEquilibrium (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω)
    [Finite A] [Nonempty A] [Nonempty M] :
    ∃ (σ : Experiment Ω M) (ρ : Experiment M A), G.IsCheapTalkEquilibrium μ σ ρ := by
  obtain ⟨a, ha⟩ := G.exists_isBestResponse μ
  exact ⟨_, _, ha.isCheapTalkEquilibrium (.single (Classical.arbitrary M))⟩

/-- An optimal deterministic reply supports equilibrium if every message used in a
positive-prior state gives the sender at least as much as any alternative message. -/
theorem IsOptimalRule.isCheapTalkEquilibrium {r : M → A}
    (hr : G.IsOptimalRule μ σ r)
    (hσ : ∀ ω, μ.weights ω ≠ 0 → ∀ m m', (σ ω).weights m ≠ 0 →
      G.senderPayoff ω (r m') ≤ G.senderPayoff ω (r m)) :
    G.IsCheapTalkEquilibrium μ σ (.deterministic r) := by
  refine G.isCheapTalkEquilibrium_deterministic_iff.mpr ⟨fun ω hω m hm m' => ?_, hr⟩
  exact hσ ω (Finsupp.mem_support_iff.mp hω) m m' (Finsupp.mem_support_iff.mp hm)

/-- If only the receiver's sampled action were announced, it would be optimal to follow it. -/
theorem IsCheapTalkEquilibrium.isOptimalRule (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    G.IsOptimalRule μ (σ.postprocess ρ) id :=
  h.2.isOptimalRule

end

end GameTheoryLib.SenderReceiverGame
