module

public import GameTheoryLib.Information.Communication.CheapTalkEquilibrium
public import Mathlib.Analysis.InnerProductSpace.Basic

import GameTheoryLib.Information.Communication.CheapTalkSplitting
import GameTheoryLib.MathlibExtras.SquaredLoss
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Quadratic sender–receiver games

The receiver estimates a source `x` and the sender wants the estimate shifted by a
constant `b`. This sign agrees with the biased advice example. The bias in equations
(18.2) and (18.7) of Yüksel & Başar is `-b` in this convention.

The nearest feasible action to the posterior mean is optimal. With unrestricted actions
this pins down the whole reply law on path, even if the policies allow randomization.
The payoff identity needs only receiver optimality. Separating the action regions also
uses the sender's incentives.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras
open scoped RealInnerProductSpace

variable {Ω M A E : Type*} [NormedAddCommGroup E]

/-- Quadratic preferences on a menu `y` of feasible actions. The sender targets `x + b`
and the receiver targets `x`. Different choices may give the same action. -/
@[expose]
noncomputable def quadraticOn (x : Ω → E) (y : A → E) (b : E) : SenderReceiverGame Ω A where
  senderPayoff ω a := -‖x ω + b - y a‖ ^ 2
  receiverPayoff ω a := -‖x ω - y a‖ ^ 2

/-- Quadratic preferences with unrestricted actions and sender ideal point `x + b`.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2, equations (18.2), (18.7) and (18.8), with negated costs and bias. -/
@[expose]
noncomputable def quadratic (x : Ω → E) (b : E) : SenderReceiverGame Ω E :=
  quadraticOn x id b

variable [InnerProductSpace ℝ E] {x : Ω → E} {b : E} {μ : StdSimplex ℝ Ω}
  {σ : Experiment Ω M} {ρ : Experiment M E} {q : M → StdSimplex ℝ Ω}

section Mean

variable [ConvexSpace ℝ E] [IsModuleConvexSpace ℝ E]

/-- For a restricted menu the receiver chooses any nearest point to the mean. -/
theorem isBestResponse_quadraticOn_iff {y : A → E} {a : A} :
    (quadraticOn x y b).IsBestResponse μ a ↔
      ∀ c, ‖μ.iConvexComb x - y a‖ ≤ ‖μ.iConvexComb x - y c‖ := by
  unfold IsBestResponse
  refine forall_congr' fun c => ?_
  simp only [quadraticOn, iConvexComb_neg, neg_le_neg_iff]
  rw [iConvexComb_norm_sub_sq μ x (y a), iConvexComb_norm_sub_sq μ x (y c),
    add_le_add_iff_left, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- With all actions available the receiver's unique best action is the mean. -/
theorem isBestResponse_quadratic_iff {a : E} :
    (quadratic x b).IsBestResponse μ a ↔ a = μ.iConvexComb x := by
  rw [quadratic, isBestResponse_quadraticOn_iff]
  constructor
  · intro h
    symm
    simpa [sub_eq_zero] using h (μ.iConvexComb x)
  · rintro rfl c
    simp

/-- At every reached message the reply law is the point mass at the posterior mean.
Unused replies remain unrestricted by receiver optimality.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, proof of Theorem 18.2.2, for finitely supported laws. -/
theorem isReceiverBestResponse_quadratic_iff (hq : Experiment.IsPosterior μ σ q) :
    (quadratic x b).IsReceiverBestResponse μ σ ρ ↔
      ∀ m ∈ (μ.iConvexComb σ).weights.support, ρ m = .single ((q m).iConvexComb x) := by
  simp_rw [isReceiverBestResponse_iff_of_isPosterior _ hq, isBestResponse_quadratic_iff,
    eq_single_iff_forall_mem_support]

/-- Any law of uninformative messages supports babbling at the prior mean. -/
theorem isCheapTalkEquilibrium_quadratic_const (x : Ω → E) (b : E) (μ : StdSimplex ℝ Ω)
    (ν : StdSimplex ℝ M) :
    (quadratic x b).IsCheapTalkEquilibrium μ (fun _ => ν) (fun _ => .single (μ.iConvexComb x)) :=
  (isBestResponse_quadratic_iff.mpr rfl).isCheapTalkEquilibrium ν

private theorem sender_average (x : Ω → E) (b a : E) (p : StdSimplex ℝ Ω) :
    (p.iConvexComb fun ω => (quadratic x b).senderPayoff ω a) =
      (p.iConvexComb fun ω => (quadratic x b).receiverPayoff ω (p.iConvexComb x)) -
        ‖p.iConvexComb x + b - a‖ ^ 2 := by
  have he (z : E) : z + b - a = z - (a - b) := by abel
  simp only [quadratic, quadraticOn, id_eq, he, iConvexComb_neg]
  rw [iConvexComb_norm_sub_sq p x (a - b), neg_add, ← sub_eq_add_neg]

end Mean

/-- For every experiment and best reply, the sender bears exactly the receiver's
mean squared error plus the squared bias. No sender incentive constraint is needed.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.3, proof of Theorem 18.2.16, orthogonality identity. -/
theorem IsReceiverBestResponse.quadratic_payoff_eq
    (h : (quadratic x b).IsReceiverBestResponse μ σ ρ) :
    (quadratic x b).senderPolicyPayoff μ σ ρ =
      (quadratic x b).receiverPolicyPayoff μ σ ρ - ‖b‖ ^ 2 := by
  let : ConvexSpace ℝ E := .ofModule
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  rw [senderPolicyPayoff_eq_of_isPosterior _ hq, receiverPolicyPayoff_eq_of_isPosterior _ hq,
    ← iConvexComb_const (μ.iConvexComb σ) (‖b‖ ^ 2), ← iConvexComb_sub]
  refine iConvexComb_congr fun m hm => ?_
  rw [isReceiverBestResponse_quadratic_iff hq |>.mp h m (Finsupp.mem_support_iff.mpr hm),
    iConvexComb_single, iConvexComb_single, sender_average, add_sub_cancel_left]

omit [InnerProductSpace ℝ E] in
/-- Quadratic receiver payoff is nonpositive under any pair of policies. -/
theorem quadratic_receiverPolicyPayoff_nonpos (x : Ω → E) (b : E) (μ : StdSimplex ℝ Ω)
    (σ : Experiment Ω M) (ρ : Experiment M E) :
    (quadratic x b).receiverPolicyPayoff μ σ ρ ≤ 0 := by
  unfold receiverPolicyPayoff
  refine (iConvexComb_mono (g := fun _ => 0) fun ω _ => ?_).trans_eq (iConvexComb_const μ _)
  exact (iConvexComb_mono (g := fun _ => 0) fun a _ =>
    neg_nonpos.mpr (sq_nonneg ‖x ω - a‖)).trans_eq (iConvexComb_const _ _)

omit [InnerProductSpace ℝ E] in
/-- The receiver incurs no loss exactly when the action recovers the source on the
prior support. This need not identify the underlying state if `x` is many-to-one. -/
theorem quadratic_receiverPolicyPayoff_eq_zero_iff :
    (quadratic x b).receiverPolicyPayoff μ σ ρ = 0 ↔
      ∀ ω ∈ μ.weights.support, σ.postprocess ρ ω = .single (x ω) := by
  have h (ω : Ω) (a : E) : (quadratic x b).receiverPayoff ω a ≤ 0 :=
    neg_nonpos.mpr (sq_nonneg ‖x ω - a‖)
  unfold receiverPolicyPayoff
  rw [iConvexComb_eq_zero_iff_of_nonpos μ (fun ω _ =>
    (iConvexComb_mono (g := fun _ => 0) fun a _ => h ω a).trans_eq (iConvexComb_const _ _))]
  refine forall_congr' fun ω => forall_congr' fun _ => ?_
  rw [iConvexComb_eq_zero_iff_of_nonpos _ (fun a _ => h ω a), eq_single_iff_forall_mem_support]
  simp [quadratic, quadraticOn, sub_eq_zero, eq_comm]

/-- Even a sender choosing the experiment cannot improve on the cost of the bias
against a best response. -/
theorem IsReceiverBestResponse.quadratic_payoff_le
    (h : (quadratic x b).IsReceiverBestResponse μ σ ρ) :
    (quadratic x b).senderPolicyPayoff μ σ ρ ≤ -‖b‖ ^ 2 := by
  rw [h.quadratic_payoff_eq, ← zero_sub]
  exact sub_le_sub_right (quadratic_receiverPolicyPayoff_nonpos ..) _

/-- Against a best reply the upper bound identifies the recovered source.
Several message policies can attain it.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.3, Theorem 18.2.16, outcome characterization for finite support. -/
theorem IsReceiverBestResponse.quadratic_payoff_eq_iff
    (h : (quadratic x b).IsReceiverBestResponse μ σ ρ) :
    (quadratic x b).senderPolicyPayoff μ σ ρ = -‖b‖ ^ 2 ↔
      ∀ ω ∈ μ.weights.support, σ.postprocess ρ ω = .single (x ω) := by
  rw [h.quadratic_payoff_eq, ← zero_sub, sub_left_inj, quadratic_receiverPolicyPayoff_eq_zero_iff]

variable {ω : Ω} {u v : E}

/-- An action occurs with positive probability exactly when it is a reached posterior mean. -/
theorem IsReceiverBestResponse.quadratic_mem_iff [ConvexSpace ℝ E] [IsModuleConvexSpace ℝ E]
    (h : (quadratic x b).IsReceiverBestResponse μ σ ρ) (hq : Experiment.IsPosterior μ σ q) :
    u ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support ↔
      ∃ m ∈ (μ.iConvexComb σ).weights.support, u = (q m).iConvexComb x := by
  unfold Experiment.postprocess
  rw [iConvexComb_assoc, mem_support_iConvexComb_iff]
  refine exists_congr fun m => and_congr_right fun hm => ?_
  rw [isReceiverBestResponse_quadratic_iff hq |>.mp h m hm]
  simp

/-- Each action induced at a possible state beats every other reached action for that
sender type. The comparison uses the fact that reached replies are deterministic. -/
theorem IsCheapTalkEquilibrium.quadratic_prefer
    (h : (quadratic x b).IsCheapTalkEquilibrium μ σ ρ) (hω : ω ∈ μ.weights.support)
    (hu : u ∈ (σ.postprocess ρ ω).weights.support)
    (hv : v ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support) :
    (quadratic x b).senderPayoff ω v ≤ (quadratic x b).senderPayoff ω u := by
  let : ConvexSpace ℝ E := .ofModule
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  have hr := (isReceiverBestResponse_quadratic_iff hq).mp h.2
  obtain ⟨m, hm, ha⟩ := mem_support_iConvexComb_iff.mp hu
  obtain ⟨n, hn, rfl⟩ := (h.2.quadratic_mem_iff hq).mp hv
  have he := hr m (mem_support_iConvexComb_iff.mpr ⟨ω, hω, hm⟩)
  have he' := eq_single_iff_forall_mem_support.mp he u ha
  have hs := (isSenderBestResponse_iff _).mp h.1 ω hω m hm n
  rwa [hr n hn, he, ← he', iConvexComb_single, iConvexComb_single] at hs

/-- The lower-cost region for `u` is the closed half-space on its side of the
shifted perpendicular bisector of `u` and `v`. The two sides can meet at a tie.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.2, Lemma 18.2.1(ii), with the corrected orientation of (18.10). -/
theorem IsCheapTalkEquilibrium.quadratic_halfspace
    (h : (quadratic x b).IsCheapTalkEquilibrium μ σ ρ) (hω : ω ∈ μ.weights.support)
    (hu : u ∈ (σ.postprocess ρ ω).weights.support)
    (hv : v ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support) :
    2 * ⟪x ω + b - u, v - u⟫ ≤ ‖v - u‖ ^ 2 := by
  have hs : -‖x ω + b - v‖ ^ 2 ≤ -‖x ω + b - u‖ ^ 2 := h.quadratic_prefer hω hu hv
  rw [← sub_sub_sub_cancel_right (x ω + b) v u, norm_sub_sq_real] at hs
  linarith

private theorem projected_bias_le (h : (quadratic x b).IsCheapTalkEquilibrium μ σ ρ)
    (hu : u ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support)
    (hv : v ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support) :
    2 * ⟪b, v - u⟫ ≤ ‖v - u‖ ^ 2 := by
  let : ConvexSpace ℝ E := .ofModule
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  obtain ⟨m, hm, rfl⟩ := (h.2.quadratic_mem_iff hq).mp hu
  have hr := (isReceiverBestResponse_quadratic_iff hq).mp h.2 m hm
  have hi : ∀ ω ∈ (q m).weights.support, 2 * ⟪x ω + b - (q m).iConvexComb x,
      v - (q m).iConvexComb x⟫ ≤ ‖v - (q m).iConvexComb x‖ ^ 2 := by
    intro ω hω
    obtain ⟨hp, hs⟩ := hq.mem_support_iff.mp ⟨hm, hω⟩
    exact h.quadratic_halfspace hp (mem_support_iConvexComb_iff.mpr
      ⟨m, hs, by simp [hr]⟩) hv
  have havg := iConvexComb_mono (p := q m) (g := fun _ => ‖v - (q m).iConvexComb x‖ ^ 2) hi
  simp only [inner_sub_left, inner_add_left, iConvexComb_const_mul, iConvexComb_sub,
    iConvexComb_add, iConvexComb_inner, iConvexComb_const, add_sub_cancel_left] at havg
  exact havg

/-- The displacement of two reached actions bounds the bias projected onto that
displacement. The conclusion also holds for repeated actions and zero bias.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.2, Lemma 18.2.1(i), equation (18.9), for finitely supported laws. -/
theorem IsCheapTalkEquilibrium.quadratic_projected_bias_le
    (h : (quadratic x b).IsCheapTalkEquilibrium μ σ ρ)
    (hu : u ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support)
    (hv : v ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support) :
    2 * |⟪b, v - u⟫| ≤ ‖v - u‖ ^ 2 := by
  rw [← abs_of_pos (show (0 : ℝ) < 2 by norm_num), ← abs_mul, abs_le]
  refine ⟨?_, projected_bias_le h hu hv⟩
  have h' := projected_bias_le h hv hu
  rw [norm_sub_rev, ← neg_sub v u, inner_neg_right] at h'
  linarith

end

end GameTheoryLib.SenderReceiverGame
