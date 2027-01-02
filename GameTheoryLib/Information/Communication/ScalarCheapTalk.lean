module

public import GameTheoryLib.Information.Communication.Quadratic

import GameTheoryLib.MathlibExtras.FinsetSpacing
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith

/-!
# Scalar quadratic cheap talk

Distinct actions sort the source values into ordered regions. A type may use both
actions at a threshold. We count the actions that occur, since many message labels
can induce one action. All statements concern states of positive prior probability.

The sender's ideal point is `x + b`, so the threshold is the midpoint minus `b`.
The opposite bias convention in Yüksel & Başar gives the midpoint plus their bias.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω M : Type*} {x : Ω → ℝ} {b : ℝ} {μ : StdSimplex ℝ Ω} {σ : Experiment Ω M}
  {ρ : Experiment M ℝ} {ω ω' : Ω} {u v : ℝ}

/-- The weighted mean equation checks a proposed rule without constructing posteriors
or dividing by a message probability. At unused labels both sides vanish. -/
theorem isOptimalRule_quadratic_iff {r : M → ℝ} :
    (quadratic x b).IsOptimalRule μ σ r ↔
      ∀ m, (μ.iConvexComb σ).weights m * r m =
        μ.iConvexComb fun ω => (σ ω).weights m * x ω := by
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  simp_rw [isOptimalRule_iff_of_isPosterior _ hq, isBestResponse_quadratic_iff]
  refine forall_congr' fun m => ?_
  rw [← hq m x, Finsupp.mem_support_iff]
  by_cases hm : (μ.iConvexComb σ).weights m = 0
  · simp [hm]
  simp [hm]

/-- The lower action is weakly preferred exactly below or at the shifted midpoint.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, equation (18.3), with reversed bias convention. -/
theorem quadratic_prefer_lower_iff (huv : u < v) :
    (quadratic x b).senderPayoff ω v ≤ (quadratic x b).senderPayoff ω u ↔
      x ω + b ≤ (u + v) / 2 := by
  simp only [quadratic, quadraticOn, id_eq, Real.norm_eq_abs, sq_abs]
  conv_rhs => rw [← mul_le_mul_iff_right₀ (sub_pos.mpr huv)]
  constructor <;> intro h <;> linarith

/-- The upper action is weakly preferred exactly above or at the shifted midpoint. -/
theorem quadratic_prefer_upper_iff (huv : u < v) :
    (quadratic x b).senderPayoff ω u ≤ (quadratic x b).senderPayoff ω v ↔
      (u + v) / 2 ≤ x ω + b := by
  simp only [quadratic, quadraticOn, id_eq, Real.norm_eq_abs, sq_abs]
  conv_rhs => rw [← mul_le_mul_iff_right₀ (sub_pos.mpr huv)]
  constructor <;> intro h <;> linarith

namespace IsCheapTalkEquilibrium

variable (h : (quadratic x b).IsCheapTalkEquilibrium μ σ ρ)

include h

/-- Each pair of ordered reached actions gives a weak cutoff on both sides. -/
theorem quadratic_cutoff (hω : ω ∈ μ.weights.support) (hω' : ω' ∈ μ.weights.support)
    (hu : u ∈ (σ.postprocess ρ ω).weights.support)
    (hv : v ∈ (σ.postprocess ρ ω').weights.support) (huv : u < v) :
    x ω + b ≤ (u + v) / 2 ∧ (u + v) / 2 ≤ x ω' + b :=
  ⟨(quadratic_prefer_lower_iff huv).mp
    (h.quadratic_prefer hω hu (mem_support_iConvexComb_iff.mpr ⟨ω', hω', hv⟩)),
   (quadratic_prefer_upper_iff huv).mp
    (h.quadratic_prefer hω' hv (mem_support_iConvexComb_iff.mpr ⟨ω, hω, hu⟩))⟩

/-- With strictly ordered source values, every induced action at the lower type is
at most every induced action at the higher type. -/
theorem quadratic_mono (hω : ω ∈ μ.weights.support) (hω' : ω' ∈ μ.weights.support)
    (hu : u ∈ (σ.postprocess ρ ω).weights.support)
    (hv : v ∈ (σ.postprocess ρ ω').weights.support) (hlt : x ω < x ω') : u ≤ v := by
  by_contra! hgt
  obtain ⟨hl, hr⟩ := h.quadratic_cutoff hω' hω hv hu hgt
  linarith

/-- Between two source values that can induce the same action, every intermediate
type induces that action with certainty. This interval property is relative to the
source support and allows ties at the endpoints.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, Theorem 18.2.2, adapted to atoms and stochastic policies. -/
theorem quadratic_between {z : Ω} (hω : ω ∈ μ.weights.support) (hz : z ∈ μ.weights.support)
    (hω' : ω' ∈ μ.weights.support) (hu : u ∈ (σ.postprocess ρ ω).weights.support)
    (hu' : u ∈ (σ.postprocess ρ ω').weights.support) (hl : x ω < x z) (hr : x z < x ω') :
    σ.postprocess ρ z = .single u :=
  eq_single_iff_forall_mem_support.mpr fun _ hv =>
    (h.quadratic_mono hz hω' hv hu' hr).antisymm (h.quadratic_mono hω hz hu hv hl)

/-- A type can induce two different actions only at their exact indifference threshold. -/
theorem quadratic_tie (hω : ω ∈ μ.weights.support)
    (hu : u ∈ (σ.postprocess ρ ω).weights.support)
    (hv : v ∈ (σ.postprocess ρ ω).weights.support) (hne : u ≠ v) :
    x ω + b = (u + v) / 2 := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact le_antisymm_iff.mpr (h.quadratic_cutoff hω hω hu hv hlt)
  · rw [add_comm u v]
    exact le_antisymm_iff.mpr (h.quadratic_cutoff hω hω hv hu hgt)

/-- Even a randomized sender can induce at most two actions at any possible type. -/
theorem quadratic_card_le_two (hω : ω ∈ μ.weights.support) :
    (σ.postprocess ρ ω).weights.support.card ≤ 2 := by
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr (σ.postprocess ρ ω).weights_ne_zero
  refine (Finset.card_le_card (t := {a, 2 * (x ω + b) - a}) ?_).trans Finset.card_le_two
  intro c hc
  rw [Finset.mem_insert, Finset.mem_singleton]
  exact or_iff_not_imp_left.mpr fun hne => by linarith [h.quadratic_tie hω hc ha hne]

/-- Distinct reached actions differ by at least twice the absolute bias. Equality is
possible for sources with atoms.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.2, equation (18.9) and Remark 18.2.6, retaining the equality case. -/
theorem quadratic_spacing (hu : u ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support)
    (hv : v ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support) (huv : u < v) :
    2 * |b| ≤ v - u := by
  have hp := h.quadratic_projected_bias_le hu hv
  rw [Real.inner_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.mpr huv),
    ← mul_assoc, sq] at hp
  exact le_of_mul_le_mul_right hp (sub_pos.mpr huv)

/-- When the signed gap is exactly twice the bias, every source value inducing
`u` equals `u`. For positive bias this singles out the lower action, and for
negative bias it singles out the upper one. A boundary atom can have positive mass.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.2, Remark 18.2.6, singleton conclusion for distinct actions. -/
theorem quadratic_eq_of_tight_spacing (hω : ω ∈ μ.weights.support)
    (hu : u ∈ (σ.postprocess ρ ω).weights.support)
    (hv : v ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support)
    (hne : v ≠ u) (hgap : v - u = 2 * b) : x ω = u := by
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  obtain ⟨m, hm, ha⟩ := mem_support_iConvexComb_iff.mp hu
  obtain ⟨hreach, hpost⟩ := hq.mem_support_iff.mpr ⟨hω, hm⟩
  have hr := (isReceiverBestResponse_quadratic_iff hq).mp h.2 m hreach
  have hmean := (eq_single_iff_forall_mem_support.mp hr u ha).symm
  have hsign (z : Ω) (hz : z ∈ (q m).weights.support) : (v - u) * (x z - u) ≤ 0 := by
    obtain ⟨hp, hs⟩ := hq.mem_support_iff.mp ⟨hreach, hz⟩
    have hh := h.quadratic_halfspace hp (mem_support_iConvexComb_iff.mpr ⟨m, hs, ha⟩) hv
    rw [Real.inner_apply, Real.norm_eq_abs, sq_abs] at hh
    linarith [congrArg (fun t => (v - u) * t) hgap]
  have he : ((q m).iConvexComb fun z => (v - u) * (x z - u)) = 0 := by
    rw [iConvexComb_const_mul, iConvexComb_sub, iConvexComb_const, hmean, sub_self, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    ((iConvexComb_eq_zero_iff_of_nonpos (q m) hsign).mp he ω hpost)).resolve_left
      (sub_ne_zero.mpr hne))

end IsCheapTalkEquilibrium

variable {l r : ℝ}

/-- Every reached action lies in any closed interval containing the source on the
prior support. This only uses the receiver's best response. -/
theorem IsReceiverBestResponse.quadratic_mem_Icc
    (h : (quadratic x b).IsReceiverBestResponse μ σ ρ)
    (hx : ∀ ω ∈ μ.weights.support, x ω ∈ Set.Icc l r)
    (hu : u ∈ (μ.iConvexComb (σ.postprocess ρ)).weights.support) : u ∈ Set.Icc l r := by
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  obtain ⟨m, hm, rfl⟩ := (h.quadratic_mem_iff hq).mp hu
  have hb (ω : Ω) (hω : ω ∈ (q m).weights.support) := hx ω (hq.support_subset hm hω)
  exact ⟨(iConvexComb_const (q m) l).symm.trans_le
      (iConvexComb_mono fun ω hω => (hb ω hω).1),
    (iConvexComb_mono fun ω hω => (hb ω hω).2).trans_eq (iConvexComb_const (q m) r)⟩

/-- The expected action equals the expected source, even with unused messages. -/
theorem IsReceiverBestResponse.quadratic_mean_eq
    (h : (quadratic x b).IsReceiverBestResponse μ σ ρ) :
    (μ.iConvexComb (σ.postprocess ρ)).iConvexComb id = μ.iConvexComb x := by
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ σ
  unfold Experiment.postprocess
  rw [iConvexComb_assoc, ← iConvexComb_assoc]
  calc
    _ = (μ.iConvexComb σ).iConvexComb fun m => (q m).iConvexComb x := by
      refine iConvexComb_congr fun m hm => ?_
      rw [(isReceiverBestResponse_quadratic_iff hq).mp h m (Finsupp.mem_support_iff.mpr hm),
        iConvexComb_single, id_eq]
    _ = _ := by rw [iConvexComb_assoc, hq.iConvexComb_eq]

/-- A bias-dependent bound on the number of distinct actions. It counts duplicate
message labels only once and needs no finiteness hypothesis on the alphabets. -/
theorem IsCheapTalkEquilibrium.quadratic_card_bound
    (h : (quadratic x b).IsCheapTalkEquilibrium μ σ ρ)
    (hx : ∀ ω ∈ μ.weights.support, x ω ∈ Set.Icc l r) :
    (((μ.iConvexComb (σ.postprocess ρ)).weights.support.card - 1 : ℕ) : ℝ) *
      (2 * |b|) ≤ r - l := by
  rw [← nsmul_eq_mul]
  exact card_sub_one_nsmul_le_sub (Finsupp.support_nonempty_iff.mpr
    (μ.iConvexComb (σ.postprocess ρ)).weights_ne_zero)
    (fun _ => h.2.quadratic_mem_Icc hx) fun _ ha _ hc => h.quadratic_spacing ha hc

/-- If twice the bias magnitude exceeds the source width, every possible type induces
the prior mean with certainty. Messages themselves may still convey information. -/
theorem IsCheapTalkEquilibrium.quadratic_pooling
    (h : (quadratic x b).IsCheapTalkEquilibrium μ σ ρ)
    (hx : ∀ ω ∈ μ.weights.support, x ω ∈ Set.Icc l r) (hwidth : r - l < 2 * |b|)
    (hω : ω ∈ μ.weights.support) : σ.postprocess ρ ω = .single (μ.iConvexComb x) := by
  let p := μ.iConvexComb (σ.postprocess ρ)
  have he {a c : ℝ} (ha : a ∈ p.weights.support) (hc : c ∈ p.weights.support) : c ≤ a := by
    by_contra! hlt
    exact hwidth.not_ge ((h.quadratic_spacing ha hc hlt).trans
      (sub_le_sub (h.2.quadratic_mem_Icc hx hc).2 (h.2.quadratic_mem_Icc hx ha).1))
  refine eq_single_iff_forall_mem_support.mpr fun a ha => ?_
  have hp : a ∈ p.weights.support := mem_support_iConvexComb_iff.mpr ⟨ω, hω, ha⟩
  have hs : p = .single a := eq_single_iff_forall_mem_support.mpr fun c hc =>
    (he hp hc).antisymm (he hc hp)
  rw [← h.2.quadratic_mean_eq, show μ.iConvexComb (σ.postprocess ρ) = _ from hs,
    iConvexComb_single, id_eq]

/-- Recovery in any equilibrium requires the source values themselves to satisfy
the same separation as the actions. It suffices to check positive-prior states. -/
theorem IsCheapTalkEquilibrium.quadratic_spacing_of_recovery
    (h : (quadratic x b).IsCheapTalkEquilibrium μ σ ρ)
    (he : ∀ ω ∈ μ.weights.support, σ.postprocess ρ ω = .single (x ω))
    (hω : ω ∈ μ.weights.support) (hω' : ω' ∈ μ.weights.support) (hlt : x ω < x ω') :
    2 * |b| ≤ x ω' - x ω :=
  h.quadratic_spacing (mem_support_iConvexComb_iff.mpr ⟨ω, hω, by simp [he ω hω]⟩)
    (mem_support_iConvexComb_iff.mpr ⟨ω', hω', by simp [he ω' hω']⟩) hlt

/-- If a code distinguishes the source values on the prior support, an equilibrium
recovering the source exists exactly when those values are separated by twice the
bias magnitude. For sufficiency use the code and copy a reached action at unused
labels. Necessity allows arbitrary randomized policies on the same alphabet. -/
theorem exists_quadratic_recovery_iff (code : Ω → M)
    (hc : ∀ ω ∈ μ.weights.support, ∀ z ∈ μ.weights.support, code ω = code z → x ω = x z) :
    (∃ (σ : Experiment Ω M) (ρ : Experiment M ℝ),
      (quadratic x b).IsCheapTalkEquilibrium μ σ ρ ∧
        ∀ ω ∈ μ.weights.support, σ.postprocess ρ ω = .single (x ω)) ↔
      ∀ ω ∈ μ.weights.support, ∀ z ∈ μ.weights.support, x ω < x z → 2 * |b| ≤ x z - x ω := by
  classical
  constructor
  · rintro ⟨σ, ρ, h, he⟩ ω hω z hz
    exact h.quadratic_spacing_of_recovery he hω hz
  intro hgap
  obtain ⟨ω₀, h₀⟩ := Finsupp.support_nonempty_iff.mpr μ.weights_ne_zero
  have hrep (m : M) : ∃ z ∈ μ.weights.support, ∀ ω ∈ μ.weights.support, code ω = m → x ω = x z := by
    by_cases hm : ∃ z ∈ μ.weights.support, code z = m
    · obtain ⟨z, hz, rfl⟩ := hm
      exact ⟨z, hz, fun ω hω => hc ω hω z hz⟩
    exact ⟨ω₀, h₀, fun ω hω he => (hm ⟨ω, hω, he⟩).elim⟩
  choose g hg hcode using hrep
  let δ := x ∘ g
  have hδ (ω : Ω) (hω : ω ∈ μ.weights.support) : δ (code ω) = x ω :=
    (hcode _ ω hω rfl).symm
  have he (ω : Ω) (hω : ω ∈ μ.weights.support) :
      (Experiment.deterministic code).postprocess (.deterministic δ) ω = .single (x ω) := by
    simp [Experiment.postprocess, Experiment.deterministic, hδ ω hω]
  refine ⟨.deterministic code, .deterministic δ, ⟨?_, fun ρ' =>
    (quadratic_receiverPolicyPayoff_nonpos ..).trans_eq
      (quadratic_receiverPolicyPayoff_eq_zero_iff.mpr he).symm⟩, he⟩
  rw [isSenderBestResponse_iff]
  intro ω hω m hm n
  obtain rfl : m = code ω := by simpa [Experiment.deterministic] using hm
  simp only [Experiment.deterministic, iConvexComb_single, hδ ω hω]
  change (quadratic x b).senderPayoff ω (x (g n)) ≤ (quadratic x b).senderPayoff ω (x ω)
  rcases lt_trichotomy (x ω) (x (g n)) with hlt | heq | hgt
  · exact (quadratic_prefer_lower_iff hlt).mpr (by linarith [hgap ω hω _ (hg n) hlt, le_abs_self b])
  · rw [heq]
  · exact (quadratic_prefer_upper_iff hgt).mpr (by
      linarith [hgap _ (hg n) ω hω hgt, neg_le_abs b])

end

end GameTheoryLib.SenderReceiverGame
