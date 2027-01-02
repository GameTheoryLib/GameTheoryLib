module

public import GameTheoryLib.Information.Communication.Basic
public import Mathlib.Probability.Kernel.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cheap talk with measurable policies

The prior is a probability measure and both policies are Markov kernels. Each
payoff bound must hold for every action on a common full-measure set of states.
Both expected shortfalls must be finite at equilibrium. Nonnegative integration
allows deviations of infinite loss.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω M A : Type*} [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace A]

/-- Expected shortfall of a payoff `u` from an upper bound `c` along a pair of policies.
Without the bound this integrates the positive part of the shortfall. -/
@[expose]
noncomputable def kernelRisk (μ : Measure Ω) (σ : Kernel Ω M) (ρ : Kernel M A)
    (c : ℝ) (u : Ω → A → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ m, ∫⁻ a, ENNReal.ofReal (c - u ω a) ∂ρ m ∂σ ω ∂μ

/-- Changing the encoder on a prior-null set preserves loss against every reply. -/
theorem kernelRisk_congr_ae_sender {μ : Measure Ω} {σ σ' : Kernel Ω M}
    (ρ : Kernel M A) (c : ℝ) (u : Ω → A → ℝ) (h : ∀ᵐ ω ∂μ, σ ω = σ' ω) :
    kernelRisk μ σ ρ c u = kernelRisk μ σ' ρ c u := by
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  rw [hω]

/-- Both players have finite loss and neither can reduce it by changing their
entire Markov policy. This extends the real-valued cost convention of (9.2)
by allowing deviations with infinite expected loss.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §§9.2 and 18.1, equations (9.2) and (18.1), specialized to noiseless messages. -/
structure IsKernelCheapTalkEquilibrium (G : SenderReceiverGame Ω A) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (σ : Kernel Ω M) (ρ : Kernel M A)
    [IsMarkovKernel σ] [IsMarkovKernel ρ] (s r : ℝ) : Prop where
  /-- The sender payoff is jointly measurable. -/
  measurable_sender : Measurable (Function.uncurry G.senderPayoff)
  /-- The receiver payoff is jointly measurable. -/
  measurable_receiver : Measurable (Function.uncurry G.receiverPayoff)
  /-- Almost surely the sender bound holds simultaneously for all actions. -/
  sender_le : ∀ᵐ ω ∂μ, ∀ a, G.senderPayoff ω a ≤ s
  /-- Almost surely the receiver bound holds simultaneously for all actions. -/
  receiver_le : ∀ᵐ ω ∂μ, ∀ a, G.receiverPayoff ω a ≤ r
  /-- The proposed policies give the sender finite expected loss. -/
  sender_finite : kernelRisk μ σ ρ s G.senderPayoff ≠ ∞
  /-- The proposed policies give the receiver finite expected loss. -/
  receiver_finite : kernelRisk μ σ ρ r G.receiverPayoff ≠ ∞
  /-- The sender optimizes over all channels from states to messages. -/
  sender : ∀ τ : Kernel Ω M, IsMarkovKernel τ →
    kernelRisk μ σ ρ s G.senderPayoff ≤ kernelRisk μ τ ρ s G.senderPayoff
  /-- The receiver optimizes over all channels from messages to actions. -/
  receiver : ∀ τ : Kernel M A, IsMarkovKernel τ →
    kernelRisk μ σ ρ r G.receiverPayoff ≤ kernelRisk μ σ τ r G.receiverPayoff

section Bounds

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {σ σ' : Kernel Ω M} {ρ ρ' : Kernel M A}
  [IsMarkovKernel σ] [IsMarkovKernel ρ] [IsMarkovKernel σ'] [IsMarkovKernel ρ']
  {u : Ω → A → ℝ} {c d : ℝ}

/-- Changing a sender's policy on a prior-null set preserves equilibrium.
Receiver deviations face the same change of encoder as the incumbent. -/
theorem IsKernelCheapTalkEquilibrium.congr_ae_sender {G : SenderReceiverGame Ω A} {s r : ℝ}
    (h : G.IsKernelCheapTalkEquilibrium μ σ ρ s r) (he : ∀ᵐ ω ∂μ, σ ω = σ' ω) :
    G.IsKernelCheapTalkEquilibrium μ σ' ρ s r := by
  refine ⟨h.measurable_sender, h.measurable_receiver, h.sender_le, h.receiver_le, ?_, ?_, ?_, ?_⟩
  · rw [← kernelRisk_congr_ae_sender _ _ _ he]
    exact h.sender_finite
  · rw [← kernelRisk_congr_ae_sender _ _ _ he]
    exact h.receiver_finite
  · intro τ hτ
    rw [← kernelRisk_congr_ae_sender _ _ _ he]
    exact h.sender τ hτ
  · intro τ hτ
    rw [← kernelRisk_congr_ae_sender _ _ _ he, ← kernelRisk_congr_ae_sender _ _ _ he]
    exact h.receiver τ hτ

/-- Raising an almost sure bound translates the expected loss, including infinite loss. -/
theorem kernelRisk_change_bound_ae (hu : ∀ᵐ ω ∂μ, ∀ a, u ω a ≤ c) (hcd : c ≤ d) :
    kernelRisk μ σ ρ d u = kernelRisk μ σ ρ c u + ENNReal.ofReal (d - c) := by
  unfold kernelRisk
  have hconst : (∫⁻ _ : Ω, ENNReal.ofReal (d - c) ∂μ) = ENNReal.ofReal (d - c) := by simp
  rw [← hconst, ← lintegral_add_right _ measurable_const]
  apply lintegral_congr_ae
  filter_upwards [hu] with ω hω
  have he (a : A) : ENNReal.ofReal (d - u ω a) =
      ENNReal.ofReal (c - u ω a) + ENNReal.ofReal (d - c) := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hω a)) (sub_nonneg.mpr hcd),
      add_comm, sub_add_sub_cancel]
  simp only [he, lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- Translation of expected loss for a global upper bound. -/
theorem kernelRisk_change_bound (hu : ∀ ω a, u ω a ≤ c) (hcd : c ≤ d) :
    kernelRisk μ σ ρ d u = kernelRisk μ σ ρ c u + ENNReal.ofReal (d - c) :=
  kernelRisk_change_bound_ae (ae_of_all _ hu) hcd

private theorem finite_of_change_bound (hc : ∀ᵐ ω ∂μ, ∀ a, u ω a ≤ c)
    (hd : ∀ᵐ ω ∂μ, ∀ a, u ω a ≤ d) (hfin : kernelRisk μ σ ρ c u ≠ ∞) :
    kernelRisk μ σ ρ d u ≠ ∞ := by
  rcases le_total c d with h | h
  · rw [kernelRisk_change_bound_ae hc h]
    exact ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩
  · rw [kernelRisk_change_bound_ae hd h] at hfin
    exact (ENNReal.add_ne_top.mp hfin).1

private theorem compare_bounds (hc : ∀ᵐ ω ∂μ, ∀ a, u ω a ≤ c)
    (hd : ∀ᵐ ω ∂μ, ∀ a, u ω a ≤ d) :
    kernelRisk μ σ ρ c u ≤ kernelRisk μ σ' ρ' c u ↔
      kernelRisk μ σ ρ d u ≤ kernelRisk μ σ' ρ' d u := by
  rcases le_total c d with h | h
  · rw [kernelRisk_change_bound_ae hc h, kernelRisk_change_bound_ae hc h,
      ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top]
  · rw [kernelRisk_change_bound_ae hd h, kernelRisk_change_bound_ae hd h,
      ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top]

/-- Equilibrium is independent of the choice of almost sure upper bounds. -/
theorem IsKernelCheapTalkEquilibrium.change_bounds_ae {G : SenderReceiverGame Ω A} {s r s' r' : ℝ}
    (h : G.IsKernelCheapTalkEquilibrium μ σ ρ s r)
    (hs : ∀ᵐ ω ∂μ, ∀ a, G.senderPayoff ω a ≤ s')
    (hr : ∀ᵐ ω ∂μ, ∀ a, G.receiverPayoff ω a ≤ r') :
    G.IsKernelCheapTalkEquilibrium μ σ ρ s' r' :=
  ⟨h.measurable_sender, h.measurable_receiver, hs, hr,
    finite_of_change_bound h.sender_le hs h.sender_finite,
    finite_of_change_bound h.receiver_le hr h.receiver_finite,
    fun τ hτ => (compare_bounds h.sender_le hs).mp (h.sender τ hτ),
    fun τ hτ => (compare_bounds h.receiver_le hr).mp (h.receiver τ hτ)⟩

/-- A pair of global upper bounds can be used at any equilibrium. -/
theorem IsKernelCheapTalkEquilibrium.change_bounds {G : SenderReceiverGame Ω A} {s r s' r' : ℝ}
    (h : G.IsKernelCheapTalkEquilibrium μ σ ρ s r)
    (hs : ∀ ω a, G.senderPayoff ω a ≤ s') (hr : ∀ ω a, G.receiverPayoff ω a ≤ r') :
    G.IsKernelCheapTalkEquilibrium μ σ ρ s' r' :=
  h.change_bounds_ae (ae_of_all _ hs) (ae_of_all _ hr)

end Bounds

variable {μ : Measure Ω} {G : SenderReceiverGame Ω A} {s r : ℝ}
  {f : Ω → M} {g : M → A} [MeasurableSingletonClass M]

/-- Under a deterministic encoder the risk splits along any sum decomposition of
the prior into measures concentrated on the corresponding message fibers. -/
theorem kernelRisk_eq_tsum (hf : Measurable f) (ρ : Kernel M A) (c : ℝ) (u : Ω → A → ℝ)
    {ν : M → Measure Ω} (hsum : μ = Measure.sum ν) (hcell : ∀ m, ∀ᵐ ω ∂ν m, f ω = m) :
    kernelRisk μ (Kernel.deterministic f hf) ρ c u =
      ∑' m, ∫⁻ ω, ∫⁻ a, ENNReal.ofReal (c - u ω a) ∂ρ m ∂ν m := by
  simp only [kernelRisk, hsum, Kernel.lintegral_deterministic, lintegral_sum_measure]
  apply tsum_congr
  intro m
  apply lintegral_congr_ae
  filter_upwards [hcell m] with ω hω
  rw [hω]

variable [MeasurableSingletonClass A] [IsProbabilityMeasure μ]

/-- Verify a finite-loss deterministic pair against arbitrary randomized deviations. The sender
compares all messages almost surely. For each message the receiver compares constant
actions integrated against the unnormalized measure on its fiber. -/
theorem isKernelCheapTalkEquilibrium_deterministic (hf : Measurable f) (hg : Measurable g)
    (hS : Measurable (Function.uncurry G.senderPayoff))
    (hR : Measurable (Function.uncurry G.receiverPayoff))
    (hs : ∀ᵐ ω ∂μ, ∀ a, G.senderPayoff ω a ≤ s)
    (hr : ∀ᵐ ω ∂μ, ∀ a, G.receiverPayoff ω a ≤ r)
    (hfs : kernelRisk μ (Kernel.deterministic f hf) (Kernel.deterministic g hg)
      s G.senderPayoff ≠ ∞)
    (hfr : kernelRisk μ (Kernel.deterministic f hf) (Kernel.deterministic g hg)
      r G.receiverPayoff ≠ ∞)
    {ν : M → Measure Ω}
    (hsum : μ = Measure.sum ν) (hcell : ∀ m, ∀ᵐ ω ∂ν m, f ω = m)
    (h₁ : ∀ᵐ ω ∂μ, ∀ m, G.senderPayoff ω (g m) ≤ G.senderPayoff ω (g (f ω)))
    (h₂ : ∀ m a, (∫⁻ ω, ENNReal.ofReal (r - G.receiverPayoff ω (g m)) ∂ν m) ≤
      ∫⁻ ω, ENNReal.ofReal (r - G.receiverPayoff ω a) ∂ν m) :
    G.IsKernelCheapTalkEquilibrium μ (Kernel.deterministic f hf)
      (Kernel.deterministic g hg) s r := by
  refine ⟨hS, hR, hs, hr, hfs, hfr, ?_, ?_⟩
  · intro τ hτ
    simp only [kernelRisk, Kernel.lintegral_deterministic]
    apply lintegral_mono_ae
    filter_upwards [h₁] with ω hω
    exact le_trans (by simp) (lintegral_mono (μ := τ ω) fun m =>
      ENNReal.ofReal_le_ofReal (sub_le_sub_left (hω m) s))
  · intro τ hτ
    rw [kernelRisk_eq_tsum hf _ _ _ hsum hcell, kernelRisk_eq_tsum hf _ _ _ hsum hcell]
    apply tsum_le_tsum
    intro m
    have : IsFiniteMeasure (ν m) := isFiniteMeasure_of_le μ (hsum.symm ▸ Measure.le_sum ν m)
    simp only [Kernel.lintegral_deterministic]
    rw [lintegral_lintegral_swap (measurable_const.sub hR).ennreal_ofReal.aemeasurable]
    exact le_trans (by simp) (lintegral_mono (μ := τ m) (h₂ m))

/-- An equilibrium sender almost surely prefers the chosen message to
any fixed alternative. The exceptional set can depend on that alternative. -/
theorem IsKernelCheapTalkEquilibrium.ae_prefer {hf : Measurable f} {hg : Measurable g}
    (h : G.IsKernelCheapTalkEquilibrium μ (Kernel.deterministic f hf)
      (Kernel.deterministic g hg) s r)
    (m : M) :
    ∀ᵐ ω ∂μ, G.senderPayoff ω (g m) ≤ G.senderPayoff ω (g (f ω)) := by
  classical
  let D := {ω | G.senderPayoff ω (g (f ω)) < G.senderPayoff ω (g m)}
  have hD : MeasurableSet D := measurableSet_lt
    (h.measurable_sender.comp (measurable_id.prodMk (hg.comp hf)))
    (h.measurable_sender.comp (measurable_id.prodMk measurable_const))
  let f' := D.piecewise (fun _ => m) f
  have hf' : Measurable f' := measurable_const.piecewise hD hf
  have hdev := h.sender (Kernel.deterministic f' hf') inferInstance
  have hfin := h.sender_finite
  simp only [kernelRisk, Kernel.lintegral_deterministic] at hdev hfin
  let L (k : Ω → M) (ω : Ω) := ENNReal.ofReal (s - G.senderPayoff ω (g (k ω)))
  have hle : L f' ≤ᵐ[μ] L f := by
    refine ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ s)
    by_cases hω : ω ∈ D
    · simpa only [f', Set.piecewise_eq_of_mem _ _ _ hω] using
        (show G.senderPayoff ω (g (f ω)) < G.senderPayoff ω (g m) from hω).le
    · simp [f', hω]
  have hmeas : Measurable (L f) :=
    (measurable_const.sub (h.measurable_sender.comp
      (measurable_id.prodMk (hg.comp hf)))).ennreal_ofReal
  have heq := ae_eq_of_ae_le_of_lintegral_le hle
    (ne_top_of_le_ne_top hfin (lintegral_mono_ae hle)) hmeas.aemeasurable hdev
  filter_upwards [heq, h.sender_le] with ω hω hs
  by_contra! hlt
  have hmem : ω ∈ D := hlt
  have hp := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (hs (g (f' ω))))).mp
    (show L f ω ≤ L f' ω from hω.ge)
  exact (not_lt_of_ge hp) (sub_lt_sub_left (by simpa [f', hmem] using hlt) _)

end

end GameTheoryLib.SenderReceiverGame
