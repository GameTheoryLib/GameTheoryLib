module

public import GameTheoryLib.Information.Communication.Basic
public import Mathlib.Probability.Kernel.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cheap talk with measurable policies

The prior is a probability measure and both policies are Markov kernels. A payoff
bounded above by `c` is compared through expected shortfall from `c`. Nonnegative
integration allows a deviation to have infinite loss. The equilibrium predicate
requires the bounds so the conversion to extended nonnegative reals is exact.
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

/-- Neither player can reduce expected loss by changing their entire Markov policy.
The constants `s` and `r` bound the two payoffs from above.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.1, equation (18.1), specialized to noiseless messages. -/
structure IsKernelCheapTalkEquilibrium (G : SenderReceiverGame Ω A) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (σ : Kernel Ω M) (ρ : Kernel M A)
    [IsMarkovKernel σ] [IsMarkovKernel ρ] (s r : ℝ) : Prop where
  /-- The sender payoff is jointly measurable. -/
  measurable_sender : Measurable (Function.uncurry G.senderPayoff)
  /-- The receiver payoff is jointly measurable. -/
  measurable_receiver : Measurable (Function.uncurry G.receiverPayoff)
  /-- The sender's shortfall is nonnegative. -/
  sender_le : ∀ ω a, G.senderPayoff ω a ≤ s
  /-- The receiver's shortfall is nonnegative. -/
  receiver_le : ∀ ω a, G.receiverPayoff ω a ≤ r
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

/-- Raising the payoff bound translates the expected loss, including infinite loss. -/
theorem kernelRisk_change_bound (hu : ∀ ω a, u ω a ≤ c) (hcd : c ≤ d) :
    kernelRisk μ σ ρ d u = kernelRisk μ σ ρ c u + ENNReal.ofReal (d - c) := by
  have he (ω : Ω) (a : A) : ENNReal.ofReal (d - u ω a) =
      ENNReal.ofReal (c - u ω a) + ENNReal.ofReal (d - c) := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hu ω a)) (sub_nonneg.mpr hcd),
      add_comm, sub_add_sub_cancel]
  simp only [kernelRisk, he, lintegral_add_right _ measurable_const, lintegral_const,
    measure_univ, mul_one]

private theorem compare_bounds (hc : ∀ ω a, u ω a ≤ c) (hd : ∀ ω a, u ω a ≤ d) :
    kernelRisk μ σ ρ c u ≤ kernelRisk μ σ' ρ' c u ↔
      kernelRisk μ σ ρ d u ≤ kernelRisk μ σ' ρ' d u := by
  rcases le_total c d with h | h
  · rw [kernelRisk_change_bound hc h, kernelRisk_change_bound hc h,
      ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top]
  · rw [kernelRisk_change_bound hd h, kernelRisk_change_bound hd h,
      ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top]

/-- Equilibrium is independent of the choice of valid upper bounds. -/
theorem IsKernelCheapTalkEquilibrium.change_bounds {G : SenderReceiverGame Ω A} {s r s' r' : ℝ}
    (h : G.IsKernelCheapTalkEquilibrium μ σ ρ s r)
    (hs : ∀ ω a, G.senderPayoff ω a ≤ s') (hr : ∀ ω a, G.receiverPayoff ω a ≤ r') :
    G.IsKernelCheapTalkEquilibrium μ σ ρ s' r' :=
  ⟨h.measurable_sender, h.measurable_receiver, hs, hr,
    fun τ hτ => (compare_bounds h.sender_le hs).mp (h.sender τ hτ),
    fun τ hτ => (compare_bounds h.receiver_le hr).mp (h.receiver τ hτ)⟩

end Bounds

variable {μ : Measure Ω} {G : SenderReceiverGame Ω A} {s r : ℝ}
  {f : Ω → M} {g : M → A} [MeasurableSingletonClass M]

/-- Under a deterministic encoder the risk splits along any countable decomposition of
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

/-- Verify a deterministic pair against arbitrary randomized deviations. The sender
compares all messages almost surely. For each message the receiver compares constant
actions integrated against the unnormalized measure on its fiber. -/
theorem isKernelCheapTalkEquilibrium_deterministic (hf : Measurable f) (hg : Measurable g)
    (hS : Measurable (Function.uncurry G.senderPayoff))
    (hR : Measurable (Function.uncurry G.receiverPayoff))
    (hs : ∀ ω a, G.senderPayoff ω a ≤ s) (hr : ∀ ω a, G.receiverPayoff ω a ≤ r)
    {ν : M → Measure Ω} [∀ m, SFinite (ν m)]
    (hsum : μ = Measure.sum ν) (hcell : ∀ m, ∀ᵐ ω ∂ν m, f ω = m)
    (h₁ : ∀ᵐ ω ∂μ, ∀ m, G.senderPayoff ω (g m) ≤ G.senderPayoff ω (g (f ω)))
    (h₂ : ∀ m a, (∫⁻ ω, ENNReal.ofReal (r - G.receiverPayoff ω (g m)) ∂ν m) ≤
      ∫⁻ ω, ENNReal.ofReal (r - G.receiverPayoff ω a) ∂ν m) :
    G.IsKernelCheapTalkEquilibrium μ (Kernel.deterministic f hf)
      (Kernel.deterministic g hg) s r := by
  refine ⟨hS, hR, hs, hr, ?_, ?_⟩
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
    simp only [Kernel.lintegral_deterministic]
    rw [lintegral_lintegral_swap (measurable_const.sub hR).ennreal_ofReal.aemeasurable]
    exact le_trans (by simp) (lintegral_mono (μ := τ m) (h₂ m))

/-- An equilibrium sender with finite loss almost surely prefers the chosen message to
any fixed alternative. The exceptional set can depend on that alternative. -/
theorem IsKernelCheapTalkEquilibrium.ae_prefer {hf : Measurable f} {hg : Measurable g}
    (h : G.IsKernelCheapTalkEquilibrium μ (Kernel.deterministic f hf)
      (Kernel.deterministic g hg) s r)
    (hfin : kernelRisk μ (Kernel.deterministic f hf) (Kernel.deterministic g hg)
      s G.senderPayoff ≠ ∞) (m : M) :
    ∀ᵐ ω ∂μ, G.senderPayoff ω (g m) ≤ G.senderPayoff ω (g (f ω)) := by
  classical
  let D := {ω | G.senderPayoff ω (g (f ω)) < G.senderPayoff ω (g m)}
  have hD : MeasurableSet D := measurableSet_lt
    (h.measurable_sender.comp (measurable_id.prodMk (hg.comp hf)))
    (h.measurable_sender.comp (measurable_id.prodMk measurable_const))
  let f' := D.piecewise (fun _ => m) f
  have hf' : Measurable f' := measurable_const.piecewise hD hf
  have hdev := h.sender (Kernel.deterministic f' hf') inferInstance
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
  filter_upwards [heq] with ω hω
  by_contra! hlt
  have hmem : ω ∈ D := hlt
  have hp := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (h.sender_le ω (g (f' ω))))).mp
    (show L f ω ≤ L f' ω from hω.ge)
  exact (not_lt_of_ge hp) (sub_lt_sub_left (by simpa [f', hmem] using hlt) _)

end

end GameTheoryLib.SenderReceiverGame
