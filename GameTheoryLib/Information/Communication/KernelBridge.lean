module

public import GameTheoryLib.Information.Communication.CheapTalkEquilibrium
public import GameTheoryLib.Information.Communication.KernelCheapTalk
public import GameTheoryLib.Information.Experiments.Kernel

import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Discrete and measurable cheap talk

Expected shortfall at a simplex profile agrees with the shortfall of its expected payoff.
Bounds on the prior support suffice. With finite messages and actions this correspondence
covers every Markov deviation.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω M A : Type*} [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace A]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass M] [MeasurableSingletonClass A]

private theorem avg_le {X : Type*} (p : StdSimplex ℝ X) {f : X → ℝ} {c : ℝ}
    (h : ∀ x ∈ p.weights.support, f x ≤ c) :
    p.iConvexComb f ≤ c :=
  (iConvexComb_mono (g := fun _ => c) h).trans_eq (iConvexComb_const p c)

private theorem lintegral_shortfall {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : StdSimplex ℝ X) {f : X → ℝ} {c : ℝ} (h : ∀ x ∈ p.weights.support, f x ≤ c) :
    ∫⁻ x, ENNReal.ofReal (c - f x) ∂(toPMF p).toMeasure = ENNReal.ofReal (c - p.iConvexComb f) := by
  rw [lintegral_toPMF_ofReal_of_support p _ (fun x hx => sub_nonneg.mpr (h x hx)),
    iConvexComb_sub, iConvexComb_const]

section Countable

variable [Countable Ω] [Countable M] {u : Ω → A → ℝ} {c : ℝ}

/-- A bound on the prior support identifies the kernel risk of a discrete profile.
The action space may be infinite. -/
theorem kernelRisk_toKernel_of_support (μ : StdSimplex ℝ Ω) (σ : Experiment Ω M)
    (ρ : Experiment M A) (hu : ∀ ω ∈ μ.weights.support, ∀ a, u ω a ≤ c) :
    kernelRisk (toPMF μ).toMeasure σ.toKernel ρ.toKernel c u =
      ENNReal.ofReal (c - μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb (u ω)) := by
  have hρ (ω : Ω) (hω : ω ∈ μ.weights.support) (m : M) :
      (ρ m).iConvexComb (u ω) ≤ c := avg_le _ fun a _ => hu ω hω a
  simp only [kernelRisk, Experiment.toKernel_apply, Experiment.postprocess, ← iConvexComb_assoc]
  rw [← lintegral_shortfall μ (fun ω hω => avg_le (σ ω) fun m _ => hρ ω hω m)]
  apply lintegral_congr_ae
  apply ae_toPMF_iff.mpr
  intro ω hω
  simp_rw [lintegral_shortfall (ρ _) (fun a _ => hu ω hω a)]
  exact lintegral_shortfall (σ ω) fun m _ => hρ ω hω m

/-- The kernel loss of a discrete profile under a global payoff bound. -/
theorem kernelRisk_toKernel (μ : StdSimplex ℝ Ω) (σ : Experiment Ω M) (ρ : Experiment M A)
    (hu : ∀ ω a, u ω a ≤ c) :
    kernelRisk (toPMF μ).toMeasure σ.toKernel ρ.toKernel c u =
      ENNReal.ofReal (c - μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb (u ω)) :=
  kernelRisk_toKernel_of_support μ σ ρ fun ω _ => hu ω

private theorem compare_risk {μ : StdSimplex ℝ Ω} {σ σ' : Experiment Ω M}
    {ρ ρ' : Experiment M A} (hu : ∀ ω ∈ μ.weights.support, ∀ a, u ω a ≤ c) :
    kernelRisk (toPMF μ).toMeasure σ.toKernel ρ.toKernel c u ≤
      kernelRisk (toPMF μ).toMeasure σ'.toKernel ρ'.toKernel c u ↔
    (μ.iConvexComb fun ω => (σ'.postprocess ρ' ω).iConvexComb (u ω)) ≤
      μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb (u ω) := by
  rw [kernelRisk_toKernel_of_support _ _ _ hu, kernelRisk_toKernel_of_support _ _ _ hu,
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (avg_le μ fun ω hω =>
      avg_le (σ'.postprocess ρ' ω) fun a _ => hu ω hω a)), sub_le_sub_iff_left]

/-- Every equilibrium in kernels rules out all finitely supported policy deviations. -/
theorem IsKernelCheapTalkEquilibrium.isCheapTalkEquilibrium {G : SenderReceiverGame Ω A}
    {μ : StdSimplex ℝ Ω} {σ : Experiment Ω M} {ρ : Experiment M A} {s r : ℝ}
    (h : G.IsKernelCheapTalkEquilibrium (toPMF μ).toMeasure σ.toKernel ρ.toKernel s r) :
    G.IsCheapTalkEquilibrium μ σ ρ :=
  ⟨fun τ => (compare_risk (ae_toPMF_iff.mp h.sender_le)).mp (h.sender τ.toKernel inferInstance),
   fun τ => (compare_risk (ae_toPMF_iff.mp h.receiver_le)).mp (h.receiver τ.toKernel inferInstance)⟩

end Countable

/-- The policy Nash tests agree under bounds on the prior support, even when
payoffs are unbounded across null states. -/
theorem isKernelCheapTalkEquilibrium_toKernel_iff_of_support [Countable Ω] [Finite M] [Finite A]
    (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω) (σ : Experiment Ω M) (ρ : Experiment M A)
    {s r : ℝ} (hs : ∀ ω ∈ μ.weights.support, ∀ a, G.senderPayoff ω a ≤ s)
    (hr : ∀ ω ∈ μ.weights.support, ∀ a, G.receiverPayoff ω a ≤ r) :
    G.IsKernelCheapTalkEquilibrium (toPMF μ).toMeasure σ.toKernel ρ.toKernel s r ↔
      G.IsCheapTalkEquilibrium μ σ ρ := by
  refine ⟨fun h => h.isCheapTalkEquilibrium, fun h =>
    ⟨measurable_of_countable _, measurable_of_countable _, ae_toPMF_iff.mpr hs,
      ae_toPMF_iff.mpr hr, ?_, ?_, ?_, ?_⟩⟩
  · rw [kernelRisk_toKernel_of_support μ σ ρ hs]
    exact ENNReal.ofReal_ne_top
  · rw [kernelRisk_toKernel_of_support μ σ ρ hr]
    exact ENNReal.ofReal_ne_top
  · intro τ hτ
    obtain ⟨σ', rfl⟩ := Experiment.exists_toKernel_eq τ
    exact (compare_risk hs).mpr (h.1 σ')
  · intro τ hτ
    obtain ⟨ρ', rfl⟩ := Experiment.exists_toKernel_eq τ
    exact (compare_risk hr).mpr (h.2 ρ')

/-- With countable discrete states and finite discrete messages and actions the policy
Nash tests agree for all global upper bounds. -/
theorem isKernelCheapTalkEquilibrium_toKernel_iff [Countable Ω] [Finite M] [Finite A]
    (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω) (σ : Experiment Ω M) (ρ : Experiment M A)
    {s r : ℝ} (hs : ∀ ω a, G.senderPayoff ω a ≤ s) (hr : ∀ ω a, G.receiverPayoff ω a ≤ r) :
    G.IsKernelCheapTalkEquilibrium (toPMF μ).toMeasure σ.toKernel ρ.toKernel s r ↔
      G.IsCheapTalkEquilibrium μ σ ρ :=
  G.isKernelCheapTalkEquilibrium_toKernel_iff_of_support μ σ ρ (fun ω _ => hs ω) (fun ω _ => hr ω)

end

end GameTheoryLib.SenderReceiverGame
