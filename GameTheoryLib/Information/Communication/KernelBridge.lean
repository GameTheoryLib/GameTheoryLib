module

public import GameTheoryLib.Information.Communication.CheapTalkEquilibrium
public import GameTheoryLib.Information.Communication.KernelCheapTalk
public import GameTheoryLib.Information.Experiments.Kernel

import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Discrete and measurable cheap talk

Expected shortfall at a simplex profile agrees with the shortfall of its expected payoff.
With finite messages and actions this correspondence covers every Markov deviation.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω M A : Type*} [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace A]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass M] [MeasurableSingletonClass A]

private theorem avg_le {X : Type*} (p : StdSimplex ℝ X) {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    p.iConvexComb f ≤ c :=
  (iConvexComb_mono (g := fun _ => c) (fun x _ => h x)).trans_eq (iConvexComb_const p c)

private theorem lintegral_shortfall {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : StdSimplex ℝ X) {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    ∫⁻ x, ENNReal.ofReal (c - f x) ∂(toPMF p).toMeasure = ENNReal.ofReal (c - p.iConvexComb f) := by
  rw [lintegral_toPMF_ofReal p _ (fun x => sub_nonneg.mpr (h x)), iConvexComb_sub,
    iConvexComb_const]

section Countable

variable [Countable Ω] [Countable M] {u : Ω → A → ℝ} {c : ℝ}

/-- The expected loss of a discrete profile as a kernel integral. The action space
can be infinite and the prior need only have finite support. -/
theorem kernelRisk_toKernel (μ : StdSimplex ℝ Ω) (σ : Experiment Ω M) (ρ : Experiment M A)
    (hu : ∀ ω a, u ω a ≤ c) :
    kernelRisk (toPMF μ).toMeasure σ.toKernel ρ.toKernel c u =
      ENNReal.ofReal (c - μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb (u ω)) := by
  simp only [kernelRisk, Experiment.toKernel_apply, Experiment.postprocess, ← iConvexComb_assoc]
  simp_rw [lintegral_shortfall _ (hu _),
    lintegral_shortfall _ (fun m => avg_le (ρ m) (hu _))]
  exact lintegral_shortfall μ fun ω => avg_le (σ ω) fun m => avg_le (ρ m) (hu ω)

private theorem compare_risk {μ : StdSimplex ℝ Ω} {σ σ' : Experiment Ω M}
    {ρ ρ' : Experiment M A} (hu : ∀ ω a, u ω a ≤ c) :
    kernelRisk (toPMF μ).toMeasure σ.toKernel ρ.toKernel c u ≤
      kernelRisk (toPMF μ).toMeasure σ'.toKernel ρ'.toKernel c u ↔
    (μ.iConvexComb fun ω => (σ'.postprocess ρ' ω).iConvexComb (u ω)) ≤
      μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb (u ω) := by
  rw [kernelRisk_toKernel _ _ _ hu, kernelRisk_toKernel _ _ _ hu,
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (avg_le μ fun ω =>
      avg_le (σ'.postprocess ρ' ω) (hu ω))), sub_le_sub_iff_left]

/-- Every equilibrium in kernels rules out all finitely supported policy deviations. -/
theorem IsKernelCheapTalkEquilibrium.isCheapTalkEquilibrium {G : SenderReceiverGame Ω A}
    {μ : StdSimplex ℝ Ω} {σ : Experiment Ω M} {ρ : Experiment M A} {s r : ℝ}
    (h : G.IsKernelCheapTalkEquilibrium (toPMF μ).toMeasure σ.toKernel ρ.toKernel s r) :
    G.IsCheapTalkEquilibrium μ σ ρ :=
  ⟨fun τ => (compare_risk h.sender_le).mp (h.sender τ.toKernel inferInstance),
   fun τ => (compare_risk h.receiver_le).mp (h.receiver τ.toKernel inferInstance)⟩

end Countable

/-- With countable discrete states and finite discrete messages and actions the policy
Nash tests agree for all valid bounds. The prior can have null states. -/
theorem isKernelCheapTalkEquilibrium_toKernel_iff [Countable Ω] [Finite M] [Finite A]
    (G : SenderReceiverGame Ω A) (μ : StdSimplex ℝ Ω) (σ : Experiment Ω M) (ρ : Experiment M A)
    {s r : ℝ} (hs : ∀ ω a, G.senderPayoff ω a ≤ s) (hr : ∀ ω a, G.receiverPayoff ω a ≤ r) :
    G.IsKernelCheapTalkEquilibrium (toPMF μ).toMeasure σ.toKernel ρ.toKernel s r ↔
      G.IsCheapTalkEquilibrium μ σ ρ := by
  refine ⟨fun h => h.isCheapTalkEquilibrium, fun h =>
    ⟨measurable_of_countable _, measurable_of_countable _, hs, hr, ?_, ?_⟩⟩
  · intro τ hτ
    obtain ⟨σ', rfl⟩ := Experiment.exists_toKernel_eq τ
    exact (compare_risk hs).mpr (h.1 σ')
  · intro τ hτ
    obtain ⟨ρ', rfl⟩ := Experiment.exists_toKernel_eq τ
    exact (compare_risk hr).mpr (h.2 ρ')

end

end GameTheoryLib.SenderReceiverGame
