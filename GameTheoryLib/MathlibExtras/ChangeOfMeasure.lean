module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Martingales after a change of measure

Let `Λ` be a nonnegative martingale and let `Q` be the measure with the density `Λ T`. A process `M`
is a martingale under `Q` until time `T` if the product `Λ * M` is a martingale under the first
measure. This is the abstract part of the theorem of Girsanov. The other part, which is not here, is
the computation of the product with the stochastic calculus of Itô.

It is important that `Λ` is a martingale. A stochastic exponential can fail this, and then `Q` has
less mass.

Reference: Karatzas & Shreve, *Brownian Motion and Stochastic Calculus* (2nd ed., 1991), §3.5,
Lemma 3.5.3. The statements were not compared with the book.
-/

namespace GameTheoryLib.MathlibExtras

public section

open MeasureTheory Filter
open scoped ENNReal

variable {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ι mΩ} {Λ M : ι → Ω → ℝ} {s t T : ι}

/-- On an event of the past, the mean under the density at time `T` is the mean under the density at
time `t`. -/
theorem setIntegral_withDensity_martingale (hΛ : Martingale Λ ℱ P) (h₀ : ∀ ω, 0 ≤ Λ T ω)
    (ht : t ≤ T) (hM : StronglyMeasurable[ℱ t] (M t))
    (hMi : Integrable (M t) (P.withDensity fun ω => ENNReal.ofReal (Λ T ω)))
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A, M t ω ∂P.withDensity (fun ω => ENNReal.ofReal (Λ T ω)) =
      ∫ ω in A, Λ t ω * M t ω ∂P := by
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (Λ T ω)) P :=
    (hΛ.integrable T).aemeasurable.ennreal_ofReal
  have hfin : ∀ᵐ ω ∂P, ENNReal.ofReal (Λ T ω) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hprod : Integrable (M t * Λ T) P := by
    refine ((integrable_withDensity_iff_integrable_smul₀' hmeas hfin).mp hMi).congr
      (ae_of_all _ fun ω => ?_)
    simp [ENNReal.toReal_ofReal (h₀ ω), mul_comm]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hmeas.restrict (ae_restrict_of_ae hfin) _
    (ℱ.le t A hA)]
  have h₁ : ∫ ω in A, (ENNReal.ofReal (Λ T ω)).toReal • M t ω ∂P =
      ∫ ω in A, (M t * Λ T) ω ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [ENNReal.toReal_ofReal (h₀ ω), mul_comm]
  rw [h₁, ← setIntegral_condExp (ℱ.le t) hprod hA]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hM hprod (hΛ.integrable T),
    hΛ.condExp_ae_eq ht] with ω h₂ h₃
  rw [h₂, Pi.mul_apply, h₃, mul_comm]

/-- **Martingales after a change of measure.** If `Λ * M` is a martingale under `P`, then `M` has
the martingale property under the measure with the density `Λ T`, until time `T`. -/
theorem condExp_withDensity_martingale (hΛ : Martingale Λ ℱ P) (h₀ : ∀ ω, 0 ≤ Λ T ω)
    (hΛM : Martingale (fun t ω => Λ t ω * M t ω) ℱ P) (hst : s ≤ t) (ht : t ≤ T)
    (hM : StronglyAdapted ℱ M)
    (hMs : Integrable (M s) (P.withDensity fun ω => ENNReal.ofReal (Λ T ω)))
    (hMt : Integrable (M t) (P.withDensity fun ω => ENNReal.ofReal (Λ T ω))) :
    (P.withDensity fun ω => ENNReal.ofReal (Λ T ω))[M t | ℱ s]
      =ᵐ[P.withDensity fun ω => ENNReal.ofReal (Λ T ω)] M s := by
  have : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (Λ T ω)) :=
    isFiniteMeasure_withDensity_ofReal (hΛ.integrable T).2
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hMt
    (fun _ _ _ => hMs.integrableOn) (fun A hA _ => ?_)
    (hM s).aestronglyMeasurable).symm
  rw [setIntegral_withDensity_martingale hΛ h₀ (hst.trans ht) (hM s) hMs hA,
    setIntegral_withDensity_martingale hΛ h₀ ht (hM t) hMt (ℱ.mono hst A hA)]
  exact hΛM.setIntegral_eq hst hA

/-- The mean of `M` under the measure with the density `Λ T` does not change until time `T`. -/
theorem integral_withDensity_martingale (hΛ : Martingale Λ ℱ P) (h₀ : ∀ ω, 0 ≤ Λ T ω)
    (hΛM : Martingale (fun t ω => Λ t ω * M t ω) ℱ P) (hst : s ≤ t) (ht : t ≤ T)
    (hM : StronglyAdapted ℱ M)
    (hMs : Integrable (M s) (P.withDensity fun ω => ENNReal.ofReal (Λ T ω)))
    (hMt : Integrable (M t) (P.withDensity fun ω => ENNReal.ofReal (Λ T ω))) :
    ∫ ω, M t ω ∂P.withDensity (fun ω => ENNReal.ofReal (Λ T ω)) =
      ∫ ω, M s ω ∂P.withDensity fun ω => ENNReal.ofReal (Λ T ω) := by
  have : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (Λ T ω)) :=
    isFiniteMeasure_withDensity_ofReal (hΛ.integrable T).2
  rw [← integral_condExp (ℱ.le s)]
  exact integral_congr_ae (condExp_withDensity_martingale hΛ h₀ hΛM hst ht hM hMs hMt)

end

end GameTheoryLib.MathlibExtras
