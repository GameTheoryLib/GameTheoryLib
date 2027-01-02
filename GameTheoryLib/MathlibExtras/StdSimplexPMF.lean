module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import GameTheoryLib.MathlibExtras.SimplexSlice
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Probability mass functions of real standard simplices

A simplex induces a probability law. Nonnegative integration on its support
and Bochner integration on finite discrete spaces agree with the simplex
convex combination. On finite discrete spaces every probability law arises this way.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity MeasureTheory
open scoped ENNReal

variable {X E : Type*}

/-- The probability mass function of a finitely supported real simplex. -/
noncomputable def toPMF (p : StdSimplex ℝ X) : PMF X :=
  PMF.ofFinset (fun x => ENNReal.ofReal (p.weights x)) p.weights.support
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.weights_nonneg i),
      show ∑ i ∈ p.weights.support, p.weights i = 1 from p.total, ENNReal.ofReal_one])
    (fun x hx => by simp [Finsupp.notMem_support_iff.mp hx])

@[simp]
theorem toPMF_apply (p : StdSimplex ℝ X) (x : X) :
    toPMF p x = ENNReal.ofReal (p.weights x) := by
  unfold toPMF
  rfl

attribute [local instance] ConvexSpace.ofModule in
/-- Integration against the discrete measure agrees with the weighted average. -/
theorem integral_toPMF [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q : StdSimplex ℝ X) (f : X → E) :
    ∫ x, f x ∂(toPMF q).toMeasure = q.iConvexComb f := by
  let := Fintype.ofFinite X
  rw [PMF.integral_eq_sum, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp only [toPMF_apply, ENNReal.toReal_ofReal (q.weights_nonneg _)]

@[simp]
theorem support_toPMF (p : StdSimplex ℝ X) :
    (toPMF p).support = (p.weights.support : Set X) := by
  ext x
  simp [PMF.mem_support_iff, (p.weights_nonneg x).lt_iff_ne, ne_comm]

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Almost sure statements under a simplex law hold precisely on its finite support. -/
theorem ae_toPMF_iff {p : StdSimplex ℝ X} {P : X → Prop} :
    (∀ᵐ x ∂(toPMF p).toMeasure, P x) ↔ ∀ x ∈ p.weights.support, P x := by
  rw [ae_iff, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply_eq_zero_iff,
    support_toPMF, Set.disjoint_left]
  simp

/-- The integrand only needs to be nonnegative on the support of the simplex. -/
theorem lintegral_toPMF_ofReal_of_support (p : StdSimplex ℝ X) (f : X → ℝ)
    (hf : ∀ x ∈ p.weights.support, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(toPMF p).toMeasure = ENNReal.ofReal (p.iConvexComb f) := by
  rw [← PMF.restrict_toMeasure_support, support_toPMF, lintegral_finset, iConvexComb_eq_sum,
    Finsupp.sum, ENNReal.ofReal_sum_of_nonneg
      (fun x hx => smul_nonneg (p.weights_nonneg x) (hf x hx))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), toPMF_apply,
    smul_eq_mul, ENNReal.ofReal_mul (p.weights_nonneg x), mul_comm]

/-- Integrating a nonnegative function against a simplex gives its weighted average. -/
theorem lintegral_toPMF_ofReal (p : StdSimplex ℝ X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(toPMF p).toMeasure = ENNReal.ofReal (p.iConvexComb f) :=
  lintegral_toPMF_ofReal_of_support p f fun x _ => hf x

/-- Every probability measure on a finite space with measurable singletons is
represented by a real simplex. -/
theorem exists_toPMF_toMeasure_eq [Finite X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ p : StdSimplex ℝ X, (toPMF p).toMeasure = μ := by
  let := Fintype.ofFinite X
  obtain ⟨p, hp⟩ := exists_weights_eq (x := fun x => (μ {x}).toReal)
    (fun _ => ENNReal.toReal_nonneg) (by
      rw [← ENNReal.toReal_sum (fun x _ => measure_ne_top μ {x})]
      simp)
  refine ⟨p, Measure.ext_of_singleton fun x => ?_⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), toPMF_apply,
    congrFun hp x, ENNReal.ofReal_toReal (measure_ne_top μ {x})]

end

end GameTheoryLib.MathlibExtras
