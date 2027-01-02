module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-!
# Squared error on a real interval

Lebesgue loss is the sum of the loss at the midpoint and the length times the
squared displacement of the estimate. The interval need not have unit mass.
-/

namespace GameTheoryLib.MathlibExtras

public section

open MeasureTheory Set
open scoped ENNReal

variable {l u : ℝ}

/-- The exact integrated squared error of a constant estimate on an interval. -/
theorem lintegral_Ioc_sub_sq (h : l ≤ u) (a : ℝ) :
    ∫⁻ x in Ioc l u, ENNReal.ofReal ((x - a) ^ 2) =
      ENNReal.ofReal ((u - l) ^ 3 / 12 + (u - l) * ((l + u) / 2 - a) ^ 2) := by
  have hc : Continuous (fun x : ℝ => (x - a) ^ 2) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (ae_of_all _ fun x => sq_nonneg _),
    ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 2), integral_pow]
  congr 1
  ring

/-- The midpoint minimizes squared error, including on an empty interval. -/
theorem lintegral_Ioc_sub_midpoint_sq_le (a : ℝ) :
    (∫⁻ x in Ioc l u, ENNReal.ofReal ((x - (l + u) / 2) ^ 2)) ≤
      ∫⁻ x in Ioc l u, ENNReal.ofReal ((x - a) ^ 2) := by
  rcases le_total u l with h | h
  · simp [Ioc_eq_empty_of_le h]
  rw [lintegral_Ioc_sub_sq h, lintegral_Ioc_sub_sq h, sub_self, zero_pow (by decide), mul_zero,
    add_zero]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)))

/-- Any other estimate incurs strictly larger loss on a positive-length interval. -/
theorem lintegral_Ioc_sub_midpoint_sq_lt (h : l < u) {a : ℝ} (ha : a ≠ (l + u) / 2) :
    (∫⁻ x in Ioc l u, ENNReal.ofReal ((x - (l + u) / 2) ^ 2)) <
      ∫⁻ x in Ioc l u, ENNReal.ofReal ((x - a) ^ 2) := by
  rw [lintegral_Ioc_sub_sq h.le, lintegral_Ioc_sub_sq h.le, sub_self, zero_pow (by decide),
    mul_zero, add_zero, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
  exact lt_add_of_pos_right _
    (mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero (sub_ne_zero.mpr ha.symm)))

end

end GameTheoryLib.MathlibExtras
