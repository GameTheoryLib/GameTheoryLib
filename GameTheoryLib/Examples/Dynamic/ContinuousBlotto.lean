module

public import GameTheoryLib.Dynamic.Differential.Stochastic.BlottoValue

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example: weighted battlefields and elections in continuous time

In the first game, the payoff is the total value of the battlefields that the maximizer wins. The
gain from more resources on battlefield `i` is `lam i` times the density of the difference at zero.
So a player compares `yᵢ² - yⱼ²` with the time that is left and with the values of the battlefields.
Close to the end, only the battlefields with small differences matter.

In the second game, the maximizer needs two of three battlefields, as in an election. If the
differences are zero, then the maximizer wins with the probability `1 / 2`.

Reference: Hazzami, thesis (2026), §2.4. The formula for the election differs from the thesis: each
lost battlefield also gives a factor `1 - Φ`.
-/

namespace GameTheoryLib.Examples.ContinuousBlotto

@[expose] public section

open BlottoDiffusion Finset ProbabilityTheory Real

section Weighted

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T t : ℝ} (lam : ι → ℝ) (y : ι → ℝ)

/-- The gain from more resources on a battlefield with the value `lam i`. -/
theorem gradient_weighted (h₀ : 0 < t) (ht : t < T) (i : ι) :
    gradient (winValue T fun S => ∑ j ∈ S, lam j) t y i =
      lam i * (gaussianPDFReal 0 1 (y i / √(2 * (T - t))) / √(2 * (T - t))) := by
  have h₁ : ∑ S ∈ (univ.erase i).powerset, ∏ j ∈ univ.erase i,
      (if j ∈ S then winProb T t (y j) else 1 - winProb T t (y j)) = 1 := by
    calc _ = ∏ j ∈ univ.erase i, (winProb T t (y j) + (1 - winProb T t (y j))) := by
          rw [prod_add]
          refine sum_congr rfl fun S hS => ?_
          rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hS),
            filter_notMem_eq_sdiff]
      _ = 1 := by simp
  have h₂ : ∀ S ∈ (univ.erase i).powerset,
      (∑ j ∈ insert i S, lam j) - ∑ j ∈ S, lam j = lam i := fun S hS => by
    rw [sum_insert fun h => notMem_erase i univ (mem_powerset.mp hS h), add_sub_cancel_right]
  rw [gradient_winValue h₀ ht, sum_congr rfl fun S hS => by rw [h₂ S hS], ← mul_sum, h₁, mul_one,
    mul_comm]

/-- **The switching rule.** Battlefield `i` has at least the gain of battlefield `j` if and only if
`yᵢ² - yⱼ² ≤ 4 (T - t) log (lam i / lam j)`. -/
theorem gradient_le_gradient_iff (h₀ : 0 < t) (ht : t < T) (hlam : ∀ i, 0 < lam i) (i j : ι) :
    gradient (winValue T fun S => ∑ j ∈ S, lam j) t y j ≤
        gradient (winValue T fun S => ∑ j ∈ S, lam j) t y i ↔
      y i ^ 2 - y j ^ 2 ≤ 4 * (T - t) * log (lam i / lam j) := by
  have hT : 0 < T - t := sub_pos.mpr ht
  have hs : 0 < √(2 * (T - t)) := sqrt_pos.mpr (by positivity)
  have hsq : √(2 * (T - t)) ^ 2 = 2 * (T - t) := sq_sqrt (by positivity)
  have hform (k : ι) : lam k * (gaussianPDFReal 0 1 (y k / √(2 * (T - t))) / √(2 * (T - t))) =
      ((√(2 * π))⁻¹ / √(2 * (T - t))) * exp (log (lam k) - y k ^ 2 / (4 * (T - t))) := by
    have h : -(y k / √(2 * (T - t))) ^ 2 / 2 = -(y k ^ 2 / (4 * (T - t))) := by
      rw [div_pow, hsq]
      field_simp
      ring
    rw [sub_eq_add_neg (log _), exp_add, exp_log (hlam k), ← h]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    ring
  rw [gradient_weighted lam y h₀ ht, gradient_weighted lam y h₀ ht, hform, hform,
    mul_le_mul_iff_right₀ (by positivity), exp_le_exp, log_div (hlam i).ne' (hlam j).ne',
    ← sub_nonneg, ← sub_nonneg (b := y i ^ 2 - y j ^ 2)]
  have h : 4 * (T - t) * (log (lam i) - log (lam j)) - (y i ^ 2 - y j ^ 2) =
      4 * (T - t) * (log (lam i) - y i ^ 2 / (4 * (T - t)) -
        (log (lam j) - y j ^ 2 / (4 * (T - t)))) := by
    field_simp
    ring
  rw [h, mul_nonneg_iff_of_pos_left (by positivity)]

end Weighted

section Election

/-- The maximizer wins the election if they win at least two of the three battlefields. -/
def majority (S : Finset (Fin 3)) : ℝ := if 2 ≤ #S then 1 else 0

/-- Without a lead, the maximizer wins the election with the probability `1 / 2`. -/
theorem winValue_majority {T t : ℝ} (ht : t < T) : winValue T majority (t, 0) = 1 / 2 := by
  have hp : winProb T t 0 = 1 / 2 := by
    have := winProb_neg ht 0
    rw [neg_zero] at this
    linarith
  have hlaw (S : Finset (Fin 3)) : winLaw T t 0 S = 1 / 8 := by
    simp only [winLaw, Pi.zero_apply, hp, Fin.prod_univ_three]
    split_ifs <;> norm_num
  have hcard : #(univ.filter fun S : Finset (Fin 3) => 2 ≤ #S) = 4 := by decide
  simp only [winValue, hlaw, ← sum_mul, majority, sum_boole, hcard]
  norm_num

end Election

end

end GameTheoryLib.Examples.ContinuousBlotto
