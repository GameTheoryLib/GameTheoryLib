module

public import GameTheoryLib.Dynamic.Differential.Stochastic.Contract

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example: when is it worth to pay for effort?

There is one battlefield and no hacker. The principal earns `p ≥ 0` from each unit of effort there,
and a budget `α` costs `lam / 2 * α ^ 2`. The agent keeps the budget unless the contract pays at
least one for each unit of effort. Such a contract moves risk to the agent, which costs `γ / 2`.

So the principal has two choices. Without incentives, the agent keeps the budget `1 / lam`, which
lowers the payment by the same amount. With incentives, the budget is `p / lam`. Incentives are
worth their cost if and only if `p ^ 2 ≥ 1 + lam * γ`.
-/

namespace GameTheoryLib.Examples.HiredDefender

@[expose] public section

open Contract Filter MathlibExtras Matrix
open scoped Topology

variable {γ lam p : ℝ}

/-- The rate of the principal for the budget `α` and the sensitivity `z` of the contract. -/
noncomputable def rate (γ lam p α z : ℝ) : ℝ :=
  principalRate (ι := Unit) γ (fun α => lam / 2 * α ^ 2) (fun _ => p) α (fun _ => z) 0

private theorem rate_eq (α z : ℝ) : rate γ lam p α z =
    (if 1 < z then α * p else α) - γ / 2 * z ^ 2 - lam / 2 * α ^ 2 := by
  have h : focus α ((fun _ : Unit => z) - 1) = fun _ => if 1 < z then α else 0 := by
    funext i
    unfold focus
    by_cases hz : 1 < z
    · rw [dite_eq_left ⟨(), by simpa using hz, by simp⟩]
      simp [hz]
    · rw [dite_eq_right (by simpa using hz)]
      simp [hz]
  rw [rate, principalRate, h]
  split_ifs <;> simp [dotProduct, sq]

/-- A contract without incentives and with the budget `1 / lam`. -/
theorem rate_without_incentives (hlam : 0 < lam) : rate γ lam p (1 / lam) 0 = 1 / (2 * lam) := by
  rw [rate_eq, ite_eq_right (by norm_num)]
  field_simp
  ring

/-- No contract is better than the better one of the two choices. With incentives, the value
`p ^ 2 / (2 * lam) - γ / 2` is only reached in the limit, because this agent keeps the budget if
both uses are equally good. -/
theorem rate_le (hlam : 0 < lam) (hγ : 0 ≤ γ) (hp : 0 ≤ p) {α : ℝ} (hα : 0 ≤ α) (z : ℝ) :
    rate γ lam p α z ≤ max (1 / (2 * lam)) (p ^ 2 / (2 * lam) - γ / 2) := by
  rw [rate_eq]
  split_ifs with hz
  · have h := mul_sub_sq_le hlam hα p
    rw [max_eq_left hp] at h
    refine le_max_of_le_right ?_
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ z ^ 2 by nlinarith) hγ]
  · have h := mul_sub_sq_le hlam hα 1
    rw [max_eq_left zero_le_one, one_pow, mul_one] at h
    refine le_max_of_le_left ?_
    nlinarith [mul_nonneg hγ (sq_nonneg z)]

/-- A contract with incentives and with the budget `p / lam`. The rate is larger for a smaller
sensitivity `z`. -/
theorem rate_with_incentives (hlam : 0 < lam) {z : ℝ} (hz : 1 < z) :
    rate γ lam p (p / lam) z = p ^ 2 / (2 * lam) - γ / 2 * z ^ 2 := by
  rw [rate_eq, ite_eq_left hz]
  field_simp
  ring

/-- With incentives, the value `p ^ 2 / (2 * lam) - γ / 2` is the limit if the sensitivity decreases
to one. -/
theorem tendsto_rate (hlam : 0 < lam) : Tendsto (fun z => rate γ lam p (p / lam) z) (𝓝[>] 1)
    (𝓝 (p ^ 2 / (2 * lam) - γ / 2)) := by
  have h : Continuous fun z : ℝ => p ^ 2 / (2 * lam) - γ / 2 * z ^ 2 := by fun_prop
  have h₁ := (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  rw [one_pow, mul_one] at h₁
  refine h₁.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (rate_with_incentives hlam hz).symm

/-- **The best rate.** The bound in `rate_le` is the supremum over all budgets and sensitivities. -/
theorem isLUB_rate (hlam : 0 < lam) (hγ : 0 ≤ γ) (hp : 0 ≤ p) :
    IsLUB {r | ∃ α z, 0 ≤ α ∧ rate γ lam p α z = r}
      (max (1 / (2 * lam)) (p ^ 2 / (2 * lam) - γ / 2)) := by
  refine ⟨?_, fun r hr => max_le ?_ ?_⟩
  · rintro _ ⟨α, z, hα, rfl⟩
    exact rate_le hlam hγ hp hα z
  · exact hr ⟨1 / lam, 0, by positivity, rate_without_incentives hlam⟩
  · exact le_of_tendsto (tendsto_rate hlam)
      (.of_forall fun z => hr ⟨p / lam, z, by positivity, rfl⟩)

/-- Incentives are at least as good as no incentives if and only if `1 + lam * γ ≤ p ^ 2`. -/
theorem incentives_iff (hlam : 0 < lam) :
    1 / (2 * lam) ≤ p ^ 2 / (2 * lam) - γ / 2 ↔ 1 + lam * γ ≤ p ^ 2 := by
  have h : p ^ 2 / (2 * lam) - γ / 2 = (p ^ 2 - lam * γ) / (2 * lam) := by field_simp
  rw [h, div_le_div_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith

end

end GameTheoryLib.Examples.HiredDefender
