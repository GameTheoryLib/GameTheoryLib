module

public import GameTheoryLib.Information.Communication.KernelCheapTalk

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Why equilibrium needs finite expected loss

Two players want the same state-dependent action. Truthful communication achieves
zero loss. Under pooling every receiver policy has infinite loss, even though
action one strictly improves on action zero in every state. Both unilateral
inequalities alone would accept pooling with action zero.
-/

namespace GameTheoryLib.Examples.InfiniteLoss

@[expose] public section

open MeasureTheory ProbabilityTheory SenderReceiverGame
open scoped ENNReal

/-- State `n` has probability `2^(-(n+1))`. -/
noncomputable def prior : Measure ℕ :=
  Measure.sum fun n => (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n

instance : IsProbabilityMeasure prior := ⟨by
  simp [prior, Measure.sum_apply, ENNReal.tsum_geometric_add_one, ENNReal.inv_mul_cancel]⟩

/-- A wrong guess costs the reciprocal of the state's probability.
Action zero costs one extra unit. -/
noncomputable def payoff (n a : ℕ) : ℝ :=
  if a = n + 2 then 0 else -(2 : ℝ) ^ (n + 1) - if a = 0 then 1 else 0

/-- Both players seek the action two above the true state. -/
noncomputable def game : SenderReceiverGame ℕ ℕ := ⟨payoff, payoff⟩

/-- The constant message or action zero. -/
noncomputable def pool : Kernel ℕ ℕ := Kernel.const ℕ (Measure.dirac 0)

instance : IsMarkovKernel pool := by unfold pool; infer_instance

/-- The sender reports the true state. -/
noncomputable def report : Kernel ℕ ℕ := Kernel.deterministic id measurable_id

instance : IsMarkovKernel report := by unfold report; infer_instance

/-- The receiver takes the action appropriate to the report. -/
noncomputable def guess : Kernel ℕ ℕ :=
  Kernel.deterministic (fun n => n + 2) (measurable_of_countable _)

instance : IsMarkovKernel guess := by unfold guess; infer_instance

private theorem payoff_nonpos (n a : ℕ) : payoff n a ≤ 0 := by
  have : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  unfold payoff
  split_ifs <;> linarith

/-- The pooling action is strictly dominated at every state. -/
theorem payoff_zero_lt_one (n : ℕ) : payoff n 0 < payoff n 1 := by
  simp only [payoff, show (0 : ℕ) ≠ n + 2 by omega, show 1 ≠ n + 2 by omega, one_ne_zero,
    ↓reduceIte]
  linarith

/-- The separating pair achieves zero loss for both players. -/
theorem risk_report_guess : kernelRisk prior report guess 0 payoff = 0 := by
  simp [kernelRisk, report, guess, Kernel.lintegral_deterministic, payoff]

/-- Truthful reporting is an equilibrium against all Markov deviations. -/
theorem equilibrium_report_guess : game.IsKernelCheapTalkEquilibrium prior report guess 0 0 := by
  have hfin : kernelRisk prior report guess 0 payoff ≠ ∞ := by simp [risk_report_guess]
  refine ⟨measurable_of_countable _, measurable_of_countable _, ae_of_all _ payoff_nonpos,
    ae_of_all _ payoff_nonpos, hfin, hfin, ?_, ?_⟩
  · intro τ hτ
    simp [game, risk_report_guess]
  · intro τ hτ
    simp [game, risk_report_guess]

-- Every fixed action misses the correct guess on the whole tail starting at state a.
private theorem fixed_action (a : ℕ) : ∫⁻ n, ENNReal.ofReal (0 - payoff n a) ∂prior = ∞ := by
  rw [prior, lintegral_sum_measure]
  apply top_le_iff.mp
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective
    (f := fun n : ℕ => n + a) (fun _ _ h => Nat.add_right_cancel h) _)
  have he : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ∞ := by simp
  rw [← he]
  apply tsum_le_tsum
  intro n
  dsimp only
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have h : (2 : ℝ≥0∞) ^ (n + a + 1) ≤ ENNReal.ofReal (0 - payoff (n + a) a) := by
    have e : (2 : ℝ≥0∞) ^ (n + a + 1) = ENNReal.ofReal ((2 : ℝ) ^ (n + a + 1)) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      simp
    rw [e]
    apply ENNReal.ofReal_le_ofReal
    unfold payoff
    rw [ite_eq_right (show a ≠ n + a + 2 by omega)]
    split <;> linarith
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← mul_pow, ENNReal.inv_mul_cancel] <;> simp

/-- Every randomized reply has infinite loss when the sender pools.
In particular, pooling is an infinite-loss deviation against `guess`. -/
theorem risk_pool (ρ : Kernel ℕ ℕ) [IsMarkovKernel ρ] : kernelRisk prior pool ρ 0 payoff = ∞ := by
  simp only [kernelRisk, pool, Kernel.const_apply, lintegral_dirac]
  rw [lintegral_lintegral_swap (measurable_of_countable _).aemeasurable]
  simp only [fixed_action, lintegral_const, measure_univ, mul_one]

/-- Both extended comparisons hold for the dominated pooling pair. -/
theorem pooling_comparisons (τ : Kernel ℕ ℕ) [IsMarkovKernel τ] :
    kernelRisk prior pool pool 0 payoff ≤ kernelRisk prior τ pool 0 payoff ∧
    kernelRisk prior pool pool 0 payoff ≤ kernelRisk prior pool τ 0 payoff := by
  constructor
  · simp [kernelRisk, pool]
  · rw [risk_pool, risk_pool]

/-- No choice of payoff bounds can make the pooling pair an equilibrium. -/
theorem not_equilibrium_pool (s r : ℝ) : ¬ game.IsKernelCheapTalkEquilibrium prior pool pool s r :=
  fun h => (h.change_bounds payoff_nonpos payoff_nonpos).receiver_finite (risk_pool pool)

end

end GameTheoryLib.Examples.InfiniteLoss
