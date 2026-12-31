module

public import GameTheoryLib.Dynamic.Differential.Stochastic.LQ
public import GameTheoryLib.Examples.Dynamic.TugOfWar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A tug of war with noise

Add noise with the constant volatility `σ` to the tug of war. The value is now quadratic in the
position, so its second derivative is not zero, and noise is costly. Both players keep their rules,
and the value at time `t` grows by `2 σ² log ((3 - t) / 2)`.
-/

namespace GameTheoryLib.Examples.NoisyTugOfWar

public section

open Set ZeroSumDifferentialLQGame

/-- The tug of war in which one source of noise moves the point with the volatility `σ`. -/
@[expose] noncomputable def game (σ : ℝ) :
    StochasticDifferentialGame (Unit → ℝ) ((Unit → ℝ) × (Unit → ℝ)) ℝ Unit :=
  TugOfWar.linearQuadratic.toStochasticDifferentialGame (Real.sqrt 2) fun _ _ _ => σ

/-- The value without noise plus the cost of the noise until the end. -/
@[expose] noncomputable def value (σ : ℝ) (z : ℝ × (Unit → ℝ)) : ℝ :=
  2 * z.2 () ^ 2 / (3 - z.1) + 2 * σ ^ 2 * Real.log ((3 - z.1) / 2)

private theorem value_eq (σ : ℝ) : value σ = fun z =>
    quadraticValue (fun t => (2 / (3 - t)) • (1 : Matrix Unit Unit ℝ)) z +
      2 * σ ^ 2 * Real.log ((3 - z.1) / 2) := by
  funext z
  simp only [value, quadraticValue]
  simp [Matrix.smul_mulVec]
  ring

/-- **Noise is costly but does not change the rules.** The feedback rules of the game without noise
solve the equation of Isaacs with noise. -/
theorem solvesIsaacs (σ : ℝ) : (game σ).SolvesIsaacs (value σ)
    (TugOfWar.linearQuadratic.controller fun t => (2 / (3 - t)) • 1)
    (TugOfWar.linearQuadratic.disturbance (Real.sqrt 2) fun t => (2 / (3 - t)) • 1) := by
  rw [value_eq]
  refine TugOfWar.isRiccatiSolution.solvesIsaacs_toStochasticDifferentialGame (by simp)
    (fun _ _ => Matrix.PosDef.one) (c := fun t => 2 * σ ^ 2 * Real.log ((3 - t) / 2)) ?_
    (fun t ht => ?_) ?_
  · refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun t ht => ?_)
    linarith [show t ≤ 1 from ht.2]
  · have hne : 3 - t ≠ 0 := by linarith [show t < 1 from ht.2]
    refine ((((((hasDerivAt_id t).const_sub 3).div_const 2).log
      (div_ne_zero hne two_ne_zero))).const_mul _).congr_deriv ?_
    simp [Matrix.smul_mulVec]
    field_simp
  · norm_num [TugOfWar.linearQuadratic]

end

end GameTheoryLib.Examples.NoisyTugOfWar
