module

public import GameTheoryLib.Dynamic.Differential.Stochastic.Basic
public import GameTheoryLib.MathlibExtras.BrownianMotion

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Plays driven by Brownian motion

Consider a state on the line with one source of noise. If the actions do not change, and the drift
and the volatility are constant under these actions, then the state is a Brownian motion with drift.
This is a play in the sense of `StochasticDifferentialGame.IsPlay`, by Itô's formula in mean.

For feedback rules that depend on the state, the state solves a stochastic differential equation.
The existence of such solutions is not covered.
-/

namespace GameTheoryLib.StochasticDifferentialGame

public section

open MeasureTheory ProbabilityTheory MathlibExtras Set
open scoped NNReal

variable {A Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {G : StochasticDifferentialGame ℝ A ℝ Unit} {V : ℝ × ℝ → ℝ} {C c σ : ℝ} {k : ℕ} {a : A}

private theorem iteratedDeriv_two_line (hV : ContDiff ℝ 2 V) (t x : ℝ) :
    iteratedDeriv 2 (fun r : ℝ => V (t, x + r • σ)) 0 =
      σ ^ 2 * fderiv ℝ (fun w => fderiv ℝ V w (0, 1)) (t, x) (0, 1) := by
  have hline (r : ℝ) : HasDerivAt (fun r : ℝ => (t, x + r • σ)) (0, σ) r := by
    refine HasDerivAt.prodMk (hasDerivAt_const r t) ?_
    simpa using ((hasDerivAt_id' r).mul_const σ).const_add x
  have hσ : ((0 : ℝ), σ) = σ • ((0 : ℝ), (1 : ℝ)) := by simp
  have hV' : ContDiff ℝ 1 fun w => fderiv ℝ V w (0, 1) :=
    (hV.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h₁ : deriv (fun r : ℝ => V (t, x + r • σ)) =
      fun r => σ * fderiv ℝ V (t, x + r • σ) (0, 1) := by
    funext r
    have h := (hV.differentiable (by norm_num) (t, x + r • σ)).hasFDerivAt.comp_hasDerivAt r
      (f := fun r : ℝ => (t, x + r • σ)) (hline r)
    rw [hσ, map_smul, smul_eq_mul] at h
    exact h.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h₁]
  have h := (hV'.differentiable one_ne_zero (t, x + (0 : ℝ) • σ)).hasFDerivAt.comp_hasDerivAt 0
    (f := fun r : ℝ => (t, x + r • σ)) (hline 0)
  rw [hσ, map_smul, smul_eq_mul, zero_smul, add_zero] at h
  refine (h.const_mul σ).deriv.trans ?_
  ring

/-- If the drift is `c` and the volatility is `σ`, then the generator is that of a Brownian motion
with drift. -/
theorem generator_eq_driftGenerator (hV : ContDiff ℝ 2 V) {t x : ℝ}
    (hc : G.dynamics t x a = c) (hσ : G.diffusion t x a () = σ) :
    G.generator V t x a = driftGenerator c σ V (t, x) := by
  rw [generator, driftGenerator, Fintype.sum_unique, hc,
    show G.diffusion t x a default = σ from hσ, iteratedDeriv_two_line hV]
  ring

/-- **Brownian motion with drift is a play.** Let the actions be constant, with a constant drift and
a constant volatility. Then `x₀ + c t + σ B(t)` is a play for each twice continuously differentiable
`V` that agrees with the terminal cost, if the running cost and the derivatives of `V` have
polynomial growth. So the running cost and `V` can be quadratic.

Reference: Karatzas & Shreve, *Brownian Motion and Stochastic Calculus* (2nd ed., 1991), §3.3. -/
theorem isPlay_brownian (hB : IsPreBrownianReal B P) (hcont : ∀ ω, Continuous (B · ω))
    (hmeas : ∀ t, Measurable (B t)) (hV : ContDiff ℝ 2 V)
    (hC : ∀ z, ‖fderiv ℝ V z‖ ≤ C * (1 + ‖z‖) ^ k)
    (hC' : ∀ z, |fderiv ℝ (fun w => fderiv ℝ V w (0, 1)) z (0, 1)| ≤ C * (1 + ‖z‖) ^ k)
    (hT : 0 ≤ G.horizon) (hVT : ∀ y, V (G.horizon, y) = G.terminalCost y)
    (hc : ∀ t x, G.dynamics t x a = c) (hσ : ∀ t x, G.diffusion t x a () = σ)
    {cost : ℝ × ℝ → ℝ} (hcost : ∀ t x, G.runningCost t x a = cost (t, x))
    (hcost' : Continuous cost) (hcostC : ∀ z, |cost z| ≤ C * (1 + ‖z‖) ^ k) (x₀ : ℝ) :
    G.IsPlay P V 0 (fun t ω => x₀ + c * t + σ * B t.toNNReal ω) fun _ _ => a := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hgen (t : ℝ) (ω : Ω) := generator_eq_driftGenerator (G := G) hV
    (hc t (x₀ + c * t + σ * B t.toNNReal ω)) (hσ t (x₀ + c * t + σ * B t.toNNReal ω))
  have hgc := continuous_driftGenerator c σ hV
  have hgb := abs_driftGenerator_le c σ hC hC'
  have hend := integrable_comp_brownian x₀ c σ hB hV.continuous
    (abs_le_mul_pow_of_fderiv (hV.differentiable (by norm_num)) hC) hT
  have hpath {g : ℝ × ℝ → ℝ} (hg : Continuous g) (ω : Ω) : IntervalIntegrable
      (fun t => g (t, x₀ + c * t + σ * B t.toNNReal ω)) volume 0 G.horizon := by
    have := hcont ω
    exact Continuous.intervalIntegrable (hg.comp (by fun_prop)) _ _
  refine ⟨.of_forall fun ω => ?_, ?_, by simpa only [hVT] using hend, .of_forall fun ω => ?_, ?_,
    hend, ?_⟩
  · simpa only [hcost] using hpath hcost' ω
  · simp only [hcost, intervalIntegral.integral_of_le hT]
    exact (integrable_prod_brownian x₀ c σ hB hcont hmeas hcost' hcostC _).integral_prod_right
  · simpa only [hgen] using hpath hgc ω
  · simp only [hgen, intervalIntegral.integral_of_le hT]
    exact (integrable_prod_brownian x₀ c σ hB hcont hmeas hgc hgb G.horizon).integral_prod_right
  · simp only [hgen]
    rw [integral_brownian_eq_add x₀ c σ hB hcont hmeas hV hC hC' hT]
    congr 1
    have h₀ : ∀ᵐ ω ∂P, V (0, x₀ + c * 0 + σ * B (0 : ℝ).toNNReal ω) = V (0, x₀) := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
      rw [Real.toNNReal_zero, hω, mul_zero, mul_zero, add_zero, add_zero]
    rw [integral_congr_ae h₀]
    simp

end

end GameTheoryLib.StochasticDifferentialGame
