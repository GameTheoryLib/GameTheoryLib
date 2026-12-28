module

public import GameTheoryLib.Dynamic.Differential.Stochastic.Defs
public import GameTheoryLib.MathlibExtras.BrownianMotion

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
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
  {G : StochasticDifferentialGame ℝ A ℝ Unit} {V : ℝ × ℝ → ℝ} {C c σ : ℝ} {a : A}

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

/-- **Brownian motion with drift is a play.** Let the actions be constant, with a constant drift, a
constant volatility, and a running cost that only depends on time. Then `x₀ + c t + σ B(t)` is a
play for each smooth function `V` with bounded derivatives that agrees with the terminal cost.

Reference: Karatzas & Shreve, *Brownian Motion and Stochastic Calculus* (2nd ed., 1991), §3.3. -/
theorem isPlay_brownian (hB : IsPreBrownianReal B P) (hcont : ∀ ω, Continuous (B · ω))
    (hmeas : ∀ t, Measurable (B t)) (hV : ContDiff ℝ 2 V) (hC : ∀ z, ‖fderiv ℝ V z‖ ≤ C)
    (hC' : ∀ z, |fderiv ℝ (fun w => fderiv ℝ V w (0, 1)) z (0, 1)| ≤ C)
    (hT : 0 ≤ G.horizon) (hVT : ∀ y, V (G.horizon, y) = G.terminalCost y)
    (hc : ∀ t x, G.dynamics t x a = c) (hσ : ∀ t x, G.diffusion t x a () = σ)
    {cost : ℝ → ℝ} (hcost : ∀ t x, G.runningCost t x a = cost t) (hcost' : Continuous cost)
    (x₀ : ℝ) :
    G.IsPlay P V 0 (fun t ω => x₀ + c * t + σ * B t.toNNReal ω) fun _ _ => a := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hgen (t : ℝ) (ω : Ω) := generator_eq_driftGenerator (G := G) hV
    (hc t (x₀ + c * t + σ * B t.toNNReal ω)) (hσ t (x₀ + c * t + σ * B t.toNNReal ω))
  have hgc := continuous_driftGenerator c σ hV
  have hgb := abs_driftGenerator_le c σ hC hC'
  have hjoint : StronglyMeasurable fun z : ℝ × Ω => B z.1.toNNReal z.2 :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (t : ℝ) ω => B t.toNNReal ω) (fun ω => (hcont ω).comp continuous_real_toNNReal)
      fun t => (hmeas _).stronglyMeasurable
  have hend : Integrable (fun ω => V (G.horizon, x₀ + c * G.horizon +
      σ * B G.horizon.toNNReal ω)) P := by
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    refine Integrable.mono' (g := fun ω => |V 0| + C * (|G.horizon| + (|x₀ + c * G.horizon| +
      |σ| * |B G.horizon.toNNReal ω|))) ((integrable_const _).add (((integrable_const _).add
        ((integrable_const _).add ((hB.integrable_eval _).abs.const_mul _))).const_mul _))
      (hV.continuous.measurable.comp (measurable_const.prodMk (((hmeas _).const_mul σ).const_add
        _))).aestronglyMeasurable (.of_forall fun ω => ?_)
    refine (abs_le_add_mul_norm (hV.differentiable (by norm_num)) hC _).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hC₀) _)
    · exact le_add_of_nonneg_right (by positivity)
    · exact ((abs_add_le _ _).trans_eq (by rw [abs_mul])).trans
        (le_add_of_nonneg_left (abs_nonneg _))
  refine ⟨.of_forall fun ω => ?_, ?_, by simpa only [hVT] using hend, .of_forall fun ω => ?_, ?_,
    hend, ?_⟩
  · simp only [hcost]
    exact hcost'.intervalIntegrable _ _
  · simp only [hcost]
    exact integrable_const _
  · simp only [hgen]
    have := hcont ω
    exact Continuous.intervalIntegrable (hgc.comp (by fun_prop)) _ _
  · simp only [hgen, intervalIntegral.integral_of_le hT]
    refine Integrable.integral_prod_right (f := fun z : ℝ × Ω =>
      driftGenerator c σ V (z.1, x₀ + c * z.1 + σ * B z.1.toNNReal z.2)) ?_
    refine .of_bound (hgc.measurable.comp (measurable_fst.prodMk (((measurable_fst.const_mul
      c).const_add x₀).add (hjoint.measurable.const_mul σ)))).aestronglyMeasurable _
      (.of_forall fun z => hgb _)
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
