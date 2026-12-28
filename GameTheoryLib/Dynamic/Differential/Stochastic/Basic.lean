module

public import GameTheoryLib.Dynamic.Differential.Stochastic.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The mean cost of a play with noise

By the formula of Dynkin, the mean cost of a play is the mean of `V` at the start plus the mean of
the integral of the cost rate, up to the difference between `V` and the terminal cost at the end. So
the sign of the cost rate gives a bound on the mean cost.
-/

namespace GameTheoryLib.StochasticDifferentialGame

public section

open Set MeasureTheory

variable {X A ι Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
  (G : StochasticDifferentialGame X A ℝ ι)

/-- Noise adds half of the second derivatives to the cost rate of the game without noise. -/
theorem costRate_eq_add (V : ℝ × X → ℝ) (t : ℝ) (x : X) (a : A) :
    G.costRate V t x a = G.toDifferentialGame.costRate V t x a +
      (∑ i, iteratedDeriv 2 (fun r : ℝ => V (t, x + r • G.diffusion t x a i)) 0) / 2 :=
  (add_assoc _ _ _).symm

omit [Fintype ι] in
/-- A twice continuously differentiable function satisfies all conditions. -/
theorem IsTwiceRegular.of_contDiff {V : ℝ × X → ℝ} (hV : ContDiff ℝ 2 V) : G.IsTwiceRegular V where
  continuousOn := hV.continuous.continuousOn
  differentiableAt _ _ _ := hV.differentiable (by norm_num) _
  differentiableAt_deriv t _ x a i := by
    have h : ContDiff ℝ 2 fun r : ℝ => V (t, x + r • G.diffusion t x a i) :=
      hV.comp (by fun_prop)
    have h' : ContDiff ℝ 1 (deriv fun r : ℝ => V (t, x + r • G.diffusion t x a i)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp h).2.2
    exact h'.differentiable one_ne_zero 0

variable [MeasurableSpace Ω] {G} {P : Measure Ω} {V : ℝ × X → ℝ} {s : ℝ} {x : ℝ → Ω → X}
  {a : ℝ → Ω → A}

/-- The mean cost differs from the mean of `V` at the start by the integral of the cost rate, and by
the mean difference between the terminal cost and `V` at the end. -/
theorem IsPlay.expectedCost_eq_add (h : G.IsPlay P V s x a) :
    G.expectedCost P s x a = (∫ ω, V (s, x s ω) ∂P) +
      (∫ ω, (∫ t in s..G.horizon, G.costRate V t (x t ω) (a t ω)) ∂P) +
        ∫ ω, (G.terminalCost (x G.horizon ω) - V (G.horizon, x G.horizon ω)) ∂P := by
  have hrate : ∫ ω, (∫ t in s..G.horizon, G.costRate V t (x t ω) (a t ω)) ∂P =
      (∫ ω, (∫ t in s..G.horizon, G.runningCost t (x t ω) (a t ω)) ∂P) +
        ∫ ω, (∫ t in s..G.horizon, G.generator V t (x t ω) (a t ω)) ∂P := by
    rw [← integral_add h.integrable_runningCost h.integrable_generator]
    refine integral_congr_ae ?_
    filter_upwards [h.ae_runningCost, h.ae_generator] with ω h₁ h₂
    exact intervalIntegral.integral_add h₁ h₂
  rw [expectedCost, integral_add h.integrable_runningCost h.integrable_terminalCost, hrate,
    integral_sub h.integrable_terminalCost h.integrable_final, h.dynkin]
  ring

/-- If `V` is the terminal cost at the end, then the mean cost differs from the mean of `V` at the
start by the integral of the cost rate. -/
theorem IsPlay.expectedCost_eq (h : G.IsPlay P V s x a)
    (hT : ∀ y, V (G.horizon, y) = G.terminalCost y) :
    G.expectedCost P s x a = (∫ ω, V (s, x s ω) ∂P) +
      ∫ ω, (∫ t in s..G.horizon, G.costRate V t (x t ω) (a t ω)) ∂P := by
  simp [h.expectedCost_eq_add, hT]

/-- If the cost rate is never negative along a play, and `V` is at most the terminal cost at the
end, then the mean cost is at least the mean of `V` at the start. -/
theorem IsPlay.le_expectedCost (h : G.IsPlay P V s x a) (hs : s ≤ G.horizon)
    (hT : ∀ y, V (G.horizon, y) ≤ G.terminalCost y)
    (hrate : ∀ t ∈ Ioo s G.horizon, ∀ ω, 0 ≤ G.costRate V t (x t ω) (a t ω)) :
    ∫ ω, V (s, x s ω) ∂P ≤ G.expectedCost P s x a := by
  rw [h.expectedCost_eq_add, add_assoc]
  refine le_add_of_nonneg_right (add_nonneg (integral_nonneg fun ω => ?_)
    (integral_nonneg fun ω => sub_nonneg.mpr (hT _)))
  rw [Pi.zero_apply, intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun t ht => hrate t ht ω

/-- If the cost rate is never positive along a play, and `V` is at least the terminal cost at the
end, then the mean cost is at most the mean of `V` at the start. -/
theorem IsPlay.expectedCost_le (h : G.IsPlay P V s x a) (hs : s ≤ G.horizon)
    (hT : ∀ y, G.terminalCost y ≤ V (G.horizon, y))
    (hrate : ∀ t ∈ Ioo s G.horizon, ∀ ω, G.costRate V t (x t ω) (a t ω) ≤ 0) :
    G.expectedCost P s x a ≤ ∫ ω, V (s, x s ω) ∂P := by
  rw [h.expectedCost_eq_add, add_assoc]
  refine add_le_of_nonpos_right (add_nonpos (integral_nonpos fun ω => ?_)
    (integral_nonpos fun ω => sub_nonpos.mpr (hT _)))
  rw [Pi.zero_apply, intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonpos measurableSet_Ioo fun t ht => hrate t ht ω

end

end GameTheoryLib.StochasticDifferentialGame
