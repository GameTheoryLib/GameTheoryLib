module

public import GameTheoryLib.Dynamic.Differential.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stochastic differential games

The state of a differential game is also moved by independent sources of noise. The game is written
as `dX = f(t, X, a) dt + ∑ᵢ σᵢ(t, X, a) dWᵢ`, where the `Wᵢ` are independent Brownian motions.

The only fact about such an equation that verification theorems need is the formula of Dynkin: the
mean of `V` changes at the mean rate given by the generator, which adds second derivatives of `V` to
the derivative along the drift. Itô's formula gives this if the stochastic integral has mean zero.
Here a play is a process that satisfies the formula of Dynkin for a given `V`. In the martingale
problem of Stroock and Varadhan, such formulas for many test functions define weak solutions. The
formula for `V` alone is enough here, and it can be stated without a stochastic integral.
-/

namespace GameTheoryLib

@[expose] public section

open Set MeasureTheory

/-- A differential game with noise. For each source of noise, the diffusion gives the direction and
the size in which it moves the state.

Reference: Fleming & Soner, *Controlled Markov Processes and Viscosity Solutions* (2nd ed., 2006),
ch. IV. -/
structure StochasticDifferentialGame (X A C ι : Type*) extends DifferentialGame X A C where
  /-- The effect of each source of noise on the state. -/
  diffusion : ℝ → X → A → ι → X

namespace StochasticDifferentialGame

variable {X A ι Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
  (G : StochasticDifferentialGame X A ℝ ι)

/-- The generator: the mean rate at which `V` changes if the joint action is `a`. The noise
contributes half of the second derivatives of `V` in its directions. -/
noncomputable def generator (V : ℝ × X → ℝ) (t : ℝ) (x : X) (a : A) : ℝ :=
  fderiv ℝ V (t, x) (1, G.dynamics t x a) +
    (∑ i, iteratedDeriv 2 (fun r : ℝ => V (t, x + r • G.diffusion t x a i)) 0) / 2

/-- The running cost plus the mean rate at which `V` changes. -/
noncomputable def costRate (V : ℝ × X → ℝ) (t : ℝ) (x : X) (a : A) : ℝ :=
  G.runningCost t x a + G.generator V t x a

/-- Noise adds half of the second derivatives to the cost rate of the game without noise. -/
theorem costRate_eq_add (V : ℝ × X → ℝ) (t : ℝ) (x : X) (a : A) :
    G.costRate V t x a = G.toDifferentialGame.costRate V t x a +
      (∑ i, iteratedDeriv 2 (fun r : ℝ => V (t, x + r • G.diffusion t x a i)) 0) / 2 :=
  (add_assoc _ _ _).symm

omit [Fintype ι] in
/-- A function of time and state whose generator is meaningful: it is continuous until the end, and
at interior times it is differentiable and has second derivatives in the directions of the noise.
Mathlib sets a missing derivative to zero, so the generator alone does not show that the derivatives
exist. -/
structure IsTwiceSmooth (V : ℝ × X → ℝ) : Prop extends G.toDifferentialGame.IsSmooth V where
  /-- The second derivatives in the directions of the noise exist. -/
  differentiableAt_deriv : ∀ t ∈ Ioo 0 G.horizon, ∀ x a i,
    DifferentiableAt ℝ (deriv fun r : ℝ => V (t, x + r • G.diffusion t x a i)) 0

omit [Fintype ι] in
/-- A twice continuously differentiable function satisfies all conditions. -/
theorem IsTwiceSmooth.of_contDiff {V : ℝ × X → ℝ} (hV : ContDiff ℝ 2 V) : G.IsTwiceSmooth V where
  continuousOn := hV.continuous.continuousOn
  differentiableAt _ _ _ := hV.differentiable (by norm_num) _
  differentiableAt_deriv t _ x a i := by
    have h : ContDiff ℝ 2 fun r : ℝ => V (t, x + r • G.diffusion t x a i) :=
      hV.comp (by fun_prop)
    have h' : ContDiff ℝ 1 (deriv fun r : ℝ => V (t, x + r • G.diffusion t x a i)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp h).2.2
    exact h'.differentiable one_ne_zero 0

variable [MeasurableSpace Ω]

/-- The random path `x` and the random actions `a` are a play for `V` from time `s`: the costs have
means, and `V` satisfies the formula of Dynkin. For a solution of the stochastic differential
equation, this is Itô's formula together with a stochastic integral of mean zero.

Reference: Fleming & Soner, *Controlled Markov Processes and Viscosity Solutions* (2nd ed., 2006),
ch. III. -/
structure IsPlay (P : Measure Ω) (V : ℝ × X → ℝ) (s : ℝ) (x : ℝ → Ω → X) (a : ℝ → Ω → A) :
    Prop where
  /-- On almost every path, the running cost has an integral. -/
  ae_runningCost : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => G.runningCost t (x t ω) (a t ω))
    volume s G.horizon
  /-- The total running cost has a mean. -/
  integrable_runningCost :
    Integrable (fun ω => ∫ t in s..G.horizon, G.runningCost t (x t ω) (a t ω)) P
  /-- The terminal cost has a mean. -/
  integrable_terminalCost : Integrable (fun ω => G.terminalCost (x G.horizon ω)) P
  /-- On almost every path, the generator has an integral. -/
  ae_generator : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => G.generator V t (x t ω) (a t ω))
    volume s G.horizon
  /-- The integral of the generator has a mean. -/
  integrable_generator :
    Integrable (fun ω => ∫ t in s..G.horizon, G.generator V t (x t ω) (a t ω)) P
  /-- The value at the end has a mean. -/
  integrable_final : Integrable (fun ω => V (G.horizon, x G.horizon ω)) P
  /-- The formula of Dynkin. -/
  dynkin : ∫ ω, V (G.horizon, x G.horizon ω) ∂P = (∫ ω, V (s, x s ω) ∂P) +
    ∫ ω, (∫ t in s..G.horizon, G.generator V t (x t ω) (a t ω)) ∂P

/-- The mean of the cost from time `s` until the end. -/
noncomputable def expectedCost (P : Measure Ω) (s : ℝ) (x : ℝ → Ω → X) (a : ℝ → Ω → A) : ℝ :=
  ∫ ω, ((∫ t in s..G.horizon, G.runningCost t (x t ω) (a t ω)) +
    G.terminalCost (x G.horizon ω)) ∂P

variable {G} {P : Measure Ω} {V : ℝ × X → ℝ} {s : ℝ} {x : ℝ → Ω → X} {a : ℝ → Ω → A}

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

end StochasticDifferentialGame

end

end GameTheoryLib
