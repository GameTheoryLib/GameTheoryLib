module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Differential games

The state moves in continuous time, and its velocity depends on the time, the state and the joint
action. Costs are paid at a rate until the end of the game, and a last cost depends on the final
state. As in `DynamicGame`, the joint action can be a pair or a profile of many players.

A play is a continuous path of the state with its actions. The equation of motion holds for right
derivatives, so actions may jump.
-/

namespace GameTheoryLib

@[expose] public section

open Set

/-- A deterministic game in continuous time from time `0` to the horizon, with states in `X`, joint
actions in `A` and costs in `C`.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §5.3. -/
structure DifferentialGame (X A C : Type*) where
  /-- The time at which the game ends. -/
  horizon : ℝ
  /-- The velocity of the state. -/
  dynamics : ℝ → X → A → X
  /-- The cost per unit of time. -/
  runningCost : ℝ → X → A → C
  /-- The cost of the final state. -/
  terminalCost : X → C

namespace DifferentialGame

variable {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The state path `x` and the actions `a` are a play from time `s`: the path is continuous and
follows the equation of motion, and the running cost has an integral. -/
structure IsPlay (G : DifferentialGame X A ℝ) (s : ℝ) (x : ℝ → X) (a : ℝ → A) : Prop where
  /-- The state has no jumps. -/
  continuousOn : ContinuousOn x (Icc s G.horizon)
  /-- The right derivative of the state is given by the dynamics. -/
  hasDerivWithinAt : ∀ t ∈ Ioo s G.horizon,
    HasDerivWithinAt x (G.dynamics t (x t) (a t)) (Ioi t) t
  /-- The running cost can be integrated. -/
  integrable : IntervalIntegrable (fun t => G.runningCost t (x t) (a t))
    MeasureTheory.volume s G.horizon

variable (G : DifferentialGame X A ℝ)

/-- The cost from time `s` until the end.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §5.3. -/
noncomputable def cost (s : ℝ) (x : ℝ → X) (a : ℝ → A) : ℝ :=
  (∫ t in s..G.horizon, G.runningCost t (x t) (a t)) + G.terminalCost (x G.horizon)

/-- A function of time and state that can be used to bound costs: it is continuous until the end,
and differentiable at interior times. The derivative does not have to be continuous. -/
structure IsRegular (V : ℝ × X → ℝ) : Prop where
  /-- Continuity includes the final time. -/
  continuousOn : ContinuousOn V (Icc 0 G.horizon ×ˢ univ)
  /-- The derivative is taken in time and state together. -/
  differentiableAt : ∀ t ∈ Ioo 0 G.horizon, ∀ x, DifferentiableAt ℝ V (t, x)

/-- The running cost plus the rate at which `V` changes if the joint action is `a`. The rate of
change includes the derivative in time.

This is `∂ₜV + H`, the derivative in time plus the Hamiltonian. So it is the residual of the
Hamilton–Jacobi–Bellman equation, and of the Hamilton–Jacobi–Isaacs equation at a saddle point. -/
noncomputable def costRate (V : ℝ × X → ℝ) (t : ℝ) (x : X) (a : A) : ℝ :=
  G.runningCost t x a + fderiv ℝ V (t, x) (1, G.dynamics t x a)

end DifferentialGame

end

end GameTheoryLib
