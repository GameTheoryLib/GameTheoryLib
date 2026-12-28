module

public import GameTheoryLib.Dynamic.Differential.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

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

omit [Fintype ι] in
/-- A function of time and state whose generator is meaningful: it is continuous until the end, and
at interior times it is differentiable and has second derivatives in the directions of the noise.
Mathlib sets a missing derivative to zero, so the generator alone does not show that the derivatives
exist. -/
structure IsTwiceRegular (V : ℝ × X → ℝ) : Prop extends G.toDifferentialGame.IsRegular V where
  /-- The second derivatives in the directions of the noise exist. -/
  differentiableAt_deriv : ∀ t ∈ Ioo 0 G.horizon, ∀ x a i,
    DifferentiableAt ℝ (deriv fun r : ℝ => V (t, x + r • G.diffusion t x a i)) 0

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

end StochasticDifferentialGame

end

end GameTheoryLib
