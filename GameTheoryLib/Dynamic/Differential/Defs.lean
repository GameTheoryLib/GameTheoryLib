module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Differential games

The state moves in continuous time, and its velocity depends on the time, the state and the joint
action. Costs are paid at a rate until the end of the game, and a last cost depends on the final
state. As in `DynamicGame`, the joint action can be a pair or a profile of many players.

A play is a continuous path of the state with its actions. The equation of motion holds for right
derivatives, so actions may jump. If a function of time and state does not fall faster than the
cost is paid, then it is a lower bound for the cost of every play, and the other way round.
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
and differentiable at interior times. -/
structure IsSmooth (V : ℝ × X → ℝ) : Prop where
  /-- Continuity includes the final time. -/
  continuousOn : ContinuousOn V (Icc 0 G.horizon ×ˢ univ)
  /-- The derivative is taken in time and state together. -/
  differentiableAt : ∀ t ∈ Ioo 0 G.horizon, ∀ x, DifferentiableAt ℝ V (t, x)

/-- The running cost plus the rate at which `V` changes if the joint action is `a`. The rate of
change includes the derivative in time. -/
noncomputable def costRate (V : ℝ × X → ℝ) (t : ℝ) (x : X) (a : A) : ℝ :=
  G.runningCost t x a + fderiv ℝ V (t, x) (1, G.dynamics t x a)

variable {G} {V : ℝ × X → ℝ} {s : ℝ} {x : ℝ → X} {a : ℝ → A}

private theorem IsPlay.continuousOn_comp (h : G.IsPlay s x a) (hV : G.IsSmooth V) (hs : 0 ≤ s) :
    ContinuousOn (fun t => V (t, x t)) (Icc s G.horizon) :=
  hV.continuousOn.comp (continuousOn_id.prodMk h.continuousOn) fun _ ht =>
    ⟨⟨hs.trans ht.1, ht.2⟩, mem_univ _⟩

private theorem IsPlay.hasDerivWithinAt_comp (h : G.IsPlay s x a) (hV : G.IsSmooth V) (hs : 0 ≤ s)
    {t : ℝ} (ht : t ∈ Ioo s G.horizon) :
    HasDerivWithinAt (fun t => V (t, x t))
      (fderiv ℝ V (t, x t) (1, G.dynamics t (x t) (a t))) (Ioi t) t :=
  (hV.differentiableAt t ⟨hs.trans_lt ht.1, ht.2⟩ (x t)).hasFDerivAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t _).prodMk (h.hasDerivWithinAt t ht))

/-- If the running cost pays for every decrease of `V`, then `V` is a lower bound for the cost. -/
theorem IsPlay.le_cost (h : G.IsPlay s x a) (hV : G.IsSmooth V) (hs : s ∈ Icc 0 G.horizon)
    (hT : ∀ y, V (G.horizon, y) ≤ G.terminalCost y)
    (hrate : ∀ t ∈ Ioo s G.horizon, 0 ≤ G.costRate V t (x t) (a t)) :
    V (s, x s) ≤ G.cost s x a := by
  have hint := ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mp h.integrable).neg
  have := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hs.2
    (h.continuousOn_comp hV hs.1) (fun t ht => h.hasDerivWithinAt_comp hV hs.1 ht) hint
    fun t ht => neg_le_iff_add_nonneg'.mpr (hrate t ht)
  simp only [Pi.neg_apply] at this
  rw [intervalIntegral.integral_neg] at this
  rw [cost]
  linarith [hT (x G.horizon)]

/-- If `V` falls at least as fast as the running cost is paid, then `V` is an upper bound for the
cost. -/
theorem IsPlay.cost_le (h : G.IsPlay s x a) (hV : G.IsSmooth V) (hs : s ∈ Icc 0 G.horizon)
    (hT : ∀ y, G.terminalCost y ≤ V (G.horizon, y))
    (hrate : ∀ t ∈ Ioo s G.horizon, G.costRate V t (x t) (a t) ≤ 0) :
    G.cost s x a ≤ V (s, x s) := by
  have hint := ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mp h.integrable).neg
  have := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs.2
    (h.continuousOn_comp hV hs.1) (fun t ht => h.hasDerivWithinAt_comp hV hs.1 ht) hint
    fun t ht => le_neg_iff_add_nonpos_left.mpr (hrate t ht)
  simp only [Pi.neg_apply] at this
  rw [intervalIntegral.integral_neg] at this
  rw [cost]
  linarith [hT (x G.horizon)]

end DifferentialGame

end

end GameTheoryLib
