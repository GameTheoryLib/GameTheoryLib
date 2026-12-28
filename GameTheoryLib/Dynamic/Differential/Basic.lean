module

public import GameTheoryLib.Dynamic.Differential.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Bounds on the cost of a differential game

If a function of time and state does not fall faster than the cost is paid, then it is a lower bound
for the cost of every play, and the other way round. All verification theorems for differential
games use these two bounds.
-/

namespace GameTheoryLib.DifferentialGame

public section

open Set

variable {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : DifferentialGame X A ℝ}
  {V : ℝ × X → ℝ} {s : ℝ} {x : ℝ → X} {a : ℝ → A}

private theorem IsPlay.continuousOn_comp (h : G.IsPlay s x a) (hV : G.IsRegular V) (hs : 0 ≤ s) :
    ContinuousOn (fun t => V (t, x t)) (Icc s G.horizon) :=
  hV.continuousOn.comp (continuousOn_id.prodMk h.continuousOn) fun _ ht =>
    ⟨⟨hs.trans ht.1, ht.2⟩, mem_univ _⟩

private theorem IsPlay.hasDerivWithinAt_comp (h : G.IsPlay s x a) (hV : G.IsRegular V) (hs : 0 ≤ s)
    {t : ℝ} (ht : t ∈ Ioo s G.horizon) :
    HasDerivWithinAt (fun t => V (t, x t))
      (fderiv ℝ V (t, x t) (1, G.dynamics t (x t) (a t))) (Ioi t) t :=
  (hV.differentiableAt t ⟨hs.trans_lt ht.1, ht.2⟩ (x t)).hasFDerivAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t _).prodMk (h.hasDerivWithinAt t ht))

/-- If the running cost pays for every decrease of `V`, then `V` is a lower bound for the cost. -/
theorem IsPlay.le_cost (h : G.IsPlay s x a) (hV : G.IsRegular V) (hs : s ∈ Icc 0 G.horizon)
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
theorem IsPlay.cost_le (h : G.IsPlay s x a) (hV : G.IsRegular V) (hs : s ∈ Icc 0 G.horizon)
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

end

end GameTheoryLib.DifferentialGame
