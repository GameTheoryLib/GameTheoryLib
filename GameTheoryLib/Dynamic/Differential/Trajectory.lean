module

public import GameTheoryLib.Dynamic.Differential.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import GameTheoryLib.MathlibExtras.LipschitzODE

/-!
# Feedback rules with a play

The verification theorems for differential games compare the plays that exist. Under a feedback
rule, a play is a solution of a differential equation. If the velocity under the rule is Lipschitz
in the state and continuous in time, then the rule has a play from every time and state.

The rule may also depend on time alone in some components. So the theorem covers a feedback rule of
one player against a given path of actions of the other player.
-/

namespace GameTheoryLib.DifferentialGame

public section

open Set
open scoped NNReal

variable {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {G : DifferentialGame X A ℝ} {p : ℝ → X → A} {K : ℝ≥0} {s : ℝ}

/-- **Existence of plays.** If the velocity under the rule `p` is Lipschitz in the state, with one
constant for all times, and continuous in time, and the running cost under `p` is continuous, then
`p` has a play from every state.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §5.3, Theorem 5.1. -/
theorem exists_isPlay (hs : s ≤ G.horizon)
    (hf : ∀ t ∈ Icc s G.horizon, LipschitzWith K fun x => G.dynamics t x (p t x))
    (hc : ∀ x, ContinuousOn (fun t => G.dynamics t x (p t x)) (Icc s G.horizon))
    (hcost : ContinuousOn (fun z : ℝ × X => G.runningCost z.1 z.2 (p z.1 z.2))
      (Icc s G.horizon ×ˢ univ)) (x₀ : X) :
    ∃ x : ℝ → X, x s = x₀ ∧ G.IsPlay s x fun t => p t (x t) := by
  obtain ⟨x, hx₀, hx⟩ := MathlibExtras.exists_forall_hasDerivWithinAt_Icc hs hf hc x₀
  have hcont : ContinuousOn x (Icc s G.horizon) := fun t ht => (hx t ht).continuousWithinAt
  refine ⟨x, hx₀, hcont, fun t ht => ?_, ?_⟩
  · exact ((hx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  · refine ContinuousOn.intervalIntegrable_of_Icc hs ?_
    exact hcost.comp (continuousOn_id.prodMk hcont) fun t ht => ⟨ht, mem_univ _⟩

end

end GameTheoryLib.DifferentialGame
