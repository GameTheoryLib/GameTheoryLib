module

public import GameTheoryLib.Information.Bayesian.Defs
public import GameTheoryLib.NormalForm.Correlated

import GameTheoryLib.MathlibExtras.EmpiricalLaw

/-!
# Correlated equilibria as Bayesian equilibria

Let the types be private signals that do not affect the payoffs. In a Bayesian equilibrium, the
players use the correlation of their signals, and the law of the actions is a correlated
equilibrium of the game without signals. Conversely, let a mediator draw a profile from a law `μ`
and tell each player only their own action. To follow all recommendations is a Bayesian
equilibrium if and only if `μ` is a correlated equilibrium.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Function MathlibExtras

variable {N : Type*} (G : StrategicGame N ℝ)

/-- The players observe private signals with the law `p`, and then they play `G`. -/
@[expose]
def withSignals {T : N → Type*} (p : StdSimplex ℝ (∀ i, T i)) : BayesianGame N T where
  action i _ := G.strategy i
  prior := p
  payoff _ := G.payoff

variable [Fintype N] [DecidableEq N]

/-- The law of the actions if the players use the strategies `σ`. -/
@[expose]
noncomputable def actionLaw {T : N → Type*} (p : StdSimplex ℝ (∀ i, T i))
    (σ : ∀ i, T i → MixedStrategy (G.strategy i)) : StdSimplex ℝ G.Profile :=
  p.iConvexComb fun t => independentProduct fun i => σ i (t i)

private theorem iConvexComb_actionLaw {T : N → Type*} (p : StdSimplex ℝ (∀ i, T i))
    (σ : ∀ i, T i → MixedStrategy (G.strategy i)) (i : N) :
    ((G.actionLaw p σ).iConvexComb fun s => G.payoff s i) =
      (G.withSignals p).exAntePayoff σ i := by
  rw [actionLaw, ← iConvexComb_assoc]
  exact iConvexComb_congr fun t _ => iConvexComb_independentProduct _ _

/-- **Private signals lead to correlated equilibria.** In every Bayesian equilibrium of a game
with signals that do not affect the payoffs, the law of the actions is a correlated
equilibrium. -/
theorem isCorrelatedEquilibrium_actionLaw {T : N → Type*} [∀ i, Finite (T i)]
    [∀ i, DecidableEq (T i)] {p : StdSimplex ℝ (∀ i, T i)}
    {σ : ∀ i, T i → MixedStrategy (G.strategy i)}
    (h : (G.withSignals p).IsBayesianEquilibrium σ) :
    G.IsCorrelatedEquilibrium (G.actionLaw p σ) := by
  intro i f
  rw [add_zero, iConvexComb_actionLaw]
  refine le_of_eq_of_le ?_ ((G.withSignals p).isNashEquilibrium_exAnteGame_iff.mpr h i
    fun τ => (σ i τ).map f)
  refine Eq.trans ?_ (G.iConvexComb_actionLaw p (update σ i fun τ => (σ i τ).map f) i)
  rw [actionLaw, actionLaw, ← iConvexComb_assoc, ← iConvexComb_assoc]
  refine iConvexComb_congr fun t _ => ?_
  let g (j : N) : G.strategy j → G.strategy j := update (fun _ => id) i f j
  have hg : (fun j => (σ j (t j)).map (g j)) =
      fun j => update σ i (fun τ => (σ i τ).map f) j (t j) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [g]
    · simp [g, hj]
  rw [← hg, ← map_independentProduct, iConvexComb_map]
  refine iConvexComb_congr fun s _ => congrArg (G.payoff · i) (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp [g]
  · simp [g, hj]

/-- **Correlated equilibria are the laws that players obey.** A mediator draws a profile from `μ`
and tells each player only their own action. To follow the recommendations is a Bayesian
equilibrium if and only if `μ` is a correlated equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 8.4 and
Theorem 8.5. -/
theorem isBayesianEquilibrium_recommendation_iff [∀ i, DecidableEq (G.strategy i)]
    {μ : StdSimplex ℝ G.Profile} :
    (G.withSignals μ).IsBayesianEquilibrium ((G.withSignals μ).pure fun _ a => a) ↔
      G.IsCorrelatedEquilibrium μ := by
  rw [isCorrelatedEquilibrium_iff]
  refine forall_congr' fun i => forall_congr' fun a => forall_congr' fun b => ?_
  rw [BayesianGame.interimPayoff_le_iff, ← sub_nonneg, ← iConvexComb_sub]
  refine iff_of_eq (congrArg (0 ≤ ·) (iConvexComb_congr fun s _ => ?_))
  by_cases hs : s i = a
  · subst hs
    have h₀ := (G.withSignals μ).statePayoff_pure (fun _ a => a) i s
    have h₁ := (G.withSignals μ).statePayoff_deviateAt_pure (fun _ a => a) i s b
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_true]
    exact congrArg₂ (· - ·) h₀ h₁
  · simp [hs]

end

end GameTheoryLib.StrategicGame
