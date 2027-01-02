module

public import GameTheoryLib.Information.Bayesian.OneSided

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A matrix that only one player knows

A fair coin selects one of two `2 × 2` games. Only the row player sees the coin. The column player
must then mix both columns equally, and the row player has a continuum of equilibrium strategies.
All of them give the row player `1 / 2`, but the column player prefers some to others.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 9.54.
-/

namespace GameTheoryLib.Examples.PrivateMatrix

@[expose] public section

open BayesianGame Convexity MathlibExtras

/-- The two matrices. The action `true` is the top row or the left column. After `true`, the row
player wants to choose the same action as the column player, and after `false` a different one. -/
def matrix : Bool → TwoPlayerGame Bool Bool ℝ
  | true =>
    { payoff₁ := fun a b => if a = b then 1 else 0
      payoff₂ := fun a b => match a, b with
        | true, true => 0
        | true, false => 2
        | false, true => 3
        | false, false => 0 }
  | false =>
    { payoff₁ := fun a b => if a = b then 0 else 1
      payoff₂ := fun a b => match a, b with
        | true, true => 2
        | true, false => 1
        | false, true => 0
        | false, false => 2 }

/-- Only the row player sees the coin. -/
noncomputable def game : BayesianGame TwoPlayer (OneSidedType Bool) :=
  oneSided .barycenter matrix

private theorem weights_false (p : StdSimplex ℝ Bool) : p.weights false = 1 - p.weights true := by
  have h := p.total_of_fintype
  rw [Fintype.sum_bool] at h
  linarith

private theorem average (p : StdSimplex ℝ Bool) (f : Bool → ℝ) :
    p.iConvexComb f = p.weights true * f true + (1 - p.weights true) * f false := by
  rw [iConvexComb_eq_univ_sum, Fintype.sum_bool, weights_false]

private theorem weights_le_one (p : StdSimplex ℝ Bool) : p.weights true ≤ 1 := by
  have h := p.weights_nonneg false
  rw [weights_false] at h
  linarith

private theorem weights_coin (b : Bool) :
    (StdSimplex.barycenter : StdSimplex ℝ Bool).weights b = 1 / 2 := by
  simp [StdSimplex.weights_barycenter_apply]

/-- **All equilibria.** The column player mixes equally. The probabilities of the top row in the
two games lie on a segment.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 9.54, (9.85). -/
theorem isBayesianEquilibrium_iff {x : Bool → MixedStrategy Bool} {y : MixedStrategy Bool} :
    game.IsBayesianEquilibrium (oneSidedProfile x y) ↔
      y.weights true = 1 / 2 ∧
        (x true).weights true = (1 + 3 * (x false).weights true) / 5 := by
  refine isBayesianEquilibrium_oneSided_iff.trans ?_
  simp only [Bool.forall_bool, average, weights_coin, matrix]
  have h₁ := (x true).weights_nonneg true
  have h₂ := (x false).weights_nonneg true
  have h₃ := y.weights_nonneg true
  have h₄ := weights_le_one (x true)
  have h₅ := weights_le_one (x false)
  have h₆ := weights_le_one y
  generalize (x true).weights true = r at *
  generalize (x false).weights true = s at *
  generalize y.weights true = q at *
  norm_num
  constructor
  · rintro ⟨⟨⟨h₇, h₈⟩, h₉, h₁₀⟩, h₁₁, h₁₂⟩
    rcases lt_trichotomy q (1 / 2) with hq | rfl | hq
    · have hr : r = 0 := le_antisymm (by nlinarith) h₁
      have hs : s = 1 := le_antisymm h₅ (by nlinarith)
      subst hr hs
      linarith
    · exact ⟨rfl, by linarith⟩
    · have hr : r = 1 := le_antisymm h₄ (by nlinarith)
      have hs : s = 0 := le_antisymm (by nlinarith) h₂
      subst hr hs
      linarith
  · rintro ⟨rfl, rfl⟩
    norm_num
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- In every equilibrium, the row player gets `1 / 2`. -/
theorem exAntePayoff_row {x : Bool → MixedStrategy Bool} {y : MixedStrategy Bool}
    (h : game.IsBayesianEquilibrium (oneSidedProfile x y)) :
    game.exAntePayoff (oneSidedProfile x y) .row = 1 / 2 := by
  obtain ⟨hy, -⟩ := isBayesianEquilibrium_iff.mp h
  refine (exAntePayoff_oneSided_row x y).trans ?_
  simp only [average, weights_coin, matrix, hy]
  norm_num
  ring

/-- The payoff of the column player depends on the equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 9.54, (9.86). -/
theorem exAntePayoff_col {x : Bool → MixedStrategy Bool} {y : MixedStrategy Bool}
    (h : game.IsBayesianEquilibrium (oneSidedProfile x y)) :
    game.exAntePayoff (oneSidedProfile x y) .col = (12 + (x false).weights true) / 10 := by
  obtain ⟨hy, hx⟩ := isBayesianEquilibrium_iff.mp h
  refine (exAntePayoff_oneSided_col x y).trans ?_
  simp only [average, weights_coin, matrix, hy, hx]
  norm_num
  ring

end

end GameTheoryLib.Examples.PrivateMatrix
