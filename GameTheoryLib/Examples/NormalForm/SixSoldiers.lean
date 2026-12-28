module

public import GameTheoryLib.NormalForm.ZeroSum.Blotto

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Six soldiers on three battlefields

Each of two players divides six soldiers among three battlefields. The equal division `2, 2, 2`
loses two battlefields to the division `3, 3, 0`. An optimal player draws one of five divisions
at random, so that the number of soldiers on each battlefield is uniform on `0, …, 4`.
-/

namespace GameTheoryLib.Examples.SixSoldiers

@[expose] public section

open Convexity MathlibExtras ZeroSumGame.Blotto

/-- The Colonel Blotto game with six soldiers on each side. -/
noncomputable def game : ZeroSumGame (Allocation (Fin 3) 6) (Allocation (Fin 3) 6) ℝ :=
  ZeroSumGame.Blotto.game (fun _ => 1) 6 6

/-- The equal division. -/
def equal : Allocation (Fin 3) 6 := ⟨![2, 2, 2], by decide⟩

/-- A division that gives up the last battlefield. -/
def concentrated : Allocation (Fin 3) 6 := ⟨![3, 3, 0], by decide⟩

/-- The equal division loses against the concentrated one. -/
theorem cost_equal_concentrated : game.cost equal concentrated = 1 := by
  simp [game, ZeroSumGame.Blotto.game, equal, concentrated, battleLoss, Fin.sum_univ_three]

/-- No pair of divisions is a saddle point. -/
theorem not_exists_isSaddlePoint : ¬ ∃ x y, game.IsSaddlePoint x y :=
  ZeroSumGame.Blotto.not_exists_isSaddlePoint (by simp) (by simp)

/-- Five divisions with every number from zero to four once on each battlefield. -/
def division : Fin 5 → Allocation (Fin 3) 6 :=
  ![⟨![0, 2, 4], by decide⟩, ⟨![1, 4, 1], by decide⟩, ⟨![2, 1, 3], by decide⟩, concentrated,
    ⟨![4, 0, 2], by decide⟩]

/-- Draw one of the five divisions with equal probability. -/
noncomputable def mix : MixedStrategy (Allocation (Fin 3) 6) := StdSimplex.barycenter.map division

/-- Each number of soldiers from zero to four is equally likely on each battlefield. -/
theorem mix_hasUniformMarginals : HasUniformMarginals mix 2 := by
  intro i g
  rw [mix, iConvexComb_map, iConvexComb_eq_univ_sum]
  simp only [StdSimplex.weights_barycenter_apply, ← Finset.mul_sum, Fintype.card_fin]
  fin_cases i <;>
    simp [division, concentrated, Fin.sum_univ_five, Finset.sum_range_succ] <;> ring

/-- The mix is optimal for both players, and the value is zero. -/
theorem mix_optimal : game.mixedExtension.IsSaddlePoint mix mix ∧ game.expectedCost mix mix = 0 :=
  ⟨mix_hasUniformMarginals.isSaddlePoint mix_hasUniformMarginals,
    (isSymmetric (fun _ : Fin 3 => 1) 6).mixedExtension.cost_self mix⟩

end

end GameTheoryLib.Examples.SixSoldiers
