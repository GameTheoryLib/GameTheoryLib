module

public import GameTheoryLib.NormalForm.ZeroSum.BlottoParity

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Seven soldiers against two

One player has seven soldiers for three battlefields, and the other has two. The strong player uses
three soldiers on a random battlefield and two on each of the others. This wins at least `7 / 3` on
average.

Proposition 10 of Hart, *Discrete Colonel Blotto and General Lotto games* (2008), would give the
smaller bound `19 / 9` for these budgets. Its proof puts all soldiers of the weak player on one
battlefield, and there it needs a random even number of them with the mean two. But their number is
fixed. So the proposition needs one more condition, as in
`ZeroSumGame.Blotto.exists_forall_expectedCost_le`: the weak player has to use at least two
battlefields.
-/

namespace GameTheoryLib.Examples.SevenAgainstTwo

@[expose] public section

open Convexity MathlibExtras ZeroSumGame.Blotto

/-- The game from the side of the player with two soldiers. -/
noncomputable def game : ZeroSumGame (Allocation (Fin 3) 2) (Allocation (Fin 3) 7) ℝ :=
  ZeroSumGame.Blotto.game (fun _ => 1) 2 7

/-- Three soldiers on one battlefield, and two on each of the others. -/
def division (k : Fin 3) : Allocation (Fin 3) 7 :=
  ⟨fun i => if i = k then 3 else 2, by fin_cases k <;> decide⟩

/-- The battlefield with three soldiers is random. -/
noncomputable def mix : MixedStrategy (Allocation (Fin 3) 7) := StdSimplex.barycenter.map division

/-- Against this mix, the player with two soldiers loses at least `7 / 3` on average. -/
theorem le_expectedCost (p : MixedStrategy (Allocation (Fin 3) 2)) :
    7 / 3 ≤ game.expectedCost p mix := by
  have h (x : Allocation (Fin 3) 2) : 7 / 3 ≤ mix.iConvexComb (game.cost x) := by
    have hx := x.2
    have hloss (n : ℕ) (hn : n ≤ 2) :
        1 - (n : ℝ) / 3 ≤ (battleLoss n 3 + 2 * battleLoss n 2) / 3 := by
      interval_cases n <;> norm_num [battleLoss]
    have hle (i : Fin 3) : x.1 i ≤ 2 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hx
    have h0 := hloss _ (hle 0)
    have h1 := hloss _ (hle 1)
    have h2 := hloss _ (hle 2)
    rw [Fin.sum_univ_three] at hx
    have hx : (x.1 0 + x.1 1 + x.1 2 : ℝ) = 2 := by exact_mod_cast hx
    rw [mix, iConvexComb_map, iConvexComb_eq_univ_sum]
    simp only [StdSimplex.weights_barycenter_apply, Fintype.card_fin, Fin.sum_univ_three, game,
      ZeroSumGame.Blotto.game, division, one_mul]
    simp
    linarith
  rw [ZeroSumGame.expectedCost, ← iConvexComb_const p (7 / 3 : ℝ)]
  exact iConvexComb_mono fun x _ => h x

/-- The bound of Proposition 10 would be `19 / 9` for the budgets `2` and `7`, with `m = 2`. No
strategy of the player with two soldiers achieves it. -/
theorem not_exists_bound : ¬ ∃ p : MixedStrategy (Allocation (Fin 3) 2),
    ∀ q, game.expectedCost p q ≤ (3 - 1 : ℝ) + 1 / 3 * ((7 - 3 * 2) / (2 + 1)) := by
  rintro ⟨p, hp⟩
  have := (le_expectedCost p).trans (hp mix)
  norm_num at this

end

end GameTheoryLib.Examples.SevenAgainstTwo
