module

public import GameTheoryLib.Information.Channels.Jamming

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

/-!
# A jammer who flips bits

A sender transmits one bit, and a jammer either flips it or not. If the jamming action is fixed, the
receiver can undo it, so the capacity is one bit whatever the action. A jammer who flips a fair coin
makes the output independent of the input, and nothing gets through. So the jammer has to randomize.
-/

namespace GameTheoryLib.Examples.BitFlipJammer

public section

open Convexity MathlibExtras Experiment Real

/-- The output is the input, flipped if the jamming action is `true`. -/
@[expose] noncomputable def game : JammingGame Bool Bool Bool where
  channel j := deterministic fun x => xor x j

private theorem output_barycenter (j : Bool) :
    (StdSimplex.barycenter (K := ℝ)).iConvexComb (game.channel j) = .barycenter := by
  ext y
  rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum, Fintype.sum_bool]
  cases j <;> cases y <;> simp [game, deterministic, StdSimplex.weights_barycenter_apply]

/-- If the receiver knows the jamming action, then one bit gets through. -/
theorem capacity_channel (j : Bool) : (game.channel j).capacity = log 2 := by
  refine le_antisymm (ciSup_le fun p => ?_) ?_
  · simpa using (game.channel j).mutualInfo_le_log_card p
  · refine le_of_eq_of_le ?_ ((game.channel j).mutualInfo_le_capacity .barycenter)
    rw [mutualInfo, output_barycenter]
    refine (iConvexComb_const (.barycenter) (log 2)).symm.trans (iConvexComb_congr fun x _ => ?_)
    rw [relEntropy, Fintype.sum_bool]
    cases x <;> cases j <;> simp [game, deterministic, StdSimplex.weights_barycenter_apply]

/-- A fair coin of the jammer makes the output a fair coin, whatever the input is. -/
theorem averageChannel_barycenter (x : Bool) : game.averageChannel .barycenter x = .barycenter := by
  ext y
  rw [JammingGame.averageChannel, weights_iConvexComb_apply, iConvexComb_eq_univ_sum,
    Fintype.sum_bool]
  cases x <;> cases y <;> simp [game, deterministic, StdSimplex.weights_barycenter_apply]

/-- Nothing gets through against the best jammer. -/
theorem value_eq : game.value = 0 := by
  obtain ⟨q, p, h⟩ := game.exists_isSaddlePoint
  rw [JammingGame.value_eq_of_isSaddlePoint h]
  refine le_antisymm ((h .barycenter p).trans_eq ?_) (mutualInfo_nonneg _ p)
  rw [JammingGame.toZeroSum_cost, funext averageChannel_barycenter, mutualInfo_const]

/-- No fixed jamming action is as good for the jammer as the best jamming law. -/
theorem value_lt_capacity (j : Bool) : game.value < (game.channel j).capacity := by
  rw [value_eq, capacity_channel]
  exact log_pos one_lt_two

end

end GameTheoryLib.Examples.BitFlipJammer
