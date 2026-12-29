module

public import GameTheoryLib.Information.Channels.Jamming
public import GameTheoryLib.MathlibExtras.ChannelCoding

/-!
# Coding against a random jammer

Suppose that a jammer draws a new action from the same law at each use of the channel, and that the
sender and the receiver know this law. Then the value of the jamming game is the largest rate that
the jammer must allow. A jammer whose actions depend on earlier ones is not covered.
-/

namespace GameTheoryLib.JammingGame

public section

open Convexity MathlibExtras

variable {X J Y : Type*} [Finite X] [Nonempty X] [Finite J] [Nonempty J] [Fintype Y]
  (G : JammingGame X J Y)

/-- Some jamming law makes the value of the game the largest possible rate. -/
theorem exists_isLUB_isChannelRate :
    ∃ q, IsLUB {R | IsChannelRate (G.averageChannel q) R} G.value := by
  obtain ⟨q, p, h⟩ := G.exists_isSaddlePoint
  refine ⟨q, ?_⟩
  have hq : G.value = capacity (G.averageChannel q) := by
    refine le_antisymm (ciInf_le ⟨0, ?_⟩ q) (le_ciInf fun q' => capacity_le_of_isSaddlePoint h q')
    exact Set.forall_mem_range.mpr fun q' => capacity_nonneg (G.averageChannel q')
  rw [hq]
  exact isLUB_isChannelRate _

/-- Every rate below the value is possible, whatever law the jammer uses. -/
theorem isChannelRate_of_lt_value {R : ℝ} (hR : R < G.value) (q : StdSimplex ℝ J) :
    IsChannelRate (G.averageChannel q) R := by
  obtain ⟨q', p, h⟩ := G.exists_isSaddlePoint
  refine isChannelRate_of_lt_mutualInfo _ (p := p) (hR.trans_le ?_)
  exact (value_eq_of_isSaddlePoint h).trans_le (h q p)

end

end GameTheoryLib.JammingGame
