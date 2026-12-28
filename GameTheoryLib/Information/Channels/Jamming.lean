module

public import GameTheoryLib.Information.Channels.MutualInformation
public import GameTheoryLib.NormalForm.ZeroSum.Minimax

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Jamming games

A sender transmits over a channel that a jammer controls. The sender picks the law of the input, the
jammer picks a random jamming action, and neither sees the choice of the other. The sender maximizes
the mutual information between input and output, and the jammer minimizes it. This game has a saddle
point: the best law of the input against the worst jammer gives the smallest capacity that the
jammer can enforce.

The payoff is the information of a single use of the channel. The coding theorems in
`GameTheoryLib.Information.Coding` relate the value to the rates of codes.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Experiment

/-- A channel whose law depends on the action of a jammer. -/
structure JammingGame (X J Y : Type*) where
  /-- The channel from inputs to outputs, for each jamming action. -/
  channel : J → Experiment X Y

namespace JammingGame

variable {X J Y : Type*} (G : JammingGame X J Y)

/-- The channel that the sender faces if the jamming action is drawn from `q`. -/
@[expose] noncomputable def averageChannel (q : StdSimplex ℝ J) : Experiment X Y :=
  fun x => q.iConvexComb fun j => G.channel j x

@[simp]
theorem averageChannel_single (j : J) : G.averageChannel (.single j) = G.channel j := by
  funext x
  rw [averageChannel, iConvexComb_single]

private theorem continuous_averageChannel [Finite J] (x : X) (y : Y) :
    Continuous fun q => (G.averageChannel q x).weights y := by
  let := Fintype.ofFinite J
  simp only [averageChannel, weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
  exact continuous_finsetSum _ fun j _ =>
    (StdSimplex.continuous_weights_apply ℝ j).mul continuous_const

variable [Fintype Y]

/-- The zero-sum game in which the jammer minimizes the mutual information, and the sender
maximizes it. The jammer is the row player. -/
@[expose] noncomputable def toZeroSum : ZeroSumGame (StdSimplex ℝ J) (StdSimplex ℝ X) ℝ where
  cost q p := (G.averageChannel q).mutualInfo p

@[simp]
theorem toZeroSum_cost (q : StdSimplex ℝ J) (p : StdSimplex ℝ X) :
    G.toZeroSum.cost q p = (G.averageChannel q).mutualInfo p := rfl

/-- The capacity that remains under the best jamming law. -/
@[expose] noncomputable def value : ℝ := ⨅ q, (G.averageChannel q).capacity

variable [Finite X]

variable {G} in
/-- At a saddle point, the mutual information is the capacity under the best jamming law. -/
theorem value_eq_of_isSaddlePoint {q : StdSimplex ℝ J} {p : StdSimplex ℝ X}
    (h : G.toZeroSum.IsSaddlePoint q p) : G.value = G.toZeroSum.cost q p :=
  h.iInf_iSup_eq fun q => (G.averageChannel q).bddAbove_range_mutualInfo

variable {G} in
/-- At a saddle point, no jamming law leaves a smaller capacity than that of the jammer. -/
theorem capacity_le_of_isSaddlePoint {q : StdSimplex ℝ J} {p : StdSimplex ℝ X}
    (h : G.toZeroSum.IsSaddlePoint q p) (q' : StdSimplex ℝ J) :
    (G.averageChannel q).capacity ≤ (G.averageChannel q').capacity := by
  have : Nonempty (StdSimplex ℝ X) := ⟨p⟩
  exact ciSup_le fun p' => (h q' p').trans ((G.averageChannel q').mutualInfo_le_capacity p)

variable [Finite J]

/-- The mutual information is continuous in the jamming law. -/
theorem continuous_mutualInfo_averageChannel (p : StdSimplex ℝ X) :
    Continuous fun q => (G.averageChannel q).mutualInfo p :=
  continuous_mutualInfo G.continuous_averageChannel fun _ => continuous_const

variable [Nonempty X] [Nonempty J]

private theorem iConvexComb_duple {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1)
    (f : Fin 2 → ℝ) : (StdSimplex.duple 0 1 hs ht h).iConvexComb f = s * f 0 + t * f 1 := by
  rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
  simp [StdSimplex.duple]

/-- **Jamming games have a saddle point.** Some law of the input and some jamming law are best
against each other, although neither player sees the choice of the other.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §5.2, for the
saddle point of mutual information. The proof here uses Sion's theorem. -/
theorem exists_isSaddlePoint : ∃ q p, G.toZeroSum.IsSaddlePoint q p := by
  refine G.toZeroSum.exists_isSaddlePoint_of_stdSimplex
    G.continuous_mutualInfo_averageChannel
    (fun q => (G.averageChannel q).continuous_mutualInfo_right)
    (fun p q q' s t hs ht h => ?_) (fun q p p' s t hs ht h => ?_)
  · have := mutualInfo_iConvexComb_le (.duple (0 : Fin 2) 1 hs ht h)
      (fun k => G.averageChannel (![q, q'] k)) p
    rw [iConvexComb_duple] at this
    refine le_of_eq_of_le (congrArg (mutualInfo · p) (funext fun x => ?_)) this
    rw [averageChannel, convexCombPair_def, ← iConvexComb_assoc]
    rfl
  · have := iConvexComb_mutualInfo_le (G.averageChannel q) (.duple (0 : Fin 2) 1 hs ht h) ![p, p']
    rwa [iConvexComb_duple, ← convexCombPair_def] at this

/-- **The capacity under jamming.** The sender can guarantee, without knowledge of the jammer, the
smallest capacity that a jamming law can enforce. -/
theorem iSup_iInf_mutualInfo_eq_value :
    (⨆ p, ⨅ q, (G.averageChannel q).mutualInfo p) = G.value := by
  obtain ⟨q, p, h⟩ := G.exists_isSaddlePoint
  rw [value_eq_of_isSaddlePoint h]
  exact h.iSup_iInf_eq fun p =>
    (isCompact_range (G.continuous_mutualInfo_averageChannel p)).bddBelow

/-- The value is at most the capacity under any fixed jamming action. -/
theorem value_le_capacity (j : J) : G.value ≤ (G.channel j).capacity := by
  obtain ⟨q, p, h⟩ := G.exists_isSaddlePoint
  rw [value_eq_of_isSaddlePoint h, ← averageChannel_single]
  exact (h (.single j) p).trans (mutualInfo_le_capacity _ p)

end JammingGame

end

end GameTheoryLib
