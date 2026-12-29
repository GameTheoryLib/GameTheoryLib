module

public import GameTheoryLib.NormalForm.ZeroSum.MixedStrategy
public import Mathlib.Basic.Finite.Defs

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.ZeroSum.Minimax

/-!
# Symmetric zero-sum games

In a symmetric zero-sum game both players have the same actions, and an exchange of the roles
changes the sign of the cost. Then the cost at every saddle point is zero. With finitely many
actions, some mixed strategy secures zero in both roles.
-/

namespace GameTheoryLib.ZeroSumGame

@[expose] public section

open Convexity MathlibExtras

variable {U C : Type*}

/-- An exchange of the roles changes the sign of the cost.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §2.9, Problem 9. -/
def IsSymmetric [Neg C] (G : ZeroSumGame U U C) : Prop := ∀ u w, G.cost u w = -G.cost w u

section Pure

variable [AddGroup C] {G : ZeroSumGame U U C}

/-- If two actions of a symmetric game each keep the cost of the first player at or below zero, then
they are a saddle point, one in each role. In particular, one such action is optimal in both
roles. -/
theorem IsSymmetric.isSaddlePoint [Preorder C] [AddLeftMono C] (h : G.IsSymmetric) {u w : U}
    (hu : ∀ w', G.cost u w' ≤ 0) (hw : ∀ w', G.cost w w' ≤ 0) : G.IsSaddlePoint u w :=
  fun u' w' => (hu w').trans ((Left.nonneg_neg_iff.mpr (hw u')).trans_eq (h u' w).symm)

variable [LinearOrder C] [AddLeftMono C]

/-- If both players choose the same action, then the cost is zero. -/
theorem IsSymmetric.cost_self (h : G.IsSymmetric) (u : U) : G.cost u u = 0 := by
  rcases le_total 0 (G.cost u u) with h₀ | h₀
  · exact le_antisymm ((h u u).trans_le (Left.neg_nonpos_iff.mpr h₀)) h₀
  · exact le_antisymm h₀ ((Left.nonneg_neg_iff.mpr h₀).trans_eq (h u u).symm)

/-- At a saddle point of a symmetric game, each player secures zero. -/
theorem IsSymmetric.secures_zero (h : G.IsSymmetric) {u w : U} (hs : G.IsSaddlePoint u w) :
    (∀ w', G.cost u w' ≤ 0) ∧ ∀ u', 0 ≤ G.cost u' w :=
  ⟨fun w' => (hs w w').trans_eq (h.cost_self w), fun u' => (h.cost_self u).symm.trans_le (hs u' u)⟩

/-- The cost at a saddle point of a symmetric game is zero. -/
theorem IsSymmetric.cost_eq_zero (h : G.IsSymmetric) {u w : U} (hs : G.IsSaddlePoint u w) :
    G.cost u w = 0 :=
  le_antisymm ((h.secures_zero hs).1 w) ((h.secures_zero hs).2 u)

end Pure

section Mixed

variable {G : ZeroSumGame U U ℝ}

/-- The mixed extension of a symmetric game is symmetric. -/
theorem IsSymmetric.mixedExtension (h : G.IsSymmetric) : G.mixedExtension.IsSymmetric := by
  intro p q
  rw [mixedExtension_cost, mixedExtension_cost, expectedCost_eq_iConvexComb_right G q p,
    expectedCost, ← neg_one_mul, ← iConvexComb_const_mul]
  refine iConvexComb_congr fun u _ => ?_
  rw [← iConvexComb_const_mul]
  exact iConvexComb_congr fun w _ => by rw [neg_one_mul, h u w]

/-- In a finite symmetric game, some mixed strategy secures zero in both roles.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §2.9, Problem 9. -/
theorem IsSymmetric.exists_mixed_saddlePoint [Finite U] [Nonempty U] (h : G.IsSymmetric) :
    ∃ p, G.mixedExtension.IsSaddlePoint p p ∧ G.expectedCost p p = 0 := by
  obtain ⟨p, q, hpq⟩ := G.exists_mixed_saddlePoint
  have hp := (h.mixedExtension.secures_zero hpq).1
  exact ⟨p, h.mixedExtension.isSaddlePoint hp hp, h.mixedExtension.cost_self p⟩

end Mixed

end

end GameTheoryLib.ZeroSumGame
