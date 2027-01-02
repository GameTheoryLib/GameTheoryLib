module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Ring

/-!
# Squared loss at a barycenter

For a finitely supported law in a real inner product space, the excess mean squared
distance to a point is its squared distance to the mean.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity
open scoped RealInnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ConvexSpace ℝ E] [IsModuleConvexSpace ℝ E]
  (p : StdSimplex ℝ ι) (x : ι → E)

/-- Taking a real inner product with a fixed vector commutes with averaging. -/
theorem iConvexComb_inner (a : E) :
    (p.iConvexComb fun i => ⟪x i, a⟫) = ⟪p.iConvexComb x, a⟫ := by
  simp only [iConvexComb_eq_sum, Finsupp.sum, sum_inner, real_inner_smul_left, smul_eq_mul]

/-- The expected squared distance to any point decomposes into the variance
and the squared distance of the mean to the point. -/
theorem iConvexComb_norm_sub_sq (a : E) :
    (p.iConvexComb fun i => ‖x i - a‖ ^ 2) =
      (p.iConvexComb fun i => ‖x i - p.iConvexComb x‖ ^ 2) + ‖p.iConvexComb x - a‖ ^ 2 := by
  simp only [norm_sub_sq_real, iConvexComb_add, iConvexComb_sub, iConvexComb_const_mul,
    iConvexComb_const, iConvexComb_inner, real_inner_self_eq_norm_sq]
  ring

end

end GameTheoryLib.MathlibExtras
