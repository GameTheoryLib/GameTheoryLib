module

public import GameTheoryLib.NormalForm.ZeroSum.MixedStrategy
public import GameTheoryLib.NormalForm.ZeroSum.SaddlePoint
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Ring.Real

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Topology.Sion

/-!
# Minimax for continuous and finite games

The minimizer chooses the first action. Separate continuity and convexity
in that action, with continuity and concavity in the second, give a saddle
on compact feasible sets. For a finite game these sets are the ranges of
the two simplex embeddings and the cost is bilinear in their coordinates.
-/

namespace GameTheoryLib.ZeroSumGame

public section

open Convexity MathlibExtras

universe u v

variable {U : Type u} {W : Type v}

/-- A separately continuous convex–concave cost has a saddle on nonempty
compact action sets. Each slice hypothesis includes convexity of its domain.
Only feasible opponent actions enter the hypotheses.

Reference: Sion, *On general minimax theorems* (1958), Theorem 3.4. -/
theorem exists_isSaddlePointOn
    [TopologicalSpace U] [AddCommGroup U] [Module ℝ U]
    [IsTopologicalAddGroup U] [ContinuousSMul ℝ U]
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (G : ZeroSumGame U W ℝ) {X : Set U} {Y : Set W}
    (hX : X.Nonempty) (kX : IsCompact X) (hY : Y.Nonempty) (kY : IsCompact Y)
    (h₁ : ∀ w ∈ Y, ContinuousOn (fun u => G.cost u w) X)
    (h₂ : ∀ u ∈ X, ContinuousOn (G.cost u) Y)
    (hconv : ∀ w ∈ Y, ConvexOn ℝ X (fun u => G.cost u w))
    (hconc : ∀ u ∈ X, ConcaveOn ℝ Y (G.cost u)) :
    ∃ u ∈ X, ∃ w ∈ Y, IsSaddlePointOn X Y G.cost u w := by
  obtain ⟨u, hu⟩ := hX
  obtain ⟨w, hw⟩ := hY
  exact Sion.exists_isSaddlePointOn ⟨u, hu⟩ (hconv w hw).1 kX
    (fun y hy => (h₁ y hy).lowerSemicontinuousOn)
    (fun y hy => (hconv y hy).quasiconvexOn)
    (hconc u hu).1 ⟨w, hw⟩ kY
    (fun x hx => (h₂ x hx).upperSemicontinuousOn)
    (fun x hx => (hconc x hx).quasiconcaveOn)

/-- Sion's theorem on two probability simplices. The cost is continuous in each distribution, convex
in the first one and concave in the second one.

Reference: Sion, *On general minimax theorems* (1958), Theorem 3.4. -/
theorem exists_isSaddlePoint_of_stdSimplex [Finite U] [Finite W] [Nonempty U] [Nonempty W]
    (G : ZeroSumGame (StdSimplex ℝ U) (StdSimplex ℝ W) ℝ)
    (h₁ : ∀ q, Continuous fun p => G.cost p q) (h₂ : ∀ p, Continuous (G.cost p))
    (hconv : ∀ q p p' s t hs ht h,
      G.cost (convexCombPair s t hs ht h p p') q ≤ s * G.cost p q + t * G.cost p' q)
    (hconc : ∀ p q q' s t hs ht h,
      s * G.cost p q + t * G.cost p q' ≤ G.cost p (convexCombPair s t hs ht h q q')) :
    ∃ p q, G.IsSaddlePoint p q := by
  have eU := StdSimplex.isEmbedding_toFun_comp_weights ℝ U
  have eW := StdSimplex.isEmbedding_toFun_comp_weights ℝ W
  -- Extend the cost from the two simplices to the vector spaces around them.
  let H : ZeroSumGame (U → ℝ) (W → ℝ) ℝ :=
    ⟨fun x y => G.cost (Function.invFun (fun p : StdSimplex ℝ U => (p.weights : U → ℝ)) x)
      (Function.invFun (fun p : StdSimplex ℝ W => (p.weights : W → ℝ)) y)⟩
  have hH (p : StdSimplex ℝ U) (q : StdSimplex ℝ W) :
      H.cost p.weights q.weights = G.cost p q :=
    congrArg₂ G.cost (Function.leftInverse_invFun eU.injective p)
      (Function.leftInverse_invFun eW.injective q)
  have cU (p p' : StdSimplex ℝ U) (s t : ℝ) (hs ht h) :
      s • (p.weights : U → ℝ) + t • (p'.weights : U → ℝ) =
        (convexCombPair s t hs ht h p p').weights := by simp
  have cW (p p' : StdSimplex ℝ W) (s t : ℝ) (hs ht h) :
      s • (p.weights : W → ℝ) + t • (p'.weights : W → ℝ) =
        (convexCombPair s t hs ht h p p').weights := by simp
  suffices h : ∃ x ∈ Set.range fun p : StdSimplex ℝ U => (p.weights : U → ℝ),
      ∃ y ∈ Set.range fun p : StdSimplex ℝ W => (p.weights : W → ℝ),
        IsSaddlePointOn (Set.range fun p : StdSimplex ℝ U => (p.weights : U → ℝ))
          (Set.range fun p : StdSimplex ℝ W => (p.weights : W → ℝ)) H.cost x y by
    obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, h⟩ := h
    refine ⟨p, q, fun p' q' => ?_⟩
    simpa only [hH] using h _ ⟨p', rfl⟩ _ ⟨q', rfl⟩
  refine H.exists_isSaddlePointOn (Set.range_nonempty _) (isCompact_range eU.continuous)
    (Set.range_nonempty _) (isCompact_range eW.continuous) ?_ ?_ ?_ ?_
  · rintro _ ⟨q, rfl⟩
    rintro _ ⟨p, rfl⟩
    rw [ContinuousWithinAt, ← eU.map_nhds_eq, Filter.tendsto_map'_iff]
    simpa only [Function.comp_def, hH] using (h₁ q).tendsto p
  · rintro _ ⟨p, rfl⟩
    rintro _ ⟨q, rfl⟩
    rw [ContinuousWithinAt, ← eW.map_nhds_eq, Filter.tendsto_map'_iff]
    simpa only [Function.comp_def, hH] using (h₂ p).tendsto q
  · rintro _ ⟨q, rfl⟩
    refine ⟨convex_range_weights U, ?_⟩
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ s t hs ht hst
    dsimp only
    rw [cU p p' s t hs ht hst, hH, hH, hH]
    exact hconv q p p' s t hs ht hst
  · rintro _ ⟨p, rfl⟩
    refine ⟨convex_range_weights W, ?_⟩
    rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ s t hs ht hst
    dsimp only
    rw [cW q q' s t hs ht hst, hH, hH, hH]
    exact hconc p q q' s t hs ht hst

section Values

variable {C : Type*} [ConditionallyCompleteLattice C] {G : ZeroSumGame U W C} {u : U} {w : W}

/-- If each row is bounded above, the saddle cost is the infimum of the row suprema. -/
theorem IsSaddlePoint.iInf_iSup_eq (h : G.IsSaddlePoint u w)
    (hb : ∀ x, BddAbove (Set.range (G.cost x))) :
    (⨅ x, ⨆ y, G.cost x y) = G.cost u w := by
  apply IsLeast.csInf_eq
  refine ⟨⟨u, IsGreatest.csSup_eq ⟨⟨w, rfl⟩, ?_⟩⟩, ?_⟩
  · exact Set.forall_mem_range.mpr fun y => h u y
  · exact Set.forall_mem_range.mpr fun x => (h x w).trans (le_ciSup (hb x) w)

/-- If each column is bounded below, the saddle cost is the supremum of the column infima. -/
theorem IsSaddlePoint.iSup_iInf_eq (h : G.IsSaddlePoint u w)
    (hb : ∀ y, BddBelow (Set.range fun x => G.cost x y)) :
    (⨆ y, ⨅ x, G.cost x y) = G.cost u w := by
  let H : ZeroSumGame W U Cᵒᵈ := ⟨fun y x => G.cost x y⟩
  have h' : H.IsSaddlePoint w u := fun y x => h x y
  exact h'.iInf_iSup_eq hb

end Values

variable [Finite U] [Finite W] (G : ZeroSumGame U W ℝ)

/-- For finite action types the expected cost is jointly continuous in the two mixtures. -/
theorem continuous_expectedCost : Continuous (Function.uncurry G.expectedCost) := by
  let := Fintype.ofFinite U
  let := Fintype.ofFinite W
  change Continuous (fun z : MixedStrategy U × MixedStrategy W => G.expectedCost z.1 z.2)
  simp_rw [expectedCost_eq_sum]
  fun_prop

/-- At any mixed saddle, the two real security values equal its expected cost.
Compactness and continuity bound every row and column of the mixed game. -/
theorem mixed_values_eq {p : MixedStrategy U} {q : MixedStrategy W}
    (h : G.mixedExtension.IsSaddlePoint p q) :
    (⨆ y, ⨅ x, G.expectedCost x y) = G.expectedCost p q ∧
      (⨅ x, ⨆ y, G.expectedCost x y) = G.expectedCost p q := by
  have hc := G.continuous_expectedCost
  exact ⟨h.iSup_iInf_eq fun y => (isCompact_range (hc.uncurry_right y)).bddBelow,
    h.iInf_iSup_eq fun x => (isCompact_range (hc.uncurry_left x)).bddAbove⟩

variable [Nonempty U] [Nonempty W]

/-- Von Neumann's finite minimax theorem in saddle form. The row strategy
guarantees at most the saddle cost and the column strategy guarantees at least
that cost against every opposing mixture.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Theorem 2.4. -/
theorem exists_mixed_saddlePoint : ∃ p q, G.mixedExtension.IsSaddlePoint p q := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofFinite W
  let B : (U → ℝ) →ₗ[ℝ] (W → ℝ) →ₗ[ℝ] ℝ := Matrix.toLinearMap₂' ℝ (Matrix.of G.cost)
  let H : ZeroSumGame (U → ℝ) (W → ℝ) ℝ := ⟨fun x y => B x y⟩
  have hcost (p : MixedStrategy U) (q : MixedStrategy W) :
      G.expectedCost p q = H.cost p.weights q.weights := by
    simp only [expectedCost_eq_sum, H, B, Matrix.toLinearMap₂'_apply, Matrix.of_apply,
      smul_eq_mul, mul_assoc]
  have hcont : Continuous (Function.uncurry H.cost) := by
    change Continuous (fun z : (U → ℝ) × (W → ℝ) => H.cost z.1 z.2)
    simp only [H, B, Matrix.toLinearMap₂'_apply, smul_eq_mul]
    fun_prop
  have kU := isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ U).continuous
  have kW := isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ W).continuous
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, h⟩ := H.exists_isSaddlePointOn
    (Set.range_nonempty _) kU (Set.range_nonempty _) kW
    (fun y _ => (hcont.uncurry_right y).continuousOn)
    (fun x _ => (hcont.uncurry_left x).continuousOn)
    (fun y _ => (B.flip y).convexOn (convex_range_weights U))
    (fun x _ => (B x).concaveOn (convex_range_weights W))
  refine ⟨p, q, fun p' q' => ?_⟩
  rw [mixedExtension_cost, mixedExtension_cost, hcost, hcost]
  exact h _ ⟨p', rfl⟩ _ ⟨q', rfl⟩

/-- In a finite nonempty game the mixed maximin equals the mixed minimax.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Theorem 2.4. -/
theorem mixed_minimax :
    (⨆ q, ⨅ p, G.expectedCost p q) = ⨅ p, ⨆ q, G.expectedCost p q := by
  obtain ⟨p, q, h⟩ := G.exists_mixed_saddlePoint
  obtain ⟨hl, hu⟩ := G.mixed_values_eq h
  exact hl.trans hu.symm

end

end GameTheoryLib.ZeroSumGame
