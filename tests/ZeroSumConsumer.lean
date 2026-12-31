import GameTheoryLib.NormalForm.ZeroSum

open GameTheoryLib

example {U W : Type u} {C : Type v} [AddGroup C] [Preorder C] [AddLeftMono C] [AddRightMono C]
    (G : ZeroSumGame U W C) (u : U) (w : W) :
    G.IsSaddlePoint u w ↔
      G.toStrategicGame.IsNashEquilibrium (G.toTwoPlayerGame.profile u w) :=
  G.isSaddlePoint_iff_isNashEquilibrium u w

section ZeroSum

variable {U : Type u} {W : Type v} {C : Type w} (G : ZeroSumGame U W C) {u u' : U} {w w' : W}

example [Preorder C] (h : IsSaddlePointOn Set.univ Set.univ G.cost u w)
    (h' : G.IsSaddlePoint u' w') : G.IsSaddlePoint u w' ∧ G.IsSaddlePoint u' w :=
  ((G.isSaddlePoint_iff_isSaddlePointOn u w).mpr h).interchange h'

example [PartialOrder C] (h : G.IsSaddlePoint u w) (h' : G.IsSaddlePoint u' w') :
    G.cost u w' = G.cost u w :=
  (h.interchange h').1.cost_eq h

example [PartialOrder C] [Neg C] :
    G.toTwoPlayerGame.IsStackelbergResponse .optimistic u w ↔
      G.toTwoPlayerGame.IsStackelbergResponse .pessimistic u w :=
  (G.isStackelbergResponse_iff _ u w).trans (G.isStackelbergResponse_iff _ u w).symm

variable [Finite U] [Nonempty U] [Finite W] [Nonempty W]

example [Lattice C] (h : G.IsSaddlePoint u w) : G.lowerValue = G.upperValue :=
  h.values_eq.1.trans h.values_eq.2.symm

example [LinearOrder C] : ∃ u w, G.lowerValue ≤ G.cost u w ∧ G.cost u w ≤ G.upperValue := by
  obtain ⟨u, hu⟩ := G.exists_cost_le_upperValue
  obtain ⟨w, hw⟩ := G.exists_lowerValue_le_cost
  exact ⟨u, w, hw u, hu w⟩

example [LinearOrder C] {c : C} (hu : ∃ u, ∀ w, G.cost u w ≤ c)
    (hw : ∃ w, ∀ u, c ≤ G.cost u w) : ∃ u w, G.IsSaddlePoint u w ∧ G.cost u w = c := by
  have hl := G.le_lowerValue_iff.mpr hw
  have hh := G.upperValue_le_iff.mpr hu
  obtain ⟨u, w, h⟩ := G.lowerValue_eq_upperValue_iff.mp
    (le_antisymm G.lowerValue_le_upperValue (hh.trans hl))
  obtain ⟨h₁, h₂⟩ := h.values_eq
  exact ⟨u, w, h, le_antisymm (h₂.ge.trans hh) (hl.trans h₁.le)⟩

variable [AddGroup C] [LinearOrder C] [AddLeftMono C] [AddRightMono C]

example (rule : TieBreaking) (h : G.IsSaddlePoint u w) :
    G.toTwoPlayerGame.IsStackelbergEquilibrium rule u w :=
  (G.isStackelbergEquilibrium_iff rule u w).mpr
    ⟨((G.isSaddlePoint_iff u w).mp h).2, h.values_eq.2.symm⟩

-- A Stackelberg commitment secures the upper value against every column.
example {rule : TieBreaking} (h : G.toTwoPlayerGame.IsStackelbergEquilibrium rule u w) :
    ∀ y, G.cost u y ≤ G.upperValue := by
  obtain ⟨hw, heq⟩ := (G.isStackelbergEquilibrium_iff rule u w).mp h
  exact fun y => (hw y).trans_eq heq

example : G.toTwoPlayerGame.stackelbergValue .optimistic =
    G.toTwoPlayerGame.stackelbergValue .pessimistic := by
  rw [G.stackelbergValue_eq_neg_upperValue, G.stackelbergValue_eq_neg_upperValue]

end ZeroSum

section Mixed

open Convexity

variable {U : Type u} {W : Type v} (G : ZeroSumGame U W ℝ) (p : MixedStrategy U) (q : MixedStrategy W)

example (u : U) (w : W) : G.mixedExtension.cost (.single u) (.single w) = G.cost u w := by
  simp

example [Fintype U] [Fintype W] :
    G.mixedExtension.cost p q = ∑ u, ∑ w, p.weights u * q.weights w * G.cost u w :=
  G.expectedCost_eq_sum p q

example (w : W) : G.expectedCost p (.single w) = p.iConvexComb fun u => G.cost u w := by
  rw [G.expectedCost_eq_iConvexComb_right, iConvexComb_single]

example {ι : Type*} (r : MixedStrategy ι) (rows : ι → MixedStrategy U) :
    G.expectedCost (r.iConvexComb rows) q = r.iConvexComb fun i => G.expectedCost (rows i) q :=
  (G.isAffineMap_expectedCost_left q).map_iConvexComb r rows

example {ι : Type*} (r : MixedStrategy ι) (cols : ι → MixedStrategy W) :
    G.expectedCost p (r.iConvexComb cols) = r.iConvexComb fun i => G.expectedCost p (cols i) :=
  (G.isAffineMap_expectedCost_right p).map_iConvexComb r cols

example : G.mixedExtension.IsSaddlePoint p q ↔
    (∀ u ∈ p.weights.support, ∀ u',
      G.expectedCost (.single u) q ≤ G.expectedCost (.single u') q) ∧
    (∀ w ∈ q.weights.support, ∀ w',
      G.expectedCost p (.single w') ≤ G.expectedCost p (.single w)) := by
  rw [G.mixedExtension.isSaddlePoint_iff]
  exact and_congr (G.minimizes_expectedCost_iff p q) (G.maximizes_expectedCost_iff p q)

example (h : G.mixedExtension.IsSaddlePoint p q) {u v : U}
    (hlt : G.expectedCost (.single v) q < G.expectedCost (.single u) q) :
    p.weights u = 0 := by
  have hmin := ((G.mixedExtension.isSaddlePoint_iff p q).mp h).1
  by_contra hu
  exact hlt.not_ge ((G.minimizes_expectedCost_iff p q).mp hmin u
    (Finsupp.mem_support_iff.mpr hu) v)

end Mixed

section Blotto

open ZeroSumGame.Blotto

-- Four battlefields with three soldiers each have an optimal strategy with uniform marginals.
example : ∃ p : MixedStrategy (Allocation (Fin 4) 12),
    (ZeroSumGame.Blotto.game (fun _ => 1) 12 12).mixedExtension.IsSaddlePoint p p := by
  obtain ⟨p, hp⟩ := exists_hasUniformMarginals (ι := Fin 4) (N := 12) 3 (by simp) (by simp)
  exact ⟨p, hp.isSaddlePoint hp⟩

-- Battlefields may have different values, and the budget may be odd.
example : ∃ p : MixedStrategy (Allocation (Fin 2) 7),
    (ZeroSumGame.Blotto.game ![1, 5] 7 7).expectedCost p p = 0 :=
  (exists_mixed_saddlePoint ![1, 5] 7).imp fun _ h => h.2

example {U : Type*} {G : ZeroSumGame U U ℝ} (h : G.IsSymmetric) {u w : U}
    (hs : G.IsSaddlePoint u w) : G.cost u w = 0 :=
  h.cost_eq_zero hs

-- The results for pure strategies also hold for integer costs.
example {U : Type*} {G : ZeroSumGame U U ℤ} (h : G.IsSymmetric) {u : U}
    (hu : ∀ w, G.cost u w ≤ 0) : G.IsSaddlePoint u u ∧ G.cost u u = 0 :=
  ⟨h.isSaddlePoint hu hu, h.cost_self u⟩

-- In a finite symmetric game, some mixed strategy does not lose on average.
example {U : Type*} [Finite U] [Nonempty U] {G : ZeroSumGame U U ℝ} (h : G.IsSymmetric) :
    ∃ p, ∀ q, G.expectedCost p q ≤ 0 :=
  h.exists_mixed_saddlePoint.imp fun _ hp q => (hp.1 _ q).trans_eq hp.2

-- A player with fewer soldiers cannot win on average against uniform marginals.
example {p : MixedStrategy (Allocation (Fin 3) 6)} (hp : HasUniformMarginals p 2)
    (q : MixedStrategy (Allocation (Fin 3) 5)) :
    (ZeroSumGame.Blotto.game (fun _ => 1) 6 5).expectedCost p q ≤ -(2 / 5) :=
  (hp.expectedCost_le q).trans_eq (by norm_num)

-- Uniform marginals determine the budget.
example {N : ℕ} {p : MixedStrategy (Allocation (Fin 3) N)} (hp : HasUniformMarginals p 2) :
    N = 6 := by
  simpa using hp.card_mul_eq.symm

-- Five soldiers on four battlefields: every pure strategy can be beaten.
example (x : Allocation (Fin 4) 5) :
    ¬ (ZeroSumGame.Blotto.game (fun _ => 1) 5 5).IsSaddlePoint x x :=
  fun h => not_exists_isSaddlePoint (by simp) (by simp) ⟨x, x, h⟩

-- Seven soldiers on three battlefields: the number of battlefields does not divide the budget.
example : ∃ p : MixedStrategy (Allocation (Fin 3) 7),
    (ZeroSumGame.Blotto.game (fun _ => 1) 7 7).mixedExtension.IsSaddlePoint p p :=
  (exists_marginals_isSaddlePoint (by simp) 7).imp fun _ h => h.2

-- Eight soldiers against seven on three battlefields: the value is one third.
example : ∃ p q, (ZeroSumGame.Blotto.game (fun _ : Fin 3 => 1) 8 7).mixedExtension.IsSaddlePoint p q ∧
    (ZeroSumGame.Blotto.game (fun _ => 1) 8 7).expectedCost p q = -(1 / 3) := by
  obtain ⟨p, q, h, hv⟩ := exists_isSaddlePoint_of_between (ι := Fin 3) (m := 2) (N := 8) (M := 7)
    (by simp) (by simp) (by simp) (by simp)
  exact ⟨p, q, h, hv.trans (by norm_num)⟩

-- Nine soldiers on three battlefields can use only odd numbers, and win against six.
example : ∃ p : MixedStrategy (Allocation (Fin 3) 9), ∀ q : MixedStrategy (Allocation (Fin 3) 6),
    (ZeroSumGame.Blotto.game (fun _ => 1) 9 6).expectedCost p q ≤ -1 := by
  obtain ⟨p, hp⟩ := exists_hasParityMarginals_odd (ι := Fin 3) (m := 2) (N := 9) (by simp) (by simp)
    ⟨6, by simp⟩
  exact ⟨p, fun q => (hp.expectedCost_le q).trans_eq (by norm_num)⟩

end Blotto

section ContinuousBlotto

open MeasureTheory ZeroSumGame.ContinuousBlotto

-- With five battlefields and equal budgets, some strategy loses nothing on average.
example : ∃ μ : Measure (Split (Fin 5) 1), ∀ ν : Measure (Split (Fin 5) 1),
    IsProbabilityMeasure ν → meanCost (fun _ => 1) μ ν ≤ 0 := by
  obtain ⟨μ, hμ, h⟩ := exists_hasUniformShares (ι := Fin 5) one_ne_zero one_pos
  exact ⟨μ, fun ν _ => by simpa using h.meanCost_le one_pos (fun _ => one_pos) ν⟩

-- With twice the budget of the other player, uniform shares win half of the total value.
example {ι : Type*} [Fintype ι] {μ : Measure (Split ι 2)} [IsProbabilityMeasure μ]
    (hμ : HasUniformShares (fun _ => 1) μ) (y : Split ι 1) :
    ∫ x, (game (fun _ => 1) 2 1).cost x y ∂μ ≤ -(Fintype.card ι / 2) := by
  refine (hμ.integral_cost_le two_pos (fun _ => one_pos) y).trans_eq ?_
  simp
  ring

-- Equal battlefields: the game has a saddle point with the same strategy for both players.
example {ι : Type*} [Fintype ι] [Nontrivial ι] :
    ∃ μ, (measureGame (fun _ : ι => 1) 1 1).IsSaddlePoint μ μ := by
  obtain ⟨μ, hprob, h⟩ := exists_hasUniformShares (ι := ι) one_ne_zero one_pos
  exact ⟨⟨μ, hprob⟩, HasUniformShares.isSaddlePoint h h one_pos fun _ => one_pos⟩

-- Nobody has an advantage if both players use the same strategy, also if it is not optimal.
example {ι : Type*} [Fintype ι] (value : ι → ℝ) (μ : Measure (Split ι 1)) [IsProbabilityMeasure μ] :
    meanCost value μ μ = 0 := by
  linarith [meanCost_swap (value := value) μ μ]

-- If one of three battlefields has more value than the others together, no strategy has uniform shares.
example (μ : Measure (Split (Fin 3) 1)) [IsProbabilityMeasure μ] :
    ¬HasUniformShares ![3, 1, 1] μ := fun h => by
  have := h.two_mul_le_sum one_pos (by simp [Fin.sum_univ_three]; norm_num) 0
  norm_num [Fin.sum_univ_three] at this

-- Two equal battlefields with the budgets three and two: the stronger player wins `2 / 3`.
example : ∃ μ ν, (measureGame (fun _ : Fin 2 => 1) 3 2).IsSaddlePoint μ ν ∧
    (measureGame (fun _ : Fin 2 => 1) 3 2).cost μ ν = -(2 / 3) := by
  obtain ⟨μ, ν, h, hv⟩ := exists_isSaddlePoint_two (v := fun _ => 1) (α := 3) (β := 2)
    (fun _ => one_pos) (by norm_num) (by norm_num)
  refine ⟨μ, ν, h, hv.trans ?_⟩
  have : ⌊(3 : ℝ) / (3 - 2)⌋₊ = 3 := by norm_num
  rw [this]
  norm_num

-- The values `3, 4, 5` are the sides of a triangle.
example : ∃ μ : Measure (Split (Fin 3) 1), IsProbabilityMeasure μ ∧ HasUniformShares ![3, 4, 5] μ :=
  exists_hasUniformShares_three (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ, Fin.sum_univ_three]; norm_num) one_pos

-- Three battlefields with any positive values.
example {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ μ, (measureGame v 1 1).IsSaddlePoint μ μ :=
  (exists_isSaddlePoint_three hv one_pos).imp fun _ h => h.1

end ContinuousBlotto

section Lotto

open ZeroSumGame.Lotto

-- With the double mean, a player wins one half on average.
example : ∃ p q, (continuousGame 2 1).IsSaddlePoint p q ∧
    (continuousGame 2 1).cost p q = -(1 / 2) := by
  obtain ⟨p, q, -, -, h, hv⟩ := exists_isSaddlePoint_real (a := 2) (b := 1) two_pos (by norm_num)
    (by norm_num)
  exact ⟨p, q, h, hv.trans (by norm_num)⟩

-- Natural numbers with means between two and three.
example : ∃ p q, (discreteGame (5 / 2) (9 / 4)).IsSaddlePoint p q ∧
    (discreteGame (5 / 2) (9 / 4)).cost p q = -(1 / 12) := by
  obtain ⟨p, q, -, -, h, hv⟩ := exists_isSaddlePoint_of_between (a := 5 / 2) (b := 9 / 4) 2
    (by norm_num) (by norm_num)
  exact ⟨p, q, h, hv.trans (by norm_num)⟩

end Lotto

section Minimax

variable {U : Type u} {W : Type v}

example {C : Type*} [ConditionallyCompleteLattice C] {G : ZeroSumGame U W C}
    {u : U} {w : W} (h : G.IsSaddlePoint u w)
    (hrow : ∀ x, BddAbove (Set.range (G.cost x)))
    (hcol : ∀ y, BddBelow (Set.range fun x => G.cost x y)) :
    (⨆ y, ⨅ x, G.cost x y) = ⨅ x, ⨆ y, G.cost x y :=
  (h.iSup_iInf_eq hcol).trans (h.iInf_iSup_eq hrow).symm

variable (G : ZeroSumGame U W ℝ)

-- A cost continuous on the feasible product supplies both slice hypotheses.
example [TopologicalSpace U] [AddCommGroup U] [Module ℝ U]
    [IsTopologicalAddGroup U] [ContinuousSMul ℝ U]
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    {X : Set U} {Y : Set W} (hX : X.Nonempty) (kX : IsCompact X)
    (hY : Y.Nonempty) (kY : IsCompact Y)
    (hc : ContinuousOn (Function.uncurry G.cost) (X ×ˢ Y))
    (hconv : ∀ w ∈ Y, ConvexOn ℝ X (fun u => G.cost u w))
    (hconc : ∀ u ∈ X, ConcaveOn ℝ Y (G.cost u)) :
    ∃ u : X, ∃ w : Y, ∀ x : X, ∀ y : Y,
      G.cost u y ≤ G.cost u w ∧ G.cost u w ≤ G.cost x w := by
  obtain ⟨u, hu, w, hw, h⟩ := G.exists_isSaddlePointOn hX kX hY kY
    (fun w hw => hc.comp (Continuous.prodMk_left w).continuousOn fun _ hx => ⟨hx, hw⟩)
    (fun u hu => hc.comp (Continuous.prodMk_right u).continuousOn fun _ hy => ⟨hu, hy⟩)
    hconv hconc
  exact ⟨⟨u, hu⟩, ⟨w, hw⟩, fun x y => ⟨h u hu y y.2, h x x.2 w hw⟩⟩

variable [Finite U] [Finite W]

example (p : MixedStrategy U) : Continuous (G.expectedCost p) :=
  G.continuous_expectedCost.uncurry_left p

example {p : MixedStrategy U} {q : MixedStrategy W} (h : G.mixedExtension.IsSaddlePoint p q) :
    G.expectedCost p q = ⨅ x, ⨆ y, G.expectedCost x y :=
  (G.mixed_values_eq h).2.symm

variable [Nonempty U] [Nonempty W]

example : ∃ p q, ∀ p' q',
    G.expectedCost p q' ≤ G.expectedCost p q ∧ G.expectedCost p q ≤ G.expectedCost p' q := by
  obtain ⟨p, q, h⟩ := G.exists_mixed_saddlePoint
  exact ⟨p, q, fun p' q' => ⟨h p q', h p' q⟩⟩

example : (⨆ q, ⨅ p, G.mixedExtension.cost p q) = ⨅ p, ⨆ q, G.mixedExtension.cost p q :=
  G.mixed_minimax

end Minimax

section Quadratic

open Matrix ZeroSumGame

example {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (G : QuadraticGame m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    IsUnit G.saddleMatrix ∧ G.toZeroSumGame.IsSaddlePoint G.saddleRow G.saddleCol :=
  ⟨G.isUnit_saddleMatrix hR hS, G.isSaddlePoint_saddleRow_saddleCol hR hS⟩

example {m p : Type*} [Fintype m] [Fintype p]
    (G : QuadraticGame m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    ∃! q : (m → ℝ) × (p → ℝ), G.toZeroSumGame.IsSaddlePoint q.1 q.2 :=
  G.existsUnique_isSaddlePoint hR hS

example {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (G : QuadraticGame m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.cost G.saddleRow G.saddleCol =
      G.const - Sum.elim G.rowLin G.colLin ⬝ᵥ G.saddleMatrix⁻¹ *ᵥ Sum.elim G.rowLin G.colLin :=
  G.cost_saddleRow_saddleCol_eq_sub_inv hR hS

example {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (G : QuadraticGame m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.saddleCol =
      G.schurComplement⁻¹ *ᵥ (G.colLin - G.crossᵀ *ᵥ (G.rowQuad⁻¹ *ᵥ G.rowLin)) :=
  G.saddleCol_eq_schurComplement hR hS

example {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (G : StateQuadraticGame n m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef)
    (hQ : G.stateQuad.IsSymm) (x : n → ℝ) :
    (G.atState x).toZeroSumGame.IsSaddlePoint (G.rowGain *ᵥ x) (G.colGain *ᵥ x) ∧
      (G.atState x).cost (G.rowGain *ᵥ x) (G.colGain *ᵥ x) = G.valueMatrix.toQuadraticForm' x ∧
      G.valueMatrix.IsSymm :=
  ⟨G.isSaddlePoint_gains hR hS x,
    G.cost_gains_eq_toQuadraticForm' hR hS x,
    G.isSymm_valueMatrix hR.isHermitian.isSymm hS.isHermitian.isSymm hQ⟩

example {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (G : StateQuadraticGame n m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef)
    (hQ : G.stateQuad.IsSymm) (hzero : ∀ x u, 0 ≤ (G.atState x).cost u 0) :
    G.valueMatrix.PosSemidef :=
  G.posSemidef_valueMatrix_of_nonneg_zero hR hS hQ hzero

example {m p : Type*} {G₁ G₂ : QuadraticGame m p}
    (hR : G₁.rowQuad = G₂.rowQuad) (hS : G₁.colQuad = G₂.colQuad)
    (hM : G₁.cross = G₂.cross) (hr : G₁.rowLin = G₂.rowLin)
    (hs : G₁.colLin = G₂.colLin) (hc : G₁.const = G₂.const) : G₁ = G₂ := by
  ext1 <;> assumption

example {n m p : Type*} {G₁ G₂ : StateQuadraticGame n m p}
    (hR : G₁.rowQuad = G₂.rowQuad) (hS : G₁.colQuad = G₂.colQuad)
    (hM : G₁.cross = G₂.cross) (hLu : G₁.rowState = G₂.rowState)
    (hLw : G₁.colState = G₂.colState) (hQ : G₁.stateQuad = G₂.stateQuad) : G₁ = G₂ := by
  ext1 <;> assumption

end Quadratic
