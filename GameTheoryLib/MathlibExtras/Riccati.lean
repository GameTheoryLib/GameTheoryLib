module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

import GameTheoryLib.MathlibExtras.LipschitzODE
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Existence for the Riccati differential equation

The Riccati equation is not linear, and its solutions can blow up. But if `U` and `V` solve the
linear system `U' = S V - A U`, `V' = Q U + Aᵀ V`, then `V U⁻¹` solves the Riccati equation as long
as `U` is invertible.

If `S`, `Q` and the initial matrix are positive semidefinite, then `U` is always invertible: along a
vector `z`, the function `(U z) ⬝ᵥ (V z)` is nonnegative and cannot decrease. If it returned to zero
together with `U z`, then `S V z` would vanish, and `U z` would solve `u' = -A u`, so `z = 0`.

Invertible matrices form an open set. So the equation still has a solution on the same interval if
`S` changes a little, even if it is then no longer positive semidefinite.

The results are stated with a final value, as in optimal control and differential games.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {A S Q : ℝ → Matrix n n ℝ} {W : Matrix n n ℝ}
  {T : ℝ}

/-- The linear system behind the Riccati equation. -/
private noncomputable def pencil (A S Q : ℝ → Matrix n n ℝ) (t : ℝ) :
    (Matrix n n ℝ × Matrix n n ℝ) →L[ℝ] (Matrix n n ℝ × Matrix n n ℝ) :=
  .inl ℝ _ _ ∘L (.mul ℝ _ (S t) ∘L .snd ℝ _ _ - .mul ℝ _ (A t) ∘L .fst ℝ _ _) +
    .inr ℝ _ _ ∘L (.mul ℝ _ (Q t) ∘L .fst ℝ _ _ + .mul ℝ _ (A t)ᵀ ∘L .snd ℝ _ _)

private theorem pencil_apply (A S Q : ℝ → Matrix n n ℝ) (t : ℝ) (p : Matrix n n ℝ × Matrix n n ℝ) :
    pencil A S Q t p = (S t * p.2 - A t * p.1, Q t * p.1 + (A t)ᵀ * p.2) :=
  Prod.ext (add_zero (S t * p.2 - A t * p.1)) (zero_add (Q t * p.1 + (A t)ᵀ * p.2))

private theorem continuousOn_pencil {s : Set ℝ} (hA : ContinuousOn A s) (hS : ContinuousOn S s)
    (hQ : ContinuousOn Q s) : ContinuousOn (pencil A S Q) s := by
  have h {F : ℝ → Matrix n n ℝ} (hF : ContinuousOn F s) :
      ContinuousOn (fun t => ContinuousLinearMap.mul ℝ (Matrix n n ℝ) (F t)) s :=
    (ContinuousLinearMap.mul ℝ (Matrix n n ℝ)).continuous.comp_continuousOn hF
  have hA' : ContinuousOn (fun t => (A t)ᵀ) s :=
    (continuous_id.matrix_transpose).comp_continuousOn hA
  exact (continuousOn_const.clm_comp (((h hS).clm_comp continuousOn_const).sub
    ((h hA).clm_comp continuousOn_const))).add
      (continuousOn_const.clm_comp (((h hQ).clm_comp continuousOn_const).add
        ((h hA').clm_comp continuousOn_const)))

/-- The pair `(U, V)` solves the linear system with the initial value `(1, W)`. -/
structure IsPencilSolution (A S Q : ℝ → Matrix n n ℝ) (W : Matrix n n ℝ) (T : ℝ)
    (U V : ℝ → Matrix n n ℝ) : Prop where
  /-- `U` starts at the identity. -/
  fst_zero : U 0 = 1
  /-- `V` starts at the given matrix. -/
  snd_zero : V 0 = W
  /-- The equation for `U`. -/
  hasDeriv_fst : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (S t * V t - A t * U t) (Icc 0 T) t
  /-- The equation for `V`. -/
  hasDeriv_snd : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (Q t * U t + (A t)ᵀ * V t) (Icc 0 T) t

private theorem exists_isPencilSolution (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
    (hS : ContinuousOn S (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T)) (W : Matrix n n ℝ) :
    ∃ p : ℝ → Matrix n n ℝ × Matrix n n ℝ, p 0 = (1, W) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt p (pencil A S Q t (p t)) (Icc 0 T) t) ∧
      IsPencilSolution A S Q W T (fun t => (p t).1) fun t => (p t).2 := by
  have : CompleteSpace (Matrix n n ℝ × Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨p, hp₀, hp⟩ := exists_forall_hasDerivWithinAt_clm hT (continuousOn_pencil hA hS hQ) (1, W)
  refine ⟨p, hp₀, hp, by simp [hp₀], by simp [hp₀], fun t ht => ?_, fun t ht => ?_⟩
  · exact (HasFDerivAt.comp_hasDerivWithinAt t
      (ContinuousLinearMap.fst ℝ (Matrix n n ℝ) (Matrix n n ℝ)).hasFDerivAt (hp t ht)).congr_deriv
        (congrArg Prod.fst (pencil_apply A S Q t (p t)))
  · exact (HasFDerivAt.comp_hasDerivWithinAt t
      (ContinuousLinearMap.snd ℝ (Matrix n n ℝ) (Matrix n n ℝ)).hasFDerivAt (hp t ht)).congr_deriv
        (congrArg Prod.snd (pencil_apply A S Q t (p t)))

namespace IsPencilSolution

variable {U V : ℝ → Matrix n n ℝ} (h : IsPencilSolution A S Q W T U V)
include h

private theorem hasDeriv_transpose_mul (hS : ∀ t ∈ Icc 0 T, (S t).IsSymm) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t => (U t)ᵀ * V t)
      ((V t)ᵀ * S t * V t + (U t)ᵀ * Q t * U t) (Icc 0 T) t := by
  have hU : HasDerivWithinAt (fun t => (U t)ᵀ) (S t * V t - A t * U t)ᵀ (Icc 0 T) t :=
    HasFDerivAt.comp_hasDerivWithinAt t (LinearMap.toContinuousLinearMap
      (transposeLinearEquiv n n ℝ ℝ).toLinearMap).hasFDerivAt (h.hasDeriv_fst t ht)
  refine (hU.mul (h.hasDeriv_snd t ht)).congr_deriv ?_
  rw [transpose_sub, transpose_mul, transpose_mul, (hS t ht).eq]
  noncomm_ring

/-- The product `Uᵀ V` stays symmetric. -/
private theorem isSymm_transpose_mul (hW : W.IsSymm) (hS : ∀ t ∈ Icc 0 T, (S t).IsSymm)
    (hQ : ∀ t ∈ Icc 0 T, (Q t).IsSymm) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ((U t)ᵀ * V t).IsSymm := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt
      (fun t => ((U t)ᵀ * V t)ᵀ - (U t)ᵀ * V t) 0 (Icc 0 T) t := by
    have h' := h.hasDeriv_transpose_mul hS ht
    have h'' : HasDerivWithinAt (fun t => ((U t)ᵀ * V t)ᵀ)
        ((V t)ᵀ * S t * V t + (U t)ᵀ * Q t * U t)ᵀ (Icc 0 T) t :=
      HasFDerivAt.comp_hasDerivWithinAt t (LinearMap.toContinuousLinearMap
        (transposeLinearEquiv n n ℝ ℝ).toLinearMap).hasFDerivAt h'
    refine (h''.sub h').congr_deriv ?_
    simp only [transpose_add, transpose_mul, transpose_transpose, (hS t ht).eq, (hQ t ht).eq,
      Matrix.mul_assoc, sub_self]
  have := constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)) fun _ hs => ⟨ht.1.trans hs.1, hs.2.le⟩)) t ht
  rw [h.fst_zero, h.snd_zero, transpose_one, Matrix.one_mul, hW.eq, sub_self, sub_eq_zero] at this
  exact this

/-- The quadratic form of `Uᵀ V` does not decrease. -/
private theorem monotoneOn_dotProduct (hS : ∀ t ∈ Icc 0 T, (S t).PosSemidef)
    (hQ : ∀ t ∈ Icc 0 T, (Q t).PosSemidef) (z : n → ℝ) :
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => (U t *ᵥ z) ⬝ᵥ (V t *ᵥ z))
      ((V t *ᵥ z) ⬝ᵥ S t *ᵥ (V t *ᵥ z) + (U t *ᵥ z) ⬝ᵥ Q t *ᵥ (U t *ᵥ z)) (Icc 0 T) t) ∧
      MonotoneOn (fun t => (U t *ᵥ z) ⬝ᵥ (V t *ᵥ z)) (Icc 0 T) := by
  let q : Matrix n n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => z ⬝ᵥ M *ᵥ z
      map_add' := fun M N => by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c M => by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  have hq (M N : Matrix n n ℝ) : q (Mᵀ * N) = (M *ᵥ z) ⬝ᵥ (N *ᵥ z) := by
    change z ⬝ᵥ (Mᵀ * N) *ᵥ z = _
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun t => (U t *ᵥ z) ⬝ᵥ (V t *ᵥ z))
      ((V t *ᵥ z) ⬝ᵥ S t *ᵥ (V t *ᵥ z) + (U t *ᵥ z) ⬝ᵥ Q t *ᵥ (U t *ᵥ z)) (Icc 0 T) t := by
    have he : q ((V t)ᵀ * S t * V t + (U t)ᵀ * Q t * U t) =
        (V t *ᵥ z) ⬝ᵥ S t *ᵥ (V t *ᵥ z) + (U t *ᵥ z) ⬝ᵥ Q t *ᵥ (U t *ᵥ z) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, mulVec_mulVec, mulVec_mulVec, ← hq, ← hq]
      exact map_add q _ _
    exact ((HasFDerivAt.comp_hasDerivWithinAt t q.hasFDerivAt (h.hasDeriv_transpose_mul
      (fun t ht => (hS t ht).isHermitian) ht)).congr_deriv he).congr
        (fun t _ => (hq _ _).symm) (hq _ _).symm
  refine ⟨hd, monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_⟩
  have ht := interior_subset ht
  exact add_nonneg (by simpa using (hS t ht).dotProduct_mulVec_nonneg (V t *ᵥ z))
    (by simpa using (hQ t ht).dotProduct_mulVec_nonneg (U t *ᵥ z))

/-- If all data are positive semidefinite, then `U` is invertible at all times. -/
private theorem isUnit_of_posSemidef (hA : ContinuousOn A (Icc 0 T)) (hW : W.PosSemidef)
    (hS : ∀ t ∈ Icc 0 T, (S t).PosSemidef) (hQ : ∀ t ∈ Icc 0 T, (Q t).PosSemidef) {t : ℝ}
    (ht : t ∈ Icc 0 T) : IsUnit (U t) := by
  rw [← mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (U t).mulVecLin).mpr fun z hz => ?_
  replace hz : U t *ᵥ z = 0 := hz
  obtain ⟨hd, hm⟩ := h.monotoneOn_dotProduct hS hQ z
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  -- The quadratic form is zero on the whole interval up to `t`.
  have hzero (r : ℝ) (hr : r ∈ Icc 0 t) : (U r *ᵥ z) ⬝ᵥ (V r *ᵥ z) = 0 := by
    refine le_antisymm ?_ ?_
    · have := hm (hsub hr) ht hr.2
      simpa [hz] using this
    · have := hm ⟨le_rfl, ht.1.trans ht.2⟩ (hsub hr) hr.1
      simp only [h.fst_zero, h.snd_zero, one_mulVec] at this
      exact le_trans (by simpa using hW.dotProduct_mulVec_nonneg z) this
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simpa [h.fst_zero] using hz
  have hSV (r : ℝ) (hr : r ∈ Icc 0 t) : S r *ᵥ (V r *ᵥ z) = 0 := by
    have h₁ := ((hd r (hsub hr)).mono hsub).congr (fun r hr => (hzero r hr).symm) (hzero r hr).symm
    have h₂ := (uniqueDiffOn_Icc ht₀ r hr).eq_deriv _ h₁ (hasDerivWithinAt_const r _ (0 : ℝ))
    have h₃ := (hS r (hsub hr)).dotProduct_mulVec_nonneg (V r *ᵥ z)
    have h₄ := (hQ r (hsub hr)).dotProduct_mulVec_nonneg (U r *ᵥ z)
    simp only [star_trivial] at h₃ h₄
    refine ((hS r (hsub hr)).dotProduct_mulVec_zero_iff).mp ?_
    simpa using le_antisymm (by linarith) h₃
  -- So `U z` solves a linear equation, and it is zero at the end.
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono hsub)
  let e : Matrix n n ℝ →L[ℝ] n → ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => M *ᵥ z
      map_add' := fun M N => add_mulVec _ _ _
      map_smul' := fun c M => smul_mulVec _ _ _ }
  have hu (r : ℝ) (hr : r ∈ Icc 0 t) :
      HasDerivWithinAt (fun r => U r *ᵥ z) (-(A r *ᵥ (U r *ᵥ z))) (Icc 0 t) r := by
    have := (HasFDerivAt.comp_hasDerivWithinAt r e.hasFDerivAt
      (h.hasDeriv_fst r (hsub hr))).mono hsub
    refine this.congr_deriv ?_
    change (S r * V r - A r * U r) *ᵥ z = _
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hSV r hr, zero_sub]
  have hleft {w w' : ℝ → n → ℝ} (h : ∀ r ∈ Icc 0 t, HasDerivWithinAt w (w' r) (Icc 0 t) r) :
      ∀ r ∈ Ioc 0 t, HasDerivWithinAt w (w' r) (Iic r) r := fun r hr =>
    (h r (Ioc_subset_Icc_self hr)).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin _ (Ioi_mem_nhds hr.1)) fun _ hs => ⟨le_of_lt hs.2, hs.1.trans hr.2⟩)
  have := ODE_solution_unique_of_mem_Icc_left (v := fun r x => -(A r *ᵥ x)) (s := fun _ => univ)
    (K := M.toNNReal) (g := fun _ => 0) (fun r hr => LipschitzWith.lipschitzOnWith
      (LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, neg_sub_neg, ← mulVec_sub, ← norm_neg (x - y), neg_sub]
        exact (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right
          ((hM r (Ioc_subset_Icc_self hr)).trans (Real.le_coe_toNNReal M)) (norm_nonneg _))))
    (fun r hr => (hu r hr).continuousWithinAt) (hleft hu) (fun _ _ => mem_univ _)
    continuousOn_const (fun r _ => by simpa using hasDerivWithinAt_const r _ (0 : n → ℝ))
    (fun _ _ => mem_univ _) hz (left_mem_Icc.mpr ht₀.le)
  simpa [h.fst_zero] using this

/-- If `U` is invertible, then `V U⁻¹` solves the Riccati equation. -/
private theorem hasDeriv_mul_inv {t : ℝ} (ht : t ∈ Icc 0 T) (hU : IsUnit (U t)) :
    HasDerivWithinAt (fun t => V t * (U t)⁻¹)
      ((A t)ᵀ * (V t * (U t)⁻¹) + V t * (U t)⁻¹ * A t + Q t -
        V t * (U t)⁻¹ * S t * (V t * (U t)⁻¹)) (Icc 0 T) t := by
  have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ _
  have hdet := (isUnit_iff_isUnit_det _).mp hU
  have hi : HasDerivWithinAt (fun t => (U t)⁻¹)
      (-((U t)⁻¹ * (S t * V t - A t * U t) * (U t)⁻¹)) (Icc 0 T) t := by
    simp only [nonsing_inv_eq_ringInverse]
    obtain ⟨u, hu⟩ := hU
    have hd := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu] at hd
    refine (HasFDerivAt.comp_hasDerivWithinAt t hd (h.hasDeriv_fst t ht)).congr_deriv ?_
    simp [← hu]
  refine ((h.hasDeriv_snd t ht).mul hi).congr_deriv ?_
  have h₁ : U t * (U t)⁻¹ = 1 := mul_nonsing_inv _ hdet
  calc _ = Q t * (U t * (U t)⁻¹) + (A t)ᵀ * (V t * (U t)⁻¹) -
        V t * (U t)⁻¹ * S t * (V t * (U t)⁻¹) + V t * (U t)⁻¹ * A t * (U t * (U t)⁻¹) := by
        noncomm_ring
    _ = _ := by
        rw [h₁, Matrix.mul_one, Matrix.mul_one]
        abel

omit h in
private theorem isSymm_mul_inv {t : ℝ} (hU : IsUnit (U t)) (hs : ((U t)ᵀ * V t).IsSymm) :
    V t * (U t)⁻¹ = ((U t)⁻¹)ᵀ * ((U t)ᵀ * V t) * (U t)⁻¹ ∧ (V t * (U t)⁻¹).IsSymm := by
  have hdet := (isUnit_iff_isUnit_det _).mp hU
  have h₁ : ((U t)⁻¹)ᵀ * (U t)ᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv _ hdet, transpose_one]
  have he : V t * (U t)⁻¹ = ((U t)⁻¹)ᵀ * ((U t)ᵀ * V t) * (U t)⁻¹ := by
    rw [← Matrix.mul_assoc _ _ (V t), h₁, Matrix.one_mul]
  refine ⟨he, ?_⟩
  rw [he, IsSymm, transpose_mul, transpose_mul, hs.eq, transpose_transpose]
  simp only [Matrix.mul_assoc]

end IsPencilSolution

/-- Solutions of the Riccati equation with a final value come from the linear system in reversed
time. -/
private theorem exists_riccati_of_isUnit (hW : W.IsSymm) (hS : ∀ t ∈ Icc 0 T, (S t).IsSymm)
    (hQ : ∀ t ∈ Icc 0 T, (Q t).IsSymm) {U V : ℝ → Matrix n n ℝ}
    (h : IsPencilSolution (fun t => A (T - t)) (fun t => S (T - t)) (fun t => Q (T - t)) W T U V)
    (hU : ∀ t ∈ Icc 0 T, IsUnit (U t)) :
    ∃ P : ℝ → Matrix n n ℝ, P T = W ∧ (∀ t ∈ Icc 0 T, (P t).IsSymm) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt P
        (-((A t)ᵀ * P t + P t * A t + Q t - P t * S t * P t)) (Icc 0 T) t) ∧
      ∀ t, P t = V (T - t) * (U (T - t))⁻¹ := by
  have hm : MapsTo (fun t => T - t) (Icc 0 T) (Icc 0 T) := fun t ht =>
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine ⟨fun t => V (T - t) * (U (T - t))⁻¹, ?_, fun t ht => ?_, fun t ht => ?_, fun _ => rfl⟩
  · simp [h.fst_zero, h.snd_zero]
  · exact (IsPencilSolution.isSymm_mul_inv (hU _ (hm ht)) (h.isSymm_transpose_mul hW
      (fun t ht => hS _ (hm ht)) (fun t ht => hQ _ (hm ht)) (hm ht))).2
  · have h' := (h.hasDeriv_mul_inv (hm ht) (hU _ (hm ht))).scomp t
      ((hasDerivWithinAt_id t (Icc 0 T)).const_sub T) hm
    refine HasDerivWithinAt.congr_deriv h' ?_
    simp

omit [Fintype n] [DecidableEq n] in
private theorem continuousOn_comp_sub {F : ℝ → Matrix n n ℝ} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun t => F (T - t)) (Icc 0 T) :=
  hF.comp (by fun_prop) fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

omit [DecidableEq n] in
/-- **Existence for the Riccati differential equation.** If the coefficients are continuous, and
`S`, `Q` and the final value are positive semidefinite, then
`-P' = Aᵀ P + P A + Q - P S P` has a solution on the whole interval, and this solution is positive
semidefinite. For `S = B R⁻¹ Bᵀ` this is the equation of the linear-quadratic regulator.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §5.5.2,
Proposition 5.3. -/
theorem exists_riccati_of_posSemidef (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
    (hS : ContinuousOn S (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T)) (hW : W.PosSemidef)
    (hS' : ∀ t ∈ Icc 0 T, (S t).PosSemidef) (hQ' : ∀ t ∈ Icc 0 T, (Q t).PosSemidef) :
    ∃ P : ℝ → Matrix n n ℝ, P T = W ∧ (∀ t ∈ Icc 0 T, (P t).PosSemidef) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt P
        (-((A t)ᵀ * P t + P t * A t + Q t - P t * S t * P t)) (Icc 0 T) t := by
  classical
  have hm {t : ℝ} (ht : t ∈ Icc 0 T) : T - t ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  obtain ⟨p, -, -, h⟩ := exists_isPencilSolution hT (continuousOn_comp_sub hA)
    (continuousOn_comp_sub hS) (continuousOn_comp_sub hQ) W
  have hU (t : ℝ) (ht : t ∈ Icc 0 T) := h.isUnit_of_posSemidef (continuousOn_comp_sub hA) hW
    (fun t ht => hS' _ (hm ht)) (fun t ht => hQ' _ (hm ht)) ht
  obtain ⟨P, hP, -, hd, he⟩ := exists_riccati_of_isUnit (S := S) (Q := Q) (W := W) hW.isHermitian
    (fun t ht => (hS' t ht).isHermitian) (fun t ht => (hQ' t ht).isHermitian) h hU
  refine ⟨P, hP, fun t ht => ?_, hd⟩
  have hs := h.isSymm_transpose_mul hW.isHermitian (fun t ht => (hS' _ (hm ht)).isHermitian)
    (fun t ht => (hQ' _ (hm ht)).isHermitian) (hm ht)
  rw [he, (IsPencilSolution.isSymm_mul_inv (U := fun t => (p t).1) (V := fun t => (p t).2)
    (hU _ (hm ht)) hs).1]
  have hpos : ((p (T - t)).1ᵀ * (p (T - t)).2).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg hs fun z => ?_
    have := (h.monotoneOn_dotProduct (fun t ht => hS' _ (hm ht)) (fun t ht => hQ' _ (hm ht)) z).2
      (left_mem_Icc.mpr hT) (hm ht) (hm ht).1
    simp only [h.fst_zero, h.snd_zero, one_mulVec] at this
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact le_trans (by simpa using hW.dotProduct_mulVec_nonneg z) this
  simpa using hpos.conjTranspose_mul_mul_same ((p (T - t)).1)⁻¹

omit [DecidableEq n] in
/-- **Riccati equations close to a solvable one.** Under the assumptions of
`exists_riccati_of_posSemidef`, the equation with `S - ε N` instead of `S` has a symmetric solution
on the whole interval for all small `ε`, for any continuous symmetric `N`. In a differential game,
`N` comes from the disturbance, and `S - ε N` does not have to be positive semidefinite. -/
theorem eventually_exists_riccati {N : ℝ → Matrix n n ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hS : ContinuousOn S (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T))
    (hN : ContinuousOn N (Icc 0 T)) (hW : W.PosSemidef) (hS' : ∀ t ∈ Icc 0 T, (S t).PosSemidef)
    (hQ' : ∀ t ∈ Icc 0 T, (Q t).PosSemidef) (hN' : ∀ t ∈ Icc 0 T, (N t).IsSymm) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∃ P : ℝ → Matrix n n ℝ, P T = W ∧ (∀ t ∈ Icc 0 T, (P t).IsSymm) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt P
        (-((A t)ᵀ * P t + P t * A t + Q t - P t * (S t - ε • N t) * P t)) (Icc 0 T) t := by
  have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ _
  classical
  have hm {t : ℝ} (ht : t ∈ Icc 0 T) : T - t ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hA₁ := continuousOn_comp_sub hA
  have hS₁ := continuousOn_comp_sub hS
  have hQ₁ := continuousOn_comp_sub hQ
  have hN₁ := continuousOn_comp_sub hN
  obtain ⟨p, hp₀, hp, h⟩ := exists_isPencilSolution hT hA₁ hS₁ hQ₁ W
  -- All matrices close to some `U t` are invertible.
  have hcont : ContinuousOn (fun t => (p t).1) (Icc 0 T) := fun t ht =>
    (h.hasDeriv_fst t ht).continuousWithinAt
  obtain ⟨δ, hδ, hunit⟩ := (isCompact_Icc.image_of_continuousOn hcont).exists_thickening_subset_open
    (Units.isOpen (R := Matrix n n ℝ)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact h.isUnit_of_posSemidef hA₁ hW (fun t ht => hS' _ (hm ht))
        (fun t ht => hQ' _ (hm ht)) ht)
  obtain ⟨C, hC⟩ := exists_forall_dist_le_abs_mul (continuousOn_pencil hA₁ hS₁ hQ₁)
    (continuousOn_pencil (A := 0) (Q := 0) continuousOn_const hN₁.neg continuousOn_const)
    ((1 : Matrix n n ℝ), W)
  have hlim : Tendsto (fun ε : ℝ => |ε| * C) (𝓝 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => |ε| * C := by fun_prop
    simpa using this.tendsto 0
  have hone : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 := by
    have : Tendsto (fun ε : ℝ => |ε|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
    exact (this.eventually_lt_const one_pos).mono fun _ h => h.le
  filter_upwards [hlim.eventually_lt_const hδ, hone] with ε hε hε₁
  obtain ⟨z, hz₀, hz, h'⟩ := exists_isPencilSolution hT hA₁
    (hS₁.sub (hN₁.const_smul ε)) hQ₁ W
  have hpencil (t : ℝ) (x : Matrix n n ℝ × Matrix n n ℝ) :
      pencil (fun t => A (T - t)) (fun t => S (T - t) - ε • N (T - t)) (fun t => Q (T - t)) t x =
        pencil (fun t => A (T - t)) (fun t => S (T - t)) (fun t => Q (T - t)) t x +
          ε • pencil 0 (fun t => -N (T - t)) 0 t x := by
    rw [pencil_apply, pencil_apply, pencil_apply]
    refine Prod.ext ?_ ?_
    · change (S (T - t) - ε • N (T - t)) * x.2 - A (T - t) * x.1 =
        S (T - t) * x.2 - A (T - t) * x.1 + ε • (-N (T - t) * x.2 - 0 * x.1)
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.zero_mul, sub_zero, Matrix.neg_mul, smul_neg]
      abel
    · change _ = Q (T - t) * x.1 + (A (T - t))ᵀ * x.2 + ε • (0 * x.1 + 0ᵀ * x.2)
      rw [transpose_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero, smul_zero, add_zero]
  obtain ⟨P, hP, hs, hd, -⟩ := exists_riccati_of_isUnit (S := fun t => S t - ε • N t)
    hW.isHermitian (fun t ht => ((hS' t ht).isHermitian : (S t).IsSymm).sub ((hN' t ht).smul ε))
    (fun t ht => (hQ' t ht).isHermitian) h' fun t ht => by
      refine hunit (Metric.mem_thickening_iff.mpr ⟨_, mem_image_of_mem _ ht, ?_⟩)
      exact (le_max_left _ _).trans_lt ((hC ε hε₁ p z hp₀ hz₀ hp
        (fun t ht => (hz t ht).congr_deriv (hpencil t _)) t ht).trans_lt hε)
  exact ⟨P, hP, hs, hd⟩

end

end GameTheoryLib.MathlibExtras
