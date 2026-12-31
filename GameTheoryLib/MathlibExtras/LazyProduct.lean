module

public import GameTheoryLib.MathlibExtras.FrozenChain
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import GameTheoryLib.MathlibExtras.LazyChain
import GameTheoryLib.MathlibExtras.ProductLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Independent chains with one lazy coordinate

The coordinates of a product chain move independently. If coordinate `i` stays where it is with
positive probability, then after many steps one more move of coordinate `i` hardly matters.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Function

/-- A law that gives weight at least `δ` to a point is a mixture of this point and another law. -/
theorem exists_iConvexComb_eq_add {A : Type*} [Finite A] {p : StdSimplex ℝ A} {a : A} {δ : ℝ}
    (h : δ ≤ p.weights a) (h₁ : δ < 1) :
    ∃ q : StdSimplex ℝ A, ∀ f : A → ℝ,
      p.iConvexComb f = δ * f a + (1 - δ) * q.iConvexComb f := by
  classical
  let := Fintype.ofFinite A
  have hδ : 0 < 1 - δ := sub_pos.mpr h₁
  have hp : ∑ b, p.weights b = 1 := StdSimplex.total_of_fintype _
  let q : StdSimplex ℝ A := ⟨Finsupp.equivFunOnFinite.symm fun b =>
      (p.weights b - if b = a then δ else 0) / (1 - δ), fun b => by
    refine div_nonneg ?_ hδ.le
    split_ifs with hb
    · rw [hb]
      exact sub_nonneg.mpr h
    · rw [sub_zero]
      exact p.weights_nonneg b, by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp [← Finset.sum_div, hp, hδ.ne']⟩
  have hq (b : A) : (1 - δ) * q.weights b = p.weights b - if b = a then δ else 0 :=
    mul_div_cancel₀ _ hδ.ne'
  refine ⟨q, fun f => ?_⟩
  rw [iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum, Finset.mul_sum]
  simp only [← mul_assoc, hq, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- The transition operator of independent chains, one for each coordinate. -/
@[expose]
noncomputable def productOp (P : ∀ i, X i → StdSimplex ℝ (X i)) :
    ((∀ i, X i) → ℝ) →L[ℝ] ((∀ i, X i) → ℝ) :=
  transitionOp fun s => independentProduct fun i => P i (s i)

private theorem productOp_mul (P P' : ∀ i, X i → StdSimplex ℝ (X i)) :
    productOp P * productOp P' = productOp fun i a => (P i a).iConvexComb (P' i) := by
  ext f s
  change (independentProduct fun i => P i (s i)).iConvexComb (fun y =>
    (independentProduct fun i => P' i (y i)).iConvexComb f) = _
  rw [iConvexComb_assoc, iConvexComb_independentProduct_kernel]
  rfl

/-- Only coordinate `i` moves. -/
private noncomputable def coordOp (i : ι) (k : X i → StdSimplex ℝ (X i)) :
    ((∀ i, X i) → ℝ) →L[ℝ] ((∀ i, X i) → ℝ) :=
  productOp (update (fun _ => .single) i k)

private theorem coordOp_apply (i : ι) (k : X i → StdSimplex ℝ (X i)) (f : (∀ i, X i) → ℝ)
    (s : ∀ i, X i) : coordOp i k f s = (k (s i)).iConvexComb fun a => f (update s i a) := by
  have h : (fun j => update (fun _ => StdSimplex.single) i k j (s j)) =
      update (fun j => StdSimplex.single (R := ℝ) (s j)) i (k (s i)) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  change (independentProduct fun j => update (fun _ => StdSimplex.single (R := ℝ)) i k j
    (s j)).iConvexComb f = _
  rw [h, iConvexComb_independentProduct_update, independentProduct_single]
  simp

/-- Let coordinate `i` stay where it is with probability at least `δ`. Then the values of a function
after `w` steps hardly change, if coordinate `i` moves once more. -/
theorem norm_productOp_pow_le (P : ∀ i, X i → StdSimplex ℝ (X i)) (i : ι) {δ : ℝ} (h₀ : 0 < δ)
    (h₁ : δ < 1) (hP : ∀ a, δ ≤ (P i a).weights a) (f : (∀ i, X i) → ℝ) (w : ℕ) :
    ‖(productOp P ^ w) fun s => ((P i (s i)).iConvexComb fun a => f (update s i a)) - f s‖ ≤
      ‖f‖ * √((1 - δ) / (δ * (w + 1))) := by
  rcases isEmpty_or_nonempty (∀ i, X i) with hX | hX
  · rw [Subsingleton.elim f 0, norm_zero, zero_mul]
    exact (norm_of_subsingleton _).le
  choose q hq using fun a => exists_iConvexComb_eq_add (hP a) h₁
  have hT : coordOp i (P i) = δ • 1 + (1 - δ) • coordOp i q := by
    ext f s
    change coordOp i (P i) f s = δ * f s + (1 - δ) * coordOp i q f s
    rw [coordOp_apply, coordOp_apply, hq, update_eq_self]
  have hTS : coordOp i (P i) * productOp (update P i .single) = productOp P := by
    refine (productOp_mul _ _).trans (congrArg productOp ?_)
    funext j a
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have hST : productOp (update P i .single) * coordOp i (P i) = productOp P := by
    refine (productOp_mul _ _).trans (congrArg productOp ?_)
    funext j a
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have hf : (fun s => ((P i (s i)).iConvexComb fun a => f (update s i a)) - f s) =
      (coordOp i (P i) - 1) f := by
    funext s
    exact congrArg (· - f s) (coordOp_apply i (P i) f s).symm
  have hn := norm_pow_mul_lazy_sub_one_le (S := productOp (update P i .single)) (Q := coordOp i q)
    (norm_transitionOp_le _) (norm_transitionOp_le _) h₀ h₁.le (hT ▸ hST.trans hTS.symm) w
  rw [← hT, hST] at hn
  rw [hf, mul_comm]
  exact ContinuousLinearMap.le_of_opNorm_le _ hn f

end

end GameTheoryLib.MathlibExtras
