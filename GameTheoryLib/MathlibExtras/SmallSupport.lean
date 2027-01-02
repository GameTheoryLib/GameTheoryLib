module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sums with few terms

A nonnegative combination of vectors in dimension `d` can be replaced by one with the same sum and
at most `d` positive weights, without decreasing a given linear objective. For a mixture
of probability laws, the dimension can be taken to be the size of the mixture's support.
-/

namespace GameTheoryLib.MathlibExtras

public section

section Linear

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- If more than `finrank ℝ E` weights are positive, one of them can be set to zero. The sum stays
the same and the objective `v` does not decrease. -/
private theorem exists_smaller_support [FiniteDimensional ℝ E] (x : ι → E)
    (φ : E →ₗ[ℝ] ℝ) (v : ι → ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hφ : ∀ i, w i ≠ 0 → 0 < φ (x i))
    (hcard : Module.finrank ℝ E < {i | w i ≠ 0}.ncard) :
    ∃ w' : ι → ℝ, (∀ i, 0 ≤ w' i) ∧ {i | w' i ≠ 0} ⊂ {i | w i ≠ 0} ∧
      ∑ i, w' i • x i = ∑ i, w i • x i ∧ ∑ i, w i * v i ≤ ∑ i, w' i * v i := by
  classical
  -- There is a linear relation between the vectors with positive weights.
  obtain ⟨g, hg₀, hgx, hgv, j, hj⟩ : ∃ g : ι → ℝ, (∀ i, w i = 0 → g i = 0) ∧
      ∑ i, g i • x i = 0 ∧ 0 ≤ ∑ i, g i * v i ∧ ∃ i, g i ≠ 0 := by
    have hdep : ¬ LinearIndependent ℝ fun i : {i | w i ≠ 0} => x i := by
      intro h
      have := h.fintype_card_le_finrank
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
      omega
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, i, hi⟩ := hdep
    let g' (i : ι) : ℝ := if h : w i ≠ 0 then g ⟨i, h⟩ else 0
    have hg' : ∑ i, g' i • x i = 0 := by
      refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun k hk => ?_)
        fun k => ?_).symm.trans hg
      · have hk' : w k = 0 := by simpa using hk
        simp [g', hk']
      · simp only [g', dite_eq_left (show w k ≠ 0 from k.2)]
    have hi' : g' i ≠ 0 := by simpa only [g', dite_eq_left (show w i ≠ 0 from i.2)] using hi
    have hz (k : ι) (hk : w k = 0) : g' k = 0 := by simp [g', hk]
    rcases le_total 0 (∑ i, g' i * v i) with h | h
    · exact ⟨g', hz, hg', h, i, hi'⟩
    · exact ⟨fun i => -g' i, fun k hk => by simp [hz k hk], by simp [hg'], by simpa using h, i,
        neg_ne_zero.mpr hi'⟩
  -- Some coefficient is negative, because `φ` is positive on these vectors.
  obtain ⟨k, hk⟩ : ∃ k, g k < 0 := by
    by_contra! h
    have hsum : ∑ i, g i * φ (x i) = 0 := by simpa using congrArg φ hgx
    have hterm (i : ι) : 0 ≤ g i * φ (x i) := by
      by_cases hi : w i = 0
      · simp [hg₀ i hi]
      · exact mul_nonneg (h i) (hφ i hi).le
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).mp hsum j (Finset.mem_univ j)
    exact (mul_ne_zero hj (hφ j fun h => hj (hg₀ j h)).ne') this
  -- Move along the relation until the first weight reaches zero.
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image {i | g i < 0} (fun i => w i / -g i)
    ⟨k, by simpa using hk⟩
  simp only [Finset.mem_filter_univ] at hm hmin
  let t := w m / -g m
  have ht : 0 ≤ t := div_nonneg (hw m) (neg_nonneg.mpr hm.le)
  refine ⟨fun i => w i + t * g i, fun i => ?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge (g i) 0 with h | h
    · have : t * -g i ≤ w i := (le_div_iff₀ (neg_pos.mpr h)).mp (hmin i h)
      linarith
    · exact add_nonneg (hw i) (mul_nonneg ht h)
  · refine ⟨fun i hi h => hi ?_, fun h => ?_⟩
    · simp only [h, hg₀ i h, mul_zero, add_zero]
    · refine h (a := m) (fun h' => hm.ne (hg₀ m h')) ?_
      simp only [t]
      field_simp [hm.ne]
      ring
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hgx, smul_zero,
      add_zero]
  · simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg ht hgv)

/-- A nonnegative combination of vectors in a space of dimension `d` can be replaced by one with
the same sum and at most `d` positive weights, without decreasing the linear objective `v`. The
vectors must lie strictly on one side of a hyperplane through the origin. -/
theorem exists_ncard_support_le [FiniteDimensional ℝ E] (x : ι → E) (φ : E →ₗ[ℝ] ℝ)
    (v : ι → ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hφ : ∀ i, w i ≠ 0 → 0 < φ (x i)) :
    ∃ w' : ι → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      ∑ i, w' i • x i = ∑ i, w i • x i ∧ ∑ i, w i * v i ≤ ∑ i, w' i * v i ∧
      {i | w' i ≠ 0}.ncard ≤ Module.finrank ℝ E := by
  induction h : {i | w i ≠ 0}.ncard using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases le_or_gt {i | w i ≠ 0}.ncard (Module.finrank ℝ E) with hle | hlt
    · exact ⟨w, hw, fun _ h => h, rfl, le_rfl, hle⟩
    · obtain ⟨w₁, hw₁, hsub, hx, hv⟩ := exists_smaller_support x φ v hw hφ hlt
      obtain ⟨w₂, hw₂, hz, hx₂, hv₂, hcard⟩ := ih _ (h ▸ Set.ncard_lt_ncard hsub) hw₁
        (fun i hi => hφ i (hsub.1 hi)) rfl
      exact ⟨w₂, hw₂, fun i hi => hz i (by_contra fun h' => hsub.1 h' hi), hx₂.trans hx,
        hv.trans hv₂, hcard⟩

end Linear

open Convexity

variable {ι X : Type*}

/-- A reweighting that preserves the mixture and uses at most the size of its support
plus an allowance of `extra` components for additional constraints. -/
structure IsSupportReduction (p : StdSimplex ℝ ι) (q : ι → StdSimplex ℝ X)
    (p' : StdSimplex ℝ ι) (extra : ℕ := 0) : Prop where
  /-- No new component enters the mixture. -/
  support_subset : p'.weights.support ⊆ p.weights.support
  /-- The mixture is unchanged. -/
  iConvexComb_eq : p'.iConvexComb q = p.iConvexComb q
  /-- The number of retained components respects the bound. -/
  card_le : p'.weights.support.card ≤ (p.iConvexComb q).weights.support.card + extra

/-- Preserve a mixture of laws and `k` further averages without decreasing a linear
objective. Each extra average increases the bound on support size by one. -/
theorem exists_isSupportReduction_of_moments {k : ℕ} (p : StdSimplex ℝ ι)
    (q : ι → StdSimplex ℝ X) (u : Fin k → ι → ℝ) (v : ι → ℝ) :
    ∃ p', IsSupportReduction p q p' k ∧ (∀ j, p'.iConvexComb (u j) = p.iConvexComb (u j)) ∧
      p.iConvexComb v ≤ p'.iConvexComb v := by
  classical
  let S := (p.iConvexComb q).weights.support
  let I := p.weights.support
  let x (i : I) : S ⊕ Fin k → ℝ := Sum.elim (fun s => (q i).weights s) (fun j => u j i)
  let φ : (S ⊕ Fin k → ℝ) →ₗ[ℝ] ℝ := ∑ s : S, LinearMap.proj (.inl s)
  have hφ (i : I) : φ (x i) = 1 := by
    have hsub : (q i).weights.support ⊆ S :=
      fun s hs => mem_support_iConvexComb_iff.mpr ⟨i, i.property, hs⟩
    simp only [φ, LinearMap.sum_apply, LinearMap.proj_apply, x, Sum.elim_inl, Finset.sum_coe_sort]
    exact (Finsupp.sum_of_support_subset (q i).weights hsub (fun _ z => z)
      (fun _ _ => rfl)).symm.trans (q i).total
  obtain ⟨w, hw, -, hx, hv, hc⟩ := exists_ncard_support_le x φ (fun i => v i)
    (w := fun i => p.weights i) (fun i => p.weights_nonneg i) fun i _ => (hφ i).symm ▸ one_pos
  have htotal : ∑ i, w i = 1 := by
    have h := congrArg φ hx
    simp only [map_sum, map_smul, hφ, smul_eq_mul, mul_one, Finset.sum_coe_sort] at h
    exact h.trans p.total
  let t : StdSimplex ℝ I := ⟨Finsupp.equivFunOnFinite.symm w, hw, by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact htotal⟩
  let p' := t.map (Subtype.val : I → ι)
  have hs : p'.weights.support = t.weights.support.image Subtype.val :=
    Finsupp.support_mapDomain_of_nonneg t.nonneg _
  have hsub : p'.weights.support ⊆ p.weights.support := by
    rw [hs]
    exact Finset.image_subset_iff.mpr fun i _ => i.property
  have hcoord (j : S ⊕ Fin k) :
      ∑ i, w i * x i j = ∑ i : I, p.weights i * x i j := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hx j
  refine ⟨p', ⟨hsub, ?_, ?_⟩, ?_, ?_⟩
  · ext s
    by_cases h : s ∈ S
    · rw [weights_iConvexComb_apply, weights_iConvexComb_apply, iConvexComb_map,
        iConvexComb_eq_sum p, Finsupp.sum, ← Finset.sum_coe_sort, iConvexComb_eq_univ_sum t]
      exact hcoord (.inl ⟨s, h⟩)
    · have h' : s ∉ (p'.iConvexComb q).weights.support := by
        intro hm
        obtain ⟨i, hi, hsi⟩ := mem_support_iConvexComb_iff.mp hm
        exact h (mem_support_iConvexComb_iff.mpr ⟨i, hsub hi, hsi⟩)
      rw [Finsupp.notMem_support_iff.mp h', Finsupp.notMem_support_iff.mp h]
  · rw [hs]
    refine Finset.card_image_le.trans ?_
    have ht : (t.weights.support : Set I) = {i | w i ≠ 0} :=
      Set.ext fun _ => Finsupp.mem_support_iff
    rw [← ht, Set.ncard_coe_finset, Module.finrank_pi, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_fin] at hc
    exact hc
  · intro j
    rw [iConvexComb_map, iConvexComb_eq_sum p, Finsupp.sum, ← Finset.sum_coe_sort,
      iConvexComb_eq_univ_sum t]
    exact hcoord (.inr j)
  · rw [iConvexComb_map, iConvexComb_eq_univ_sum t, iConvexComb_eq_sum p, Finsupp.sum,
      ← Finset.sum_coe_sort]
    exact hv

/-- Reduce a mixture of finitely supported laws without decreasing the average of a
given function of the label. Neither the label type nor the outcome type need be finite. -/
theorem exists_isSupportReduction (p : StdSimplex ℝ ι) (q : ι → StdSimplex ℝ X) (v : ι → ℝ) :
    ∃ p', IsSupportReduction p q p' ∧ p.iConvexComb v ≤ p'.iConvexComb v := by
  obtain ⟨p', h, -, hv⟩ := exists_isSupportReduction_of_moments p q (k := 0) Fin.elim0 v
  exact ⟨p', h, hv⟩

end

end GameTheoryLib.MathlibExtras
