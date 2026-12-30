module

public import GameTheoryLib.MathlibExtras.EmpiricalLaw

/-!
# Changing the factors of a product law

When one factor of a product law is replaced, the average of a function is an average over
the new factor, with the other coordinates drawn from the old product law. So the `ℓ¹` distance of
two product laws is at most the sum of the distances of their factors.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Function

/-- Averages of a function bounded by `C` under two laws differ by at most `C` times the `ℓ¹`
distance of the laws. -/
theorem abs_iConvexComb_sub_le {Y : Type*} [Fintype Y] {f : Y → ℝ} {C : ℝ} (hf : ∀ y, |f y| ≤ C)
    (p q : StdSimplex ℝ Y) : |p.iConvexComb f - q.iConvexComb f| ≤ C * l1Dist p q := by
  have h (p : StdSimplex ℝ Y) : p.iConvexComb f = ∑ y, p.weights y * f y := by
    rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
    simp only [smul_eq_mul]
  rw [h, h, ← Finset.sum_sub_distrib, l1Dist, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf y) (abs_nonneg _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}

/-- Averages of a function that ignores coordinate `i` do not depend on factor `i`. -/
theorem iConvexComb_independentProduct_update_of_ignore (p : ∀ i, StdSimplex ℝ (X i)) (i : ι)
    (q : StdSimplex ℝ (X i)) {f : (∀ j, X j) → ℝ} (hf : ∀ x b, f (update x i b) = f x) :
    (independentProduct (update p i q)).iConvexComb f = (independentProduct p).iConvexComb f := by
  -- Draw from `p`, then redraw coordinate `i` from `q` and keep the other coordinates.
  let k : ∀ j, X j → StdSimplex ℝ (X j) := update (fun _ => .single) i fun _ => q
  have hk : (fun j => (p j).iConvexComb (k j)) = update p i q := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [k, update_self, iConvexComb_const]
    · simp only [k, update_of_ne hj, StdSimplex.iConvexComb_single]
  rw [← hk, ← iConvexComb_independentProduct_kernel, ← iConvexComb_assoc]
  refine iConvexComb_congr fun x _ => ?_
  refine Eq.trans (iConvexComb_congr fun y hy => ?_) (iConvexComb_const _ (f x))
  have hyx : y = update x i (y i) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
    · rw [update_of_ne hj]
      have h := hy
      rw [independentProduct_weights] at h
      replace h := Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ j)
      by_contra hne
      simp [k, update_of_ne hj, Ne.symm hne] at h
  rw [hyx, hf]

/-- To average over a product law with factor `i` replaced by `q`, draw coordinate `i` from `q`
and the other coordinates from the old product law. -/
theorem iConvexComb_independentProduct_update (p : ∀ i, StdSimplex ℝ (X i)) (i : ι)
    (q : StdSimplex ℝ (X i)) (f : (∀ j, X j) → ℝ) :
    (independentProduct (update p i q)).iConvexComb f =
      q.iConvexComb fun a => (independentProduct p).iConvexComb fun x => f (update x i a) := by
  rw [← iConvexComb_independentProduct_resample (update p i q) i f, update_self]
  exact iConvexComb_congr fun a _ =>
    iConvexComb_independentProduct_update_of_ignore p i q fun x b => by rw [update_idem]

section Change

variable [∀ i, Fintype (X i)]

/-- Averages of a function bounded by `C` under two product laws differ by at most `C` times
the sum of the `ℓ¹` distances of the factors. -/
theorem abs_iConvexComb_independentProduct_sub_le {f : (∀ i, X i) → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (p q : ∀ i, StdSimplex ℝ (X i)) :
    |(independentProduct p).iConvexComb f - (independentProduct q).iConvexComb f| ≤
      C * ∑ i, l1Dist (p i) (q i) := by
  -- Replace the factors one after the other.
  have key (s : Finset ι) : |(independentProduct (s.piecewise p q)).iConvexComb f -
      (independentProduct q).iConvexComb f| ≤ C * ∑ i ∈ s, l1Dist (p i) (q i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      let r := s.piecewise p q
      let h (a : X j) : ℝ := (independentProduct r).iConvexComb fun x => f (update x j a)
      have hh (a : X j) : |h a| ≤ C := (abs_iConvexComb_le _ _).trans
        ((iConvexComb_mono fun x _ => hf _).trans_eq (iConvexComb_const _ _))
      have hr : (independentProduct r).iConvexComb f = (q j).iConvexComb h := by
        have hself : update r j (q j) = r := by
          rw [← Finset.piecewise_eq_of_notMem s p q hj]
          exact update_eq_self j r
        rw [← iConvexComb_independentProduct_update, hself]
      rw [Finset.piecewise_insert, iConvexComb_independentProduct_update, Finset.sum_insert hj,
        mul_add]
      have h₁ := abs_iConvexComb_sub_le hh (p j) (q j)
      rw [← hr] at h₁
      exact (abs_sub_le _ _ _).trans (add_le_add h₁ ih)
  simpa using key Finset.univ

/-- The `ℓ¹` distance of two product laws is at most the sum of the distances of their
factors. -/
theorem l1Dist_independentProduct_le (p q : ∀ i, StdSimplex ℝ (X i)) :
    l1Dist (independentProduct p) (independentProduct q) ≤ ∑ i, l1Dist (p i) (q i) := by
  let w (x : ∀ i, X i) : ℝ :=
    (independentProduct p).weights x - (independentProduct q).weights x
  let f (x : ∀ i, X i) : ℝ := if 0 ≤ w x then 1 else -1
  have hf (x : ∀ i, X i) : |f x| ≤ 1 := by
    simp only [f]
    split_ifs <;> simp
  have h := (le_abs_self _).trans (abs_iConvexComb_independentProduct_sub_le hf p q)
  rw [one_mul] at h
  refine le_of_eq_of_le ?_ h
  simp only [iConvexComb_eq_sum]
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul, smul_eq_mul, ← sub_mul]
  change |w x| = w x * f x
  by_cases hx : 0 ≤ w x
  · simp only [f, hx, ite_true, mul_one, abs_of_nonneg hx]
  · simp only [f, hx, ite_false, mul_neg_one, abs_of_neg (not_le.mp hx)]

end Change

/-- The coordinates selected by an injective map are again independent draws. -/
theorem map_independentProduct_comp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {X : ι → Type*} (p : ∀ i, StdSimplex ℝ (X i)) {e : κ → ι}
    (he : Function.Injective e) :
    (independentProduct p).map (fun x k => x (e k)) = independentProduct fun k => p (e k) := by
  classical
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun y => ?_)
  let g (i : ι) (c : X i) : ℝ := if ∀ k (h : e k = i), h ▸ y k = c then 1 else 0
  have hg (x : ∀ i, X i) :
      ((StdSimplex.single fun k => x (e k)) : StdSimplex ℝ (∀ k, X (e k))).weights y =
        ∏ i, g i (x i) := by
    have h : (∀ i k (h : e k = i), h ▸ y k = x i) ↔ (fun k => x (e k)) = y :=
      ⟨fun h => funext fun k => (h _ k rfl).symm, fun h i k hk => by
        subst hk
        exact (congrFun h k).symm⟩
    simp only [g, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, true_imp_iff, h,
      StdSimplex.weights_single, Finsupp.single_apply]
  rw [← iConvexComb_weights_single, iConvexComb_map, independentProduct_weights,
    iConvexComb_congr fun x _ => hg x, iConvexComb_independentProduct]
  simp only [← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum (fun i => (p i).weights.support) fun i c => (p i).weights c * g i c]
  refine (Fintype.prod_of_injective e he _ _ (fun i hi => ?_) fun k => ?_).symm
  · have h (c : X i) : g i c = 1 := ite_eq_left fun k hk => absurd ⟨k, hk⟩ hi
    simp only [h, mul_one]
    exact (p i).total
  · have h (c : X (e k)) : g (e k) c = if y k = c then 1 else 0 := by
      refine if_congr ⟨fun h => h k rfl, fun h k' hk => ?_⟩ rfl rfl
      obtain rfl := he hk
      exact h
    simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finsupp.mem_support_iff]
    by_cases hy : (p (e k)).weights (y k) = 0 <;> simp [hy]

end

end GameTheoryLib.MathlibExtras
