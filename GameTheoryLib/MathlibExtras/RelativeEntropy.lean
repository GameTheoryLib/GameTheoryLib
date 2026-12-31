module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative entropy of finite distributions

The relative entropy of `p` with respect to `x` is the sum of `p i * log (p i / x i)`. It is not
negative if `x` gives weight to every outcome of `p`, and it is small only if `x` is close to `p`.

Mathlib defines `InformationTheory.klDiv` for measures, with values in `ℝ≥0∞`. Here the values are
real numbers, because the relative entropy is differentiated along paths in the simplex.

The log-sum inequality shows that the relative entropy is jointly convex. For product laws it is the
sum over the coordinates.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Real

/-- The tangent of `a * log (a / b)` at the ratio `r` lies below it. -/
theorem mul_log_add_sub_le_mul_log_div {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b)
    (hr : 0 < r) : a * log r + a - r * b ≤ a * log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using mul_nonneg hr.le hb
  have hb := hab ha
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (mul_pos hr hb) ha)) ha.le
  rw [log_div (mul_pos hr hb).ne' ha.ne', log_mul hr.ne' hb.ne', mul_sub a (r * b / a),
    mul_div_cancel₀ _ ha.ne'] at h
  rw [log_div ha.ne' hb.ne']
  linarith

/-- **The log-sum inequality.** Merging terms of a sum of `a * log (a / b)` does not increase it.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 2.7.1. -/
theorem sum_mul_log_sum_div_sum_le {κ : Type*} (s : Finset κ) {a b : κ → ℝ}
    (ha : ∀ k ∈ s, 0 ≤ a k) (hb : ∀ k ∈ s, 0 ≤ b k) (hab : ∀ k ∈ s, 0 < a k → 0 < b k) :
    (∑ k ∈ s, a k) * log ((∑ k ∈ s, a k) / ∑ k ∈ s, b k) ≤ ∑ k ∈ s, a k * log (a k / b k) := by
  rcases (Finset.sum_nonneg ha).eq_or_lt with h | h
  · rw [← h, zero_mul]
    refine (Finset.sum_eq_zero fun k hk => ?_).ge
    rw [(Finset.sum_eq_zero_iff_of_nonneg ha).mp h.symm k hk, zero_mul]
  obtain ⟨k, hk, hk₀⟩ := Finset.exists_lt_of_sum_lt (s := s) (f := fun _ => (0 : ℝ)) (by simpa)
  have hB := Finset.sum_pos' hb ⟨k, hk, hab k hk hk₀⟩
  have := Finset.sum_le_sum fun k hk =>
    mul_log_add_sub_le_mul_log_div (ha k hk) (hb k hk) (hab k hk) (div_pos h hB)
  rwa [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    div_mul_cancel₀ _ hB.ne', add_sub_cancel_right] at this

variable {ι : Type*} [Fintype ι]

/-- The relative entropy, or Kullback–Leibler divergence, of `p` with respect to `x`. It has its
usual meaning only if `x` gives weight to every outcome of `p`. -/
@[expose] noncomputable def relEntropy (p x : StdSimplex ℝ ι) : ℝ :=
  ∑ i, p.weights i * log (p.weights i / x.weights i)

variable {p x : StdSimplex ℝ ι}

@[simp]
theorem relEntropy_self (p : StdSimplex ℝ ι) : relEntropy p p = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : p.weights i = 0
  · rw [hi, zero_mul]
  · rw [div_self hi, log_one, mul_zero]

/-- The relative entropy is at least the squared Hellinger distance. -/
theorem sum_sq_sqrt_sub_sqrt_le_relEntropy (h : ∀ i, 0 < p.weights i → 0 < x.weights i) :
    ∑ i, (√(p.weights i) - √(x.weights i)) ^ 2 ≤ relEntropy p x := by
  have key (i : ι) : 2 * p.weights i - 2 * (√(p.weights i) * √(x.weights i)) ≤
      p.weights i * log (p.weights i / x.weights i) := by
    rcases (p.weights_nonneg i).eq_or_lt with hi | hi
    · rw [← hi]
      simp
    · have ha := sqrt_pos.mpr hi
      have hb := sqrt_pos.mpr (h i hi)
      have hlog : 1 - √(x.weights i) / √(p.weights i) ≤ log (√(p.weights i) / √(x.weights i)) := by
        rw [← inv_div (√(x.weights i)), log_inv]
        linarith [log_le_sub_one_of_pos (div_pos hb ha)]
      have hsq : log (p.weights i / x.weights i) = 2 * log (√(p.weights i) / √(x.weights i)) := by
        rw [← sqrt_div hi.le, log_sqrt (div_pos hi (h i hi)).le]
        ring
      have h₁ := mul_le_mul_of_nonneg_left hlog (mul_pos two_pos hi).le
      have h₂ : 2 * p.weights i * (1 - √(x.weights i) / √(p.weights i)) =
          2 * p.weights i - 2 * (√(p.weights i) * √(x.weights i)) := by
        have h₃ : p.weights i = √(p.weights i) * √(p.weights i) := (mul_self_sqrt hi.le).symm
        have h₄ : p.weights i * (√(x.weights i) / √(p.weights i)) =
            √(p.weights i) * √(x.weights i) := by
          nth_rw 1 [h₃]
          field_simp
        linarith
      rw [hsq]
      linarith
  have hsum : ∑ i, (√(p.weights i) - √(x.weights i)) ^ 2 =
      ∑ i, (2 * p.weights i - 2 * (√(p.weights i) * √(x.weights i))) := by
    have h₁ : ∑ i, (√(p.weights i) - √(x.weights i)) ^ 2 -
        ∑ i, (2 * p.weights i - 2 * (√(p.weights i) * √(x.weights i))) =
          ∑ i, x.weights i - ∑ i, p.weights i := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination sq_sqrt (p.weights_nonneg i) + sq_sqrt (x.weights_nonneg i)
    rw [StdSimplex.total_of_fintype, StdSimplex.total_of_fintype, sub_self] at h₁
    exact sub_eq_zero.mp h₁
  rw [hsum]
  exact Finset.sum_le_sum fun i _ => key i

/-- The relative entropy is not negative. -/
theorem relEntropy_nonneg (h : ∀ i, 0 < p.weights i → 0 < x.weights i) : 0 ≤ relEntropy p x :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (sum_sq_sqrt_sub_sqrt_le_relEntropy h)

/-- The relative entropy is jointly convex.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 2.7.2. -/
theorem relEntropy_iConvexComb_le {κ : Type*} (r : StdSimplex ℝ κ) {p x : κ → StdSimplex ℝ ι}
    (h : ∀ k ∈ r.weights.support, ∀ i, 0 < (p k).weights i → 0 < (x k).weights i) :
    relEntropy (r.iConvexComb p) (r.iConvexComb x) ≤
      r.iConvexComb fun k => relEntropy (p k) (x k) := by
  simp only [relEntropy, weights_iConvexComb_apply]
  rw [iConvexComb_finsetSum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
  refine (sum_mul_log_sum_div_sum_le _
    (fun k _ => mul_nonneg (r.weights_nonneg k) ((p k).weights_nonneg i))
    (fun k _ => mul_nonneg (r.weights_nonneg k) ((x k).weights_nonneg i))
    fun k hk hpos => ?_).trans_eq (Finset.sum_congr rfl fun k hk => ?_)
  all_goals have hr := (r.weights_nonneg k).lt_of_ne' (Finsupp.mem_support_iff.mp hk)
  · exact mul_pos hr (h k hk i (pos_of_mul_pos_right hpos hr.le))
  · rw [mul_div_mul_left _ _ hr.ne', mul_assoc]

/-- If the relative entropy is small, then all weights are close. -/
theorem sq_weights_sub_le_relEntropy (h : ∀ i, 0 < p.weights i → 0 < x.weights i) (i : ι) :
    (p.weights i - x.weights i) ^ 2 ≤ 4 * relEntropy p x := by
  have h₁ : (√(p.weights i) - √(x.weights i)) ^ 2 ≤ relEntropy p x :=
    (Finset.single_le_sum (f := fun i => (√(p.weights i) - √(x.weights i)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (sum_sq_sqrt_sub_sqrt_le_relEntropy h)
  have hp : √(p.weights i) ≤ 1 := sqrt_le_one.mpr (p.weights_apply_le_one i)
  have hx : √(x.weights i) ≤ 1 := sqrt_le_one.mpr (x.weights_apply_le_one i)
  have h₂ : (√(p.weights i) + √(x.weights i)) ^ 2 ≤ 4 := by
    nlinarith [sqrt_nonneg (p.weights i), sqrt_nonneg (x.weights i)]
  calc (p.weights i - x.weights i) ^ 2
      = (√(p.weights i) + √(x.weights i)) ^ 2 * (√(p.weights i) - √(x.weights i)) ^ 2 := by
        rw [← mul_pow, ← sq_sub_sq, sq_sqrt (p.weights_nonneg i), sq_sqrt (x.weights_nonneg i)]
    _ ≤ 4 * relEntropy p x := mul_le_mul h₂ h₁ (sq_nonneg _) (by norm_num)

/-- The relative entropy is continuous in its second argument, at every distribution that gives
weight to every outcome of `p`. -/
theorem continuousAt_relEntropy (h : ∀ i, 0 < p.weights i → 0 < x.weights i) :
    ContinuousAt (relEntropy p) x := by
  refine tendsto_finsetSum _ fun i _ => ?_
  rcases (p.weights_nonneg i).eq_or_lt with hi | hi
  · simp only [← hi, zero_mul]
    exact tendsto_const_nhds
  · refine tendsto_const_nhds.mul (Filter.Tendsto.log ?_ (div_pos hi (h i hi)).ne')
    exact tendsto_const_nhds.div (StdSimplex.continuous_weights_apply ℝ i).continuousAt
      (h i hi).ne'

/-- The relative entropy of product laws is the sum of the relative entropies of the coordinates. -/
theorem relEntropy_independentProduct {κ : Type*} [Fintype κ] [DecidableEq κ] {Y : κ → Type*}
    [∀ i, Fintype (Y i)] {p v : ∀ i, StdSimplex ℝ (Y i)}
    (h : ∀ i y, 0 < (p i).weights y → 0 < (v i).weights y) :
    relEntropy (independentProduct p) (independentProduct v) =
      ∑ i, relEntropy (p i) (v i) := by
  rw [relEntropy, ← iConvexComb_eq_univ_sum (independentProduct p) fun y =>
    log ((independentProduct p).weights y / (independentProduct v).weights y)]
  have hE (i : κ) : relEntropy (p i) (v i) = (independentProduct p).iConvexComb fun y =>
      log ((p i).weights (y i) / (v i).weights (y i)) :=
    ((iConvexComb_independentProduct_apply p i fun y =>
      log ((p i).weights y / (v i).weights y)).trans (iConvexComb_eq_univ_sum (p i) _)).symm
  simp only [hE]
  rw [← iConvexComb_finsetSum]
  refine iConvexComb_congr fun y hy => ?_
  rw [independentProduct_weights] at hy
  have hy (i : κ) : 0 < (p i).weights (y i) :=
    ((p i).weights_nonneg _).lt_of_ne' (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i))
  rw [independentProduct_weights, independentProduct_weights, ← Finset.prod_div_distrib,
    log_prod fun i _ => (div_pos (hy i) (h i _ (hy i))).ne']

/-- Compare a law on a product with independent draws from the laws `v i`. The relative entropies of
the coordinates add up to at most the relative entropy of the whole law. -/
theorem sum_relEntropy_map_le_relEntropy {κ : Type*} [Fintype κ] [DecidableEq κ] {Y : κ → Type*}
    [∀ i, Fintype (Y i)] (p : StdSimplex ℝ (∀ i, Y i)) {v : ∀ i, StdSimplex ℝ (Y i)}
    (h : ∀ y, 0 < p.weights y → ∀ i, 0 < (v i).weights (y i)) :
    ∑ i, relEntropy (p.map fun y => y i) (v i) ≤ relEntropy p (independentProduct v) := by
  let m (i : κ) : StdSimplex ℝ (Y i) := p.map fun y => y i
  have hm (y : ∀ i, Y i) (hy : 0 < p.weights y) (i : κ) : 0 < (m i).weights (y i) := by
    have hsum : (m i).weights (y i) =
        p.iConvexComb fun z => (StdSimplex.single (R := ℝ) (z i)).weights (y i) := by
      rw [← iConvexComb_weights_single]
      exact iConvexComb_map _ _ _
    rw [hsum, iConvexComb_eq_univ_sum]
    exact Finset.sum_pos' (fun z _ => mul_nonneg (p.weights_nonneg z) (StdSimplex.weights_nonneg _))
      ⟨y, Finset.mem_univ y, by simpa using hy⟩
  have hprod (w : ∀ i, StdSimplex ℝ (Y i)) (y : ∀ i, Y i) (hw : ∀ i, 0 < (w i).weights (y i)) :
      0 < (independentProduct w).weights y := by
    rw [independentProduct_weights]
    exact Finset.prod_pos fun i _ => hw i
  have hE (i : κ) : relEntropy (m i) (v i) = p.iConvexComb fun y =>
      log ((m i).weights (y i) / (v i).weights (y i)) := by
    rw [relEntropy, ← iConvexComb_eq_univ_sum (m i) fun y =>
      log ((m i).weights y / (v i).weights y)]
    exact iConvexComb_map _ _ _
  have h₀ := relEntropy_nonneg (p := p) (x := independentProduct m) fun y hy =>
    hprod m y (hm y hy)
  rw [relEntropy, ← iConvexComb_eq_univ_sum p fun y =>
    log (p.weights y / (independentProduct m).weights y)] at h₀
  change ∑ i, relEntropy (m i) (v i) ≤ _
  rw [relEntropy, ← iConvexComb_eq_univ_sum p fun y =>
    log (p.weights y / (independentProduct v).weights y)]
  simp only [hE]
  rw [← iConvexComb_finsetSum, ← sub_nonneg, ← iConvexComb_sub]
  refine h₀.trans_eq (iConvexComb_congr fun y hy => ?_)
  have hy : 0 < p.weights y := (p.weights_nonneg y).lt_of_ne' hy
  rw [log_div hy.ne' (hprod m y (hm y hy)).ne', log_div hy.ne' (hprod v y (h y hy)).ne',
    independentProduct_weights, independentProduct_weights,
    log_prod fun i _ => (hm y hy i).ne', log_prod fun i _ => (h y hy i).ne',
    Finset.sum_congr rfl fun i _ => log_div (hm y hy i).ne' (h y hy i).ne',
    Finset.sum_sub_distrib]
  ring

end

end GameTheoryLib.MathlibExtras
