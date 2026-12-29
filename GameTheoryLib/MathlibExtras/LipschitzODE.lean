module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differential equations with a Lipschitz field on a whole interval

If a time-dependent vector field on a Banach space is Lipschitz in the state, with one constant for
all times of a compact interval, and continuous in time, then the differential equation has a
solution on the whole interval. The theorem of Picard and Lindelöf gives solutions on short
intervals, and their length does not depend on the starting point. So finitely many of them cover
the interval. The field does not have to be bounded, unlike in `GlobalSolution`.

Linear equations with continuous coefficients are a special case. Their solutions depend
continuously on the coefficients.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two solutions on adjacent intervals that agree at the common time form one solution. -/
private theorem exists_hasDerivWithinAt_glue {f : ℝ → E → E} {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    {y z : ℝ → E} (hy : ∀ t ∈ Icc a c, HasDerivWithinAt y (f t (y t)) (Icc a c) t)
    (hz : ∀ t ∈ Icc c d, HasDerivWithinAt z (f t (z t)) (Icc c d) t) (h : z c = y c) :
    ∃ w : ℝ → E, w a = y a ∧ ∀ t ∈ Icc a d, HasDerivWithinAt w (f t (w t)) (Icc a d) t := by
  let w (t : ℝ) : E := if t ≤ c then y t else z t
  have hwy {t : ℝ} (ht : t ∈ Icc a c) : w t = y t := ite_eq_left ht.2
  have hwz {t : ℝ} (ht : t ∈ Icc c d) : w t = z t := by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [w, h]
    · exact ite_eq_right hlt.not_ge
  refine ⟨w, hwy (left_mem_Icc.mpr hac), fun t _ => ?_⟩
  rw [← Icc_union_Icc_eq_Icc hac hcd]
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases ht : t ∈ Icc a c
    · rw [hwy ht]
      exact (hy t ht).congr (fun _ => hwy) (hwy ht)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  · by_cases ht : t ∈ Icc c d
    · rw [hwz ht]
      exact (hz t ht).congr (fun _ => hwz) (hwz ht)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])

variable [CompleteSpace E] {f : ℝ → E → E} {K : ℝ≥0} {a b : ℝ}

/-- A solution on a short interval. The bound on the length does not depend on the starting
point. -/
private theorem exists_hasDerivWithinAt_short (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, LipschitzWith K (f t)) (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hK : (b - a) * (2 * (K + 1)) ≤ 1) (x₀ : E) :
    ∃ y : ℝ → E, y a = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc x₀)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab))
  lift M to ℝ≥0 using hM₀
  have h : IsPicardLindelof f (tmin := a) (tmax := b) ⟨a, left_mem_Icc.mpr hab⟩ x₀ M 0
      (M + K * M) K :=
    { lipschitzOnWith := fun t ht => (hf t ht).lipschitzOnWith
      continuousOn := fun x _ => hc x
      norm_le := fun t ht x hx => by
        have h₁ := (hf t ht).dist_le_mul x x₀
        have h₂ : (K : ℝ) * dist x x₀ ≤ K * M := mul_le_mul_of_nonneg_left hx K.2
        rw [dist_eq_norm] at h₁
        have h₃ := norm_le_norm_add_norm_sub' (f t x) (f t x₀)
        push_cast
        linarith [hM t ht]
      mul_max_le := by
        have : 0 ≤ b - a := sub_nonneg.mpr hab
        simp only [sub_self, max_eq_left this, NNReal.coe_zero, sub_zero]
        push_cast
        have h := mul_le_mul_of_nonneg_left hK M.coe_nonneg
        have h' : (M + K * M) * (b - a) = M * ((b - a) * (2 * (K + 1))) / 2 := by ring
        rw [h']
        linarith [M.coe_nonneg] }
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- **Existence on a whole interval.** A field that is Lipschitz in the state, uniformly in time,
and continuous in time has a solution on the whole interval from every starting point. -/
theorem exists_forall_hasDerivWithinAt_Icc (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, LipschitzWith K (f t)) (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (x₀ : E) :
    ∃ y : ℝ → E, y a = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t := by
  have hd : (0 : ℝ) < 2 * (K + 1) := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) * (2 * (K + 1)))
  -- Induction on the number of short intervals.
  induction n generalizing b with
  | zero => exact exists_hasDerivWithinAt_short hab hf hc (hn.trans (by simp)) x₀
  | succ n ih =>
    let c := max a (b - 1 / (2 * (K + 1)))
    have hac : a ≤ c := le_max_left _ _
    have hcb : c ≤ b := max_le hab (sub_le_self _ (by positivity))
    have hn' : (c - a) * (2 * (K + 1)) ≤ n := by
      rcases max_cases a (b - 1 / (2 * ((K : ℝ) + 1))) with h | h
      · simp only [c, h.1, sub_self, zero_mul, Nat.cast_nonneg]
      · push_cast at hn
        have : (b - 1 / (2 * ((K : ℝ) + 1)) - a) * (2 * (K + 1)) =
            (b - a) * (2 * (K + 1)) - 1 := by
          field_simp
          ring
        simp only [c, h.1, this]
        linarith
    obtain ⟨y, hy₀, hy⟩ := ih hac (fun t ht => hf t ⟨ht.1, ht.2.trans hcb⟩)
      (fun x => (hc x).mono (Icc_subset_Icc_right hcb)) hn'
    have hs : (b - c) * (2 * (K + 1)) ≤ 1 := by
      have : b - c ≤ 1 / (2 * (K + 1)) := by linarith [le_max_right a (b - 1 / (2 * ((K : ℝ) + 1)))]
      exact (le_div_iff₀ hd).mp this
    obtain ⟨z, hz₀, hz⟩ := exists_hasDerivWithinAt_short hcb
      (fun t ht => hf t ⟨hac.trans ht.1, ht.2⟩) (fun x => (hc x).mono (Icc_subset_Icc_left hac)) hs
      (y c)
    obtain ⟨w, hw₀, hw⟩ := exists_hasDerivWithinAt_glue hac hcb hy hz hz₀
    exact ⟨w, hw₀.trans hy₀, hw⟩

/-- A linear equation with continuous coefficients has a solution on the whole interval. -/
theorem exists_forall_hasDerivWithinAt_clm {L : ℝ → E →L[ℝ] E} (hab : a ≤ b)
    (hL : ContinuousOn L (Icc a b)) (x₀ : E) :
    ∃ y : ℝ → E, y a = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt y (L t (y t)) (Icc a b) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  lift M to ℝ≥0 using (norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab))
  exact exists_forall_hasDerivWithinAt_Icc (K := M) hab
    (fun t ht => (L t).lipschitzWith.weaken (hM t ht)) (fun x => hL.clm_apply continuousOn_const) x₀

omit [CompleteSpace E] in
/-- A small change of the coefficients changes the solution of a linear equation by a small amount,
uniformly on the interval. -/
theorem exists_forall_dist_le_abs_mul {L N : ℝ → E →L[ℝ] E} (hL : ContinuousOn L (Icc a b))
    (hN : ContinuousOn N (Icc a b)) (x₀ : E) :
    ∃ C : ℝ, ∀ ε : ℝ, |ε| ≤ 1 → ∀ y z : ℝ → E, y a = x₀ → z a = x₀ →
      (∀ t ∈ Icc a b, HasDerivWithinAt y (L t (y t)) (Icc a b) t) →
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((L t + ε • N t) (z t)) (Icc a b) t) →
        ∀ t ∈ Icc a b, dist (z t) (y t) ≤ |ε| * C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hN
  let K : ℝ≥0 := ⟨max M 1, zero_le_one.trans (le_max_right _ _)⟩
  let k : ℝ := max M' 0
  have hk : 0 ≤ k := le_max_right _ _
  have hK : (0 : ℝ) < K := zero_lt_one.trans_le (le_max_right _ _)
  have hMK : ∀ t ∈ Icc a b, ‖L t‖ ≤ K := fun t ht => (hM t ht).trans (le_max_left _ _)
  have hMk : ∀ t ∈ Icc a b, ‖N t‖ ≤ k := fun t ht => (hM' t ht).trans (le_max_left _ _)
  let R : ℝ := ‖x₀‖ * Real.exp ((K + k) * (b - a))
  have hR : 0 ≤ R := by positivity
  refine ⟨k * R / K * (Real.exp (K * (b - a)) - 1), fun ε hε y z hy₀ hz₀ hy hz t ht => ?_⟩
  have hright {w : ℝ → E} {w' : ℝ → E}
      (h : ∀ t ∈ Icc a b, HasDerivWithinAt w (w' t) (Icc a b) t) :
      ∀ t ∈ Ico a b, HasDerivWithinAt w (w' t) (Ici t) t := fun t ht =>
    (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)) fun _ hs => ⟨ht.1.trans hs.1, hs.2.le⟩)
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hεN (t : ℝ) (ht : t ∈ Icc a b) (x : E) : ‖ε • N t x‖ ≤ |ε| * (k * ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((N t).le_of_opNorm_le (hMk t ht) x) (abs_nonneg ε)
  -- The perturbed solutions have a common bound.
  have hzR : ∀ t ∈ Icc a b, ‖z t‖ ≤ R := fun t ht => by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖x₀‖) (K := K + k) (ε := 0) hzc
      (hright hz) (by rw [hz₀]) (fun t ht => by
        have ht := Ico_subset_Icc_self ht
        have h₁ := (L t).le_of_opNorm_le (hMK t ht) (z t)
        have h₂ := (hεN t ht (z t)).trans
          (mul_le_of_le_one_left (mul_nonneg hk (norm_nonneg _)) hε)
        simp only [add_apply, smul_apply, add_zero, add_mul]
        exact (norm_add_le _ _).trans (add_le_add h₁ h₂)) t ht
    rw [gronwallBound_ε0] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
  have h := dist_le_of_approx_trajectories_ODE (v := fun t x => L (max a (min b t)) x) (K := K)
    (δ := 0) (εf := |ε| * (k * R)) (εg := 0) (f' := fun t => (L t + ε • N t) (z t))
    (g' := fun t => L t (y t)) (fun t => (L _).lipschitzWith.weaken (hMK _ ⟨le_max_left _ _,
      max_le (ht.1.trans ht.2) (min_le_left _ _)⟩))
    hzc (hright hz) (fun t ht => by
      have ht := Ico_subset_Icc_self ht
      rw [min_eq_right ht.2, max_eq_right ht.1, dist_eq_norm]
      simp only [add_apply, smul_apply, add_sub_cancel_left]
      exact (hεN t ht _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hzR t ht) hk) (abs_nonneg ε)))
    hyc (hright hy) (fun t ht => by
      have ht := Ico_subset_Icc_self ht
      rw [min_eq_right ht.2, max_eq_right ht.1, dist_self]) (by rw [hy₀, hz₀, dist_self]) t ht
  rw [add_zero, gronwallBound_of_K_ne_0 hK.ne'] at h
  simp only [zero_mul, zero_add] at h
  refine h.trans ?_
  rw [mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (abs_nonneg ε)
  exact sub_le_sub_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK.le)) 1

end

end GameTheoryLib.MathlibExtras
