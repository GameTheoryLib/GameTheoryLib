module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The projection of a sphere on a line

Archimedes found that the area of a zone of a sphere only depends on its height. In terms of
probability, a random direction in three dimensions has a uniform coordinate in each fixed
direction. Here the random direction is `v / ‖v‖` for a uniform point `v` of the unit ball. The
statement compares volumes, so no measure on the sphere is needed.

The space is `ℝ × ℂ` with the Euclidean norm. A linear isometry moves each unit vector to the first
axis, and the volume of a cone around this axis is an integral over discs.
-/

namespace GameTheoryLib.MathlibExtras

public section

open MeasureTheory Metric Set WithLp
open scoped RealInnerProductSpace

/-- Three-dimensional Euclidean space, as the product of a line and a plane. -/
abbrev Space3 := WithLp 2 (ℝ × ℂ)

private theorem volume_section {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (h : ℝ) :
    volume {w : ℂ | h ^ 2 + ‖w‖ ^ 2 < 1 ∧ s * √(h ^ 2 + ‖w‖ ^ 2) ≤ h} =
      ENNReal.ofReal ((Icc 0 1).indicator
        (fun h => Real.pi * min (1 - h ^ 2) (h ^ 2 * ((1 - s ^ 2) / s ^ 2))) h) := by
  by_cases hh : h ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hh]
    set m := min (1 - h ^ 2) (h ^ 2 * ((1 - s ^ 2) / s ^ 2)) with hm
    have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
    have hm₀ : 0 ≤ m := le_min (by nlinarith [hh.1, hh.2]) (by positivity)
    have hr : √m ^ 2 = m := Real.sq_sqrt hm₀
    have hiff (w : ℂ) : s * √(h ^ 2 + ‖w‖ ^ 2) ≤ h ↔ ‖w‖ ^ 2 ≤ h ^ 2 * ((1 - s ^ 2) / s ^ 2) := by
      rw [← abs_of_nonneg (show 0 ≤ s * √(h ^ 2 + ‖w‖ ^ 2) by positivity),
        ← abs_of_nonneg hh.1, ← sq_le_sq, abs_of_nonneg hh.1, mul_pow,
        Real.sq_sqrt (by positivity), mul_div_assoc', le_div_iff₀ (by positivity)]
      constructor <;> intro h' <;> linarith
    have hball : ENNReal.ofReal (Real.pi * m) = ENNReal.ofReal √m ^ 2 * NNReal.pi := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), hr, mul_comm, ENNReal.ofReal_mul hm₀,
        ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    refine le_antisymm ?_ ?_
    · rw [hball, ← Complex.volume_closedBall 0 √m]
      refine measure_mono fun w (hw : _ < _ ∧ _ ≤ _) => mem_closedBall_zero_iff.mpr ?_
      refine Real.le_sqrt_of_sq_le (le_min ?_ ((hiff w).mp hw.2))
      linarith [hw.1]
    · rw [hball, ← Complex.volume_ball 0 √m]
      refine measure_mono fun w hw => ?_
      have hw : ‖w‖ ^ 2 < m := by
        rw [← hr]
        exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp hw) (norm_nonneg _) two_ne_zero
      exact ⟨by linarith [hw.trans_le (min_le_left _ _)],
        (hiff w).mpr (hw.le.trans (min_le_right _ _))⟩
  · rw [indicator_of_notMem hh, ENNReal.ofReal_zero]
    have hempty : {w : ℂ | h ^ 2 + ‖w‖ ^ 2 < 1 ∧ s * √(h ^ 2 + ‖w‖ ^ 2) ≤ h} = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => hh ⟨le_trans (by positivity) hw.2, ?_⟩
      nlinarith [hw.1, sq_nonneg ‖w‖]
    rw [hempty, measure_empty]

private theorem integral_section {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    ∫ h, (Icc 0 1).indicator
      (fun h => Real.pi * min (1 - h ^ 2) (h ^ 2 * ((1 - s ^ 2) / s ^ 2))) h =
      2 * Real.pi / 3 * (1 - s) := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
  have hc : Continuous fun h : ℝ => min (1 - h ^ 2) (h ^ 2 * ((1 - s ^ 2) / s ^ 2)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s 1)]
  have h₁ : ∫ h in (0)..s, min (1 - h ^ 2) (h ^ 2 * ((1 - s ^ 2) / s ^ 2)) =
      ∫ h in (0)..s, h ^ 2 * ((1 - s ^ 2) / s ^ 2) := by
    refine intervalIntegral.integral_congr fun h hh => min_eq_right ?_
    rw [uIcc_of_le hs.le] at hh
    have : h ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hh.1 hh.2 2
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h₂ : ∫ h in s..1, min (1 - h ^ 2) (h ^ 2 * ((1 - s ^ 2) / s ^ 2)) =
      ∫ h in s..1, (1 - h ^ 2) := by
    refine intervalIntegral.integral_congr fun h hh => min_eq_left ?_
    rw [uIcc_of_le hs₁] at hh
    have : s ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hs.le hh.1 2
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  rw [h₁, h₂, intervalIntegral.integral_mul_const, integral_pow, intervalIntegral.integral_sub
    (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  field_simp
  ring

/-- The part of the unit ball whose direction has the product at least `s` with `e`. -/
private def cap (e : Space3) (s : ℝ) : Set Space3 := {v | ‖v‖ < 1 ∧ s * ‖v‖ ≤ ⟪e, v⟫}

private theorem measurableSet_cap (e : Space3) (s : ℝ) : MeasurableSet (cap e s) :=
  (measurableSet_lt measurable_norm measurable_const).inter
    (measurableSet_le (measurable_norm.const_mul s)
      (continuous_const.inner continuous_id).measurable)

private theorem volume_cap_axis {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    volume.real (cap (toLp 2 (1, 0)) s) = 2 * Real.pi / 3 * (1 - s) := by
  have hnorm (p : ℝ × ℂ) : ‖(toLp 2 p : Space3)‖ = √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hpre : toLp 2 ⁻¹' cap (toLp 2 (1, 0)) s =
      {p : ℝ × ℂ | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ s * √(p.1 ^ 2 + ‖p.2‖ ^ 2) ≤ p.1} := by
    ext p
    simp only [cap, mem_preimage, mem_ofPred_eq, hnorm, WithLp.prod_inner_apply]
    rw [Real.sqrt_lt' one_pos]
    simp
  have hmeas := (WithLp.volume_preserving_toLp ℝ ℂ).measurable (measurableSet_cap (toLp 2 (1, 0)) s)
  have hF : 0 ≤ (Icc (0 : ℝ) 1).indicator
      (fun h => Real.pi * min (1 - h ^ 2) (h ^ 2 * ((1 - s ^ 2) / s ^ 2))) := by
    refine indicator_nonneg fun h hh => mul_nonneg Real.pi_pos.le (le_min ?_ ?_)
    · nlinarith [hh.1, hh.2]
    · have : 0 ≤ 1 - s ^ 2 := by nlinarith
      positivity
  have hint : Integrable ((Icc (0 : ℝ) 1).indicator
      (fun h => Real.pi * min (1 - h ^ 2) (h ^ 2 * ((1 - s ^ 2) / s ^ 2)))) :=
    (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
  rw [measureReal_def, ← (WithLp.volume_preserving_toLp ℝ ℂ).measure_preimage
    (measurableSet_cap _ s).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hmeas,
    hpre]
  have hsec (h : ℝ) : volume (Prod.mk h ⁻¹'
      {p : ℝ × ℂ | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ s * √(p.1 ^ 2 + ‖p.2‖ ^ 2) ≤ p.1}) = _ :=
    volume_section hs hs₁ h
  simp only [hsec]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hF), integral_section hs hs₁,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hs₁))]

private theorem volume_cap {e : Space3} (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    volume.real (cap e s) = 2 * Real.pi / 3 * (1 - s) := by
  have hnorm : ‖e‖ = ‖(toLp 2 (1, 0) : Space3)‖ := by
    rw [he, ← Real.sqrt_sq (norm_nonneg (toLp 2 (1, 0) : Space3)), WithLp.prod_norm_sq_eq_of_L2]
    simp
  let φ := Submodule.reflection (Submodule.span ℝ {e - toLp 2 (1, 0)})ᗮ
  have hφ : φ e = toLp 2 (1, 0) := Submodule.reflection_sub hnorm
  have hpre : φ ⁻¹' cap (toLp 2 (1, 0)) s = cap e s := by
    ext v
    simp only [cap, mem_preimage, mem_ofPred_eq, LinearIsometryEquiv.norm_map, ← hφ,
      LinearIsometryEquiv.inner_map_map]
  rw [← hpre, measureReal_def, φ.measurePreserving.measure_preimage
    (measurableSet_cap _ s).nullMeasurableSet, ← measureReal_def, volume_cap_axis hs hs₁]

private theorem volume_unitBall : volume.real (ball (0 : Space3) 1) = 4 * Real.pi / 3 := by
  have hdim : Module.finrank ℝ Space3 = 2 * 1 + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq, Module.finrank_prod, Module.finrank_self,
      Complex.finrank_real_complex]
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd hdim, hdim]
  simp only [ENNReal.ofReal_one, mul_one, Nat.reduceAdd, one_pow, pow_one, Nat.doubleFactorial,
    Nat.cast_ofNat, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **The projection of a sphere on a line is uniform.** Among the points `v` of the unit ball, the
part with `⟪e, v⟫ ≤ t ‖v‖` has the share `(1 + t) / 2` of the volume, for each unit vector `e` and
each `t` between minus one and one. -/
theorem volume_ball_inter_inner_le {e : Space3} (he : ‖e‖ = 1) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    volume.real (ball 0 1 ∩ {v : Space3 | ⟪e, v⟫ ≤ t * ‖v‖}) =
      (1 + t) / 2 * volume.real (ball (0 : Space3) 1) := by
  have hball : MeasurableSet (ball (0 : Space3) 1) := measurableSet_ball
  have hfin : volume (ball (0 : Space3) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [volume_unitBall]
  -- Below zero, this is the cap around `-e`.
  have hneg {t : ℝ} (h₁ : -1 ≤ t) (h₀ : t < 0) :
      volume.real (ball 0 1 ∩ {v : Space3 | ⟪e, v⟫ ≤ t * ‖v‖}) = 2 * Real.pi / 3 * (1 + t) := by
    have : ball 0 1 ∩ {v : Space3 | ⟪e, v⟫ ≤ t * ‖v‖} = cap (-e) (-t) := by
      ext v
      simp only [cap, mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq, inner_neg_left]
      exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
    rw [this, volume_cap (by rwa [norm_neg]) (by linarith) (by linarith), sub_neg_eq_add]
  -- Above zero, the strict inequality gives the complement of the cap around `e`.
  have hpos {t : ℝ} (h₀ : 0 < t) (h₁ : t ≤ 1) :
      volume.real (ball 0 1 \ cap e t) = 2 * Real.pi / 3 * (1 + t) := by
    have hsub : cap e t ⊆ ball 0 1 := fun v (hv : _ < _ ∧ _) => mem_ball_zero_iff.mpr hv.1
    rw [measureReal_sdiff hsub (measurableSet_cap e t) hfin,
      volume_unitBall,
      volume_cap he h₀ h₁]
    ring
  have hmono {A B : Set Space3} (hAB : A ⊆ B) (hB : B ⊆ ball 0 1) :
      volume.real A ≤ volume.real B :=
    measureReal_mono hAB (measure_ne_top_of_subset hB hfin)
  have hgoal : (1 + t) / 2 * (4 * Real.pi / 3) = 2 * Real.pi / 3 * (1 + t) := by ring
  rw [hgoal]
  have hpi := Real.pi_pos
  rcases lt_or_ge t 0 with h₀ | h₀
  · exact hneg ht.1 h₀
  refine le_antisymm ?_ ?_
  · rcases ht.2.eq_or_lt with rfl | h₁
    · refine (hmono inter_subset_left subset_rfl).trans_eq ?_
      rw [volume_unitBall]
      ring
    · have hle (t' : ℝ) (h : t < t') (h' : t' ≤ 1) :
          volume.real (ball 0 1 ∩ {v : Space3 | ⟪e, v⟫ ≤ t * ‖v‖}) ≤
            2 * Real.pi / 3 * (1 + t') := by
        have h0 : volume.real ({0} : Set Space3) = 0 := by
          rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
        rw [← hpos (h₀.trans_lt h) h']
        have hsub : ball 0 1 ∩ {v : Space3 | ⟪e, v⟫ ≤ t * ‖v‖} ⊆ (ball 0 1 \ cap e t') ∪ {0} := by
          rintro v ⟨hv, hv'⟩
          by_cases hv₀ : v = 0
          · exact .inr hv₀
          · refine .inl ⟨hv, fun hc => ?_⟩
            have := mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hv₀)
            exact absurd (hc.2.trans hv') (not_le.mpr this)
        refine (measureReal_mono hsub (measure_union_ne_top (measure_ne_top_of_subset sdiff_subset
          hfin) (by simp))).trans ((measureReal_union_le _ _).trans_eq ?_)
        rw [h0, add_zero]
      by_contra! hlt
      set F := volume.real (ball 0 1 ∩ {v : Space3 | ⟪e, v⟫ ≤ t * ‖v‖})
      -- Choose `t'` so close to `t` that the bound fails.
      have hδ : 0 < (F - 2 * Real.pi / 3 * (1 + t)) / Real.pi := div_pos (sub_pos.mpr hlt) hpi
      have h := hle (min 1 (t + (F - 2 * Real.pi / 3 * (1 + t)) / Real.pi))
        (lt_min h₁ (by linarith)) (min_le_left _ _)
      have h' : 2 * Real.pi / 3 * (1 + min 1 (t + (F - 2 * Real.pi / 3 * (1 + t)) / Real.pi)) ≤
          2 * Real.pi / 3 * (1 + (t + (F - 2 * Real.pi / 3 * (1 + t)) / Real.pi)) := by
        gcongr
        exact min_le_right _ _
      have h'' : 2 * Real.pi / 3 * (1 + (t + (F - 2 * Real.pi / 3 * (1 + t)) / Real.pi)) =
          2 * Real.pi / 3 * (1 + t) + 2 / 3 * (F - 2 * Real.pi / 3 * (1 + t)) := by
        field_simp
        ring
      linarith
  · rcases h₀.eq_or_lt with rfl | h₀
    · have hle (t' : ℝ) (h : t' < 0) (h' : -1 ≤ t') : 2 * Real.pi / 3 * (1 + t') ≤
          volume.real (ball 0 1 ∩ {v : Space3 | ⟪e, v⟫ ≤ 0 * ‖v‖}) := by
        rw [← hneg h' h]
        refine hmono (inter_subset_inter_right _ fun v hv => ?_) inter_subset_left
        exact hv.trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))
      by_contra! hlt
      set F := volume.real (ball 0 1 ∩ {v : Space3 | ⟪e, v⟫ ≤ 0 * ‖v‖})
      have hF : 0 ≤ F := measureReal_nonneg
      have h := hle (-((2 * Real.pi / 3 * (1 + 0) - F) / (2 * Real.pi)))
        (neg_neg_of_pos (div_pos (sub_pos.mpr hlt) (by positivity)))
        (neg_le_neg ((div_le_one (by positivity)).mpr (by linarith)))
      have h' : 2 * Real.pi / 3 * (1 + -((2 * Real.pi / 3 * (1 + 0) - F) / (2 * Real.pi))) =
          2 * Real.pi / 3 * (1 + 0) - 1 / 3 * (2 * Real.pi / 3 * (1 + 0) - F) := by
        field_simp
        ring
      linarith
    · rw [← hpos h₀ ht.2]
      refine hmono (fun v hv => ⟨hv.1, ?_⟩) inter_subset_left
      by_contra hc
      exact hv.2 ⟨mem_ball_zero_iff.mp hv.1, (not_le.mp hc).le⟩

end

end GameTheoryLib.MathlibExtras
