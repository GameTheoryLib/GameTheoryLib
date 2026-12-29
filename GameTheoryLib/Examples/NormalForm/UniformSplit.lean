module

public import GameTheoryLib.NormalForm.ZeroSum.ContinuousBlotto

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Example: a uniform split of the budget is not optimal

Each player splits one unit among three battlefields of the same value. Suppose that the first
player chooses all splits with the same probability density. Then a battlefield gets less than one
third with the probability `5 / 9`. So the even split `(1/3, 1/3, 1/3)` wins more than half of the
battlefields on average, and the uniform law on all splits is not optimal.

An optimal strategy needs uniform shares on each battlefield. Such a strategy exists, and it loses
nothing on average.

Theorem 1.3.4 of the thesis of Hazzami (2026) states that the uniform law on all splits is optimal.
This example is a counterexample.
-/

namespace GameTheoryLib.Examples.UniformSplit

@[expose] public section

open MeasureTheory Set ZeroSumGame.ContinuousBlotto

/-- The shares of the first two battlefields if they use at most `s`. -/
def triangle (s : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ s}

/-- The split of one unit that belongs to a point of the triangle. -/
def split (p : triangle 1) : Split (Fin 3) 1 :=
  ⟨![p.1.1, p.1.2, 1 - p.1.1 - p.1.2], by
    obtain ⟨p, h₁, h₂, h₃⟩ := p
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]⟩
    fin_cases i
    exacts [h₁, h₂, by simp; linarith]⟩

/-- The uniform law on all splits of one unit among three battlefields. The triangle has the area
one half, so the density is two. -/
noncomputable def uniformLaw : Measure (Split (Fin 3) 1) :=
  ((2 : ENNReal) • (volume : Measure (ℝ × ℝ)).comap Subtype.val).map split

/-- The even split of one unit. -/
noncomputable def evenSplit : Split (Fin 3) 1 := ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩

private theorem measurableSet_triangle (s : ℝ) : MeasurableSet (triangle s) :=
  ((measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)))

private theorem volume_triangle {s : ℝ} (hs : 0 ≤ s) :
    volume (triangle s) = ENNReal.ofReal (s ^ 2 / 2) := by
  have hslice (x : ℝ) : volume (Prod.mk x ⁻¹' triangle s) =
      (Icc 0 s).indicator (fun x => ENNReal.ofReal (s - x)) x := by
    by_cases hx : x ∈ Icc 0 s
    · have : Prod.mk x ⁻¹' triangle s = Icc 0 (s - x) := by
        ext y
        simp only [triangle, mem_preimage, mem_ofPred_eq, mem_Icc]
        exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩
      rw [this, indicator_of_mem hx, Real.volume_Icc, sub_zero]
    · have : Prod.mk x ⁻¹' triangle s = ∅ := by
        ext y
        simp only [triangle, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩
      rw [this, indicator_of_notMem hx, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_triangle s)]
  simp only [hslice]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  · congr 1
    have hid : IntervalIntegrable (fun x : ℝ => x) volume 0 s :=
      continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  · exact (by fun_prop : Continuous fun x => s - x).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sub_nonneg.mpr hx.2

private theorem measurable_split : Measurable split := by
  refine Measurable.subtype_mk (Measurable.of_eval fun i => ?_)
  have h₁ : Measurable fun p : triangle 1 => p.1.1 := measurable_fst.comp measurable_subtype_coe
  have h₂ : Measurable fun p : triangle 1 => p.1.2 := measurable_snd.comp measurable_subtype_coe
  fin_cases i
  exacts [h₁, h₂, (measurable_const.sub h₁).sub h₂]

private theorem uniformLaw_apply {A : Set (Split (Fin 3) 1)} (hA : MeasurableSet A)
    {B : Set (ℝ × ℝ)} (hB : ∀ p (hp : p ∈ triangle 1), split ⟨p, hp⟩ ∈ A ↔ p ∈ B) :
    uniformLaw A = 2 * volume (triangle 1 ∩ B) := by
  have h : split ⁻¹' A = Subtype.val ⁻¹' B := by
    ext p
    exact hB p.1 p.2
  rw [uniformLaw, Measure.map_apply measurable_split hA, h, smul_apply,
    comap_subtype_coe_apply (measurableSet_triangle 1), Subtype.image_preimage_coe, smul_eq_mul]

instance : IsProbabilityMeasure uniformLaw := ⟨by
  rw [uniformLaw_apply MeasurableSet.univ (B := univ) (by simp), inter_univ,
    volume_triangle zero_le_one, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num⟩

private theorem volume_shift (c : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    volume {p : ℝ × ℝ | c + p ∈ triangle s} = ENNReal.ofReal (s ^ 2 / 2) := by
  rw [← volume_triangle hs, Measure.volume_eq_prod]
  exact measure_preimage_add _ c (triangle s)

private theorem uniformLaw_eq {A : Set (Split (Fin 3) 1)} (hA : MeasurableSet A) (c : ℝ × ℝ)
    (h : ∀ p, c + p ∈ triangle (2 / 3) ↔ ∃ hp : p ∈ triangle 1, split ⟨p, hp⟩ ∈ A) :
    uniformLaw.real A = 4 / 9 := by
  have hsub : triangle 1 ∩ {p | c + p ∈ triangle (2 / 3)} = {p | c + p ∈ triangle (2 / 3)} :=
    inter_eq_right.mpr fun p hp => ((h p).mp hp).1
  rw [measureReal_def, uniformLaw_apply hA (B := {p | c + p ∈ triangle (2 / 3)})
    fun p hp => ⟨fun h' => (h p).mpr ⟨hp, h'⟩, fun h' => ((h p).mp h').2⟩, hsub,
    volume_shift c (by norm_num), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Each battlefield gets at least one third with the probability `4 / 9`. -/
theorem uniformLaw_third_le (i : Fin 3) : uniformLaw.real {x | 1 / 3 ≤ x.1 i} = 4 / 9 := by
  have hA : MeasurableSet {x : Split (Fin 3) 1 | 1 / 3 ≤ x.1 i} :=
    ((measurable_pi_apply i).comp measurable_subtype_coe) measurableSet_Ici
  fin_cases i
  · refine uniformLaw_eq hA (-(1 / 3), 0) fun p => ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h
      simp only [Prod.fst_add, Prod.snd_add] at h₁ h₂ h₃
      exact ⟨⟨by linarith, by linarith, by linarith⟩, show 1 / 3 ≤ p.1 by linarith⟩
    · have h' : 1 / 3 ≤ p.1 := h'
      exact ⟨show 0 ≤ -(1 / 3) + p.1 by linarith, show 0 ≤ 0 + p.2 by linarith [h.2.1],
        show -(1 / 3) + p.1 + (0 + p.2) ≤ 2 / 3 by linarith [h.2.2]⟩
  · refine uniformLaw_eq hA (0, -(1 / 3)) fun p => ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h
      simp only [Prod.fst_add, Prod.snd_add] at h₁ h₂ h₃
      exact ⟨⟨by linarith, by linarith, by linarith⟩, show 1 / 3 ≤ p.2 by linarith⟩
    · have h' : 1 / 3 ≤ p.2 := h'
      exact ⟨show 0 ≤ 0 + p.1 by linarith [h.1], show 0 ≤ -(1 / 3) + p.2 by linarith,
        show 0 + p.1 + (-(1 / 3) + p.2) ≤ 2 / 3 by linarith [h.2.2]⟩
  · refine uniformLaw_eq hA (0, 0) fun p => ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h
      simp only [Prod.fst_add, Prod.snd_add] at h₁ h₂ h₃
      exact ⟨⟨by linarith, by linarith, by linarith⟩, show 1 / 3 ≤ 1 - p.1 - p.2 by linarith⟩
    · have h' : 1 / 3 ≤ 1 - p.1 - p.2 := h'
      exact ⟨show 0 ≤ 0 + p.1 by linarith [h.1], show 0 ≤ 0 + p.2 by linarith [h.2.1],
        show 0 + p.1 + (0 + p.2) ≤ 2 / 3 by linarith⟩

/-- **The uniform law is not optimal.** Against the even split, it loses at least `1 / 3` on
average. An optimal strategy loses nothing. -/
theorem one_third_le_integral_cost :
    1 / 3 ≤ ∫ x, (game (fun _ => 1) 1 1).cost x evenSplit ∂uniformLaw := by
  have hm (i : Fin 3) : Measurable fun x : Split (Fin 3) 1 => x.1 i :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have hint (i : Fin 3) : Integrable (fun x : Split (Fin 3) 1 => battleLoss (x.1 i) (1 / 3))
      uniformLaw :=
    Integrable.of_bound (measurable_battleLoss (hm i) measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun _ => abs_battleLoss_le _ _)
  have hone (i : Fin 3) : 1 / 9 ≤ ∫ x, battleLoss (x.1 i) (1 / 3) ∂uniformLaw := by
    have hs : MeasurableSet {x : Split (Fin 3) 1 | 1 / 3 ≤ x.1 i} := hm i measurableSet_Ici
    have hi : Integrable ({x : Split (Fin 3) 1 | 1 / 3 ≤ x.1 i}.indicator
        (1 : Split (Fin 3) 1 → ℝ)) uniformLaw := (integrable_const (1 : ℝ)).indicator hs
    calc (1 / 9 : ℝ) = ∫ x, (1 - 2 * {x : Split (Fin 3) 1 | 1 / 3 ≤ x.1 i}.indicator
          (1 : Split (Fin 3) 1 → ℝ) x) ∂uniformLaw := by
          rw [integral_sub (integrable_const 1) (hi.const_mul 2), integral_const_mul,
            integral_indicator_one hs, uniformLaw_third_le]
          simp
          norm_num
      _ ≤ _ := by
          refine integral_mono ((integrable_const 1).sub (hi.const_mul 2)) (hint i) fun x => ?_
          by_cases h : 1 / 3 ≤ x.1 i
          · simp only [indicator_of_mem (show x ∈ {x : Split (Fin 3) 1 | 1 / 3 ≤ x.1 i} from h)]
            linarith [Pi.one_apply (M := fun _ => ℝ) x,
              (abs_le.mp (abs_battleLoss_le (x.1 i) (1 / 3))).1]
          · simp only [indicator_of_notMem
              (show x ∉ {x : Split (Fin 3) 1 | 1 / 3 ≤ x.1 i} from h)]
            simp only [battleLoss, not_le.mp h, ite_true]
            norm_num
  have hcost (x : Split (Fin 3) 1) : (game (fun _ => 1) 1 1).cost x evenSplit =
      ∑ i, battleLoss (x.1 i) (1 / 3) := by
    simp [game, evenSplit]
  simp only [hcost]
  rw [integral_finsetSum _ fun i _ => hint i, Fin.sum_univ_three]
  linarith [hone 0, hone 1, hone 2]

/-- The same bound for mixed strategies: the value of the game is zero, but the uniform law loses at
least `1 / 3` against the strategy that always plays the even split. -/
theorem one_third_le_meanCost :
    1 / 3 ≤ meanCost (fun _ => 1) uniformLaw (Measure.dirac evenSplit) :=
  one_third_le_integral_cost.trans_eq (meanCost_dirac uniformLaw evenSplit).symm

end

end GameTheoryLib.Examples.UniformSplit
