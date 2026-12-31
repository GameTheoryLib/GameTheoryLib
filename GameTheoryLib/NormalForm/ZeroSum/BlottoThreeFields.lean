module

public import GameTheoryLib.NormalForm.ZeroSum.ContinuousBlotto

import GameTheoryLib.MathlibExtras.SphereProjection
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Battlefields with different values

Two players have the same budget. If one battlefield is worth at least as much as all others
together, then both players send everything there. This is a saddle point without randomization.

For three battlefields, this fails exactly if the values are the sides of a triangle. Then some
mixed strategy has uniform shares. Take the outer normals `e i` of the sides, so that
`∑ i, v i • e i = 0`, and a random direction `ω` in space. Battlefield `i` gets a share that is
proportional to `v i * (1 + ⟪e i, ω⟫)`. This share is uniform, because the projection of a sphere on
a line is uniform. Gross and Wagner describe the same strategy with a hemisphere over the inscribed
circle of the triangle.
-/

namespace GameTheoryLib.ZeroSumGame.ContinuousBlotto

@[expose] public section

open MeasureTheory MathlibExtras
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {value : ι → ℝ} {α : ℝ}

/-- The split that gives the whole budget to battlefield `i`. -/
def concentrate [DecidableEq ι] (i : ι) (hα : 0 ≤ α) : Split ι α :=
  ⟨Pi.single i α, fun j => by
    rcases eq_or_ne j i with rfl | h
    · simpa using hα
    · simp [h], by simp⟩

/-- **One dominant battlefield.** If battlefield `i` is worth at least as much as all others
together, and the budgets are equal, then it is optimal for both players to send everything to `i`.
The value is zero.

Reference: Gross & Wagner, *A continuous Colonel Blotto game* (1950), Case II, for three
battlefields. -/
theorem isSaddlePoint_concentrate [DecidableEq ι] (hv : ∀ j, 0 ≤ value j) (hα : 0 ≤ α) {i : ι}
    (hi : ∑ j, value j ≤ 2 * value i) :
    (game value α α).IsSaddlePoint (concentrate i hα) (concentrate i hα) := by
  have h (y : Split ι α) : (game value α α).cost (concentrate i hα) y ≤ 0 := by
    have hle : y.1 i ≤ α :=
      (Finset.single_le_sum (fun j _ => y.2.1 j) (Finset.mem_univ i)).trans_eq y.2.2
    simp only [game]
    rcases hle.eq_or_lt with heq | hlt
    · refine (Finset.sum_eq_zero fun j _ => ?_).le
      have hy : y.1 j = (concentrate i hα : Split ι α).1 j := by
        rcases eq_or_ne j i with rfl | hj
        · simp [concentrate, heq]
        · have hsum := y.2.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), heq, add_eq_left,
            Finset.sum_eq_zero_iff_of_nonneg fun j _ => y.2.1 j] at hsum
          simp [concentrate, hj, hsum j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
      simp [battleLoss, hy]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h₁ : battleLoss ((concentrate i hα : Split ι α).1 i) (y.1 i) = -1 := by
        simp [concentrate, battleLoss, hlt, hlt.not_gt]
      have h₂ : ∑ j ∈ Finset.univ.erase i, value j *
          battleLoss ((concentrate i hα : Split ι α).1 j) (y.1 j) ≤
          ∑ j ∈ Finset.univ.erase i, value j := Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_right (hv j) (abs_le.mp (abs_battleLoss_le _ _)).2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
      rw [h₁]
      linarith
  intro x y
  refine (h y).trans ?_
  have hswap : (game value α α).cost x (concentrate i hα) =
      -(game value α α).cost (concentrate i hα) x := by
    simp only [game, ← Finset.sum_neg_distrib, ← mul_neg]
    exact Finset.sum_congr rfl fun j _ => by rw [battleLoss_swap]
  rw [hswap]
  exact neg_nonneg.mpr (h x)

-- Outer normals of a triangle with the sides `v`.
private theorem exists_normals {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i)
    (h : ∀ i, 2 * v i ≤ ∑ j, v j) :
    ∃ e : Fin 3 → Space3, (∀ i, ‖e i‖ = 1) ∧ ∑ i, v i • e i = 0 := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have t0 := h 0
  have t1 := h 1
  have t2 := h 2
  rw [Fin.sum_univ_three] at t0 t1 t2
  have hnorm {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
      ‖(WithLp.toLp 2 ((a : ℝ), (b : ℂ)) : Space3)‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp [h]
  let x := (v 2 ^ 2 - v 0 ^ 2 - v 1 ^ 2) / (2 * v 0 * v 1)
  have hx : x * (2 * v 0 * v 1) = v 2 ^ 2 - v 0 ^ 2 - v 1 ^ 2 := div_mul_cancel₀ _ (by positivity)
  have hx₁ : x ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ v 2 + v 0 - v 1 by linarith)
        (show 0 ≤ v 2 - v 0 + v 1 by linarith)]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ v 0 + v 1 - v 2 by linarith)
        (show 0 ≤ v 0 + v 1 + v 2 by linarith)]
  let y := √(1 - x ^ 2)
  have hy : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨![WithLp.toLp 2 ((1 : ℝ), ((0 : ℝ) : ℂ)), WithLp.toLp 2 ((x : ℝ), (y : ℂ)),
    WithLp.toLp 2 (-(v 0 + v 1 * x) / v 2, ((-(v 1 * y) / v 2 : ℝ) : ℂ))], fun i => ?_, ?_⟩
  · fin_cases i
    · exact hnorm (by norm_num)
    · exact hnorm (by linarith)
    · refine hnorm ?_
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
      linear_combination hx + v 1 ^ 2 * hy
  · rw [Fin.sum_univ_three]
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · simp
      field_simp
      ring
    · simp
      have : (v 2 : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
      field_simp
      ring

/-- **Uniform shares for a triangle.** If the values of three battlefields are the sides of a
triangle, then some mixed strategy has uniform shares. So it is optimal against an equal budget, by
`HasUniformShares.isSaddlePoint`. The condition is necessary, by `HasUniformShares.two_mul_le_sum`.

Reference: Gross & Wagner, *A continuous Colonel Blotto game* (1950), Case II. -/
theorem exists_hasUniformShares_three {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i)
    (h : ∀ i, 2 * v i ≤ ∑ j, v j) (hα : 0 < α) :
    ∃ μ : Measure (Split (Fin 3) α), IsProbabilityMeasure μ ∧ HasUniformShares v μ := by
  obtain ⟨e, he, hsum⟩ := exists_normals hv h
  set V := ∑ j, v j with hV_def
  have hV : 0 < V := Finset.sum_pos (fun j _ => hv j) Finset.univ_nonempty
  have hbound (i : Fin 3) (ω : Space3) : |⟪e i, ω⟫ / ‖ω‖| ≤ 1 := by
    rw [abs_div, abs_norm]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    simpa [he i] using abs_real_inner_le_norm (e i) ω
  let g (ω : Space3) : Split (Fin 3) α := ⟨fun i => α * v i / V * (1 + ⟪e i, ω⟫ / ‖ω‖), fun i => by
    have hvi := hv i
    have := (abs_le.mp (hbound i ω)).1
    exact mul_nonneg (by positivity) (by linarith), by
    have hz : ∑ i, v i * ⟪e i, ω⟫ = 0 := by
      have := congrArg (fun z => ⟪z, ω⟫) hsum
      simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using this
    calc _ = α / V * (V + (∑ i, v i * ⟪e i, ω⟫) / ‖ω‖) := by
          rw [Finset.sum_div, hV_def, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = α := by
          rw [hz, zero_div, add_zero, div_mul_cancel₀ _ hV.ne']⟩
  have hinner (i : Fin 3) : Measurable fun ω : Space3 => ⟪e i, ω⟫ :=
    (continuous_const.inner continuous_id).measurable
  have hg : Measurable g := Measurable.subtype_mk (Measurable.of_eval fun i =>
    (((hinner i).div measurable_norm).const_add 1).const_mul _)
  have hball₀ : volume (Metric.ball (0 : Space3) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 one_pos).ne'
  have hball₁ : volume (Metric.ball (0 : Space3) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hP := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hball₀ hball₁
  refine ⟨(ProbabilityTheory.cond volume (Metric.ball (0 : Space3) 1)).map g,
    inferInstance, fun i t ht => ?_⟩
  rw [← hV_def] at ht ⊢
  have hvi := hv i
  set c := 2 * α * v i / V with hc
  have hc₀ : 0 < c := by positivity
  have hset : MeasurableSet {x : Split (Fin 3) α | x.1 i ≤ t} :=
    ((measurable_pi_apply i).comp measurable_subtype_coe) measurableSet_Iic
  set τ := 2 * (t / c) - 1 with hτ
  have hτ₁ : τ ∈ Set.Icc (-1 : ℝ) 1 := by
    have h₀ := div_nonneg ht.1 hc₀.le
    have h₁ := (div_le_one hc₀).mpr ht.2
    constructor <;> simp only [hτ] <;> linarith
  -- Up to the origin, the event is a cone in the ball.
  have hae : (g ⁻¹' {x : Split (Fin 3) α | x.1 i ≤ t}) =ᵐ[volume]
      {ω : Space3 | ⟪e i, ω⟫ ≤ τ * ‖ω‖} := by
    have hne : ∀ᵐ ω : Space3 ∂volume, ω ≠ 0 := by
      simp [ae_iff]
    refine Filter.eventuallyEqSet_iff.mpr (hne.mono fun ω hω => ?_)
    have hn := norm_pos_iff.mpr hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, g]
    rw [← div_le_iff₀ hn, show α * v i / V = c / 2 by rw [hc]; ring, hτ,
      le_sub_iff_add_le, add_comm (1 : ℝ), ← le_div_iff₀' (show 0 < c / 2 by positivity)]
    rw [show t / (c / 2) = 2 * (t / c) by field_simp]
  rw [map_measureReal_apply hg hset, measureReal_def,
    ProbabilityTheory.cond_apply measurableSet_ball, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, measureReal_congr
      (ae_eq_set_inter (Filter.EventuallyEqSet.refl _ _) hae),
    volume_ball_inter_inner_le (he i) hτ₁]
  have hr : volume.real (Metric.ball (0 : Space3) 1) ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos hball₀ hball₁).ne'
  field_simp
  rw [hτ]
  field_simp
  ring

/-- **Three battlefields with equal budgets.** For all positive values, some mixed strategy is
optimal in both roles, and the value is zero.

Reference: Gross & Wagner, *A continuous Colonel Blotto game* (1950), Case II. -/
theorem exists_isSaddlePoint_three {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) (hα : 0 < α) :
    ∃ μ, (measureGame v α α).IsSaddlePoint μ μ ∧ (measureGame v α α).cost μ μ = 0 := by
  by_cases h : ∀ i, 2 * v i ≤ ∑ j, v j
  · obtain ⟨μ, hμ, hs⟩ := exists_hasUniformShares_three hv h hα
    exact ⟨⟨μ, hμ⟩, hs.isSaddlePoint (μ := ⟨μ, hμ⟩) (ν := ⟨μ, hμ⟩) hs hα hv,
      HasUniformShares.meanCost_eq_zero (μ := μ) (ν := μ) hs hs hα hv⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hs := isSaddlePoint_concentrate (fun j => (hv j).le) hα.le hi.le
    let μ : ProbabilityMeasure (Split (Fin 3) α) :=
      ⟨Measure.dirac (concentrate i hα.le), inferInstance⟩
    have hzero : (game v α α).cost (concentrate i hα.le) (concentrate i hα.le) = 0 := by
      simp [game, battleLoss]
    have hle (ν : ProbabilityMeasure (Split (Fin 3) α)) : (measureGame v α α).cost μ ν ≤ 0 := by
      refine meanCost_le_of_forall (fun y => ?_) (ν : Measure (Split (Fin 3) α))
      rw [ProbabilityMeasure.coe_mk, integral_dirac]
      exact (hs (concentrate i hα.le) y).trans_eq hzero
    have hge (ν : ProbabilityMeasure (Split (Fin 3) α)) : 0 ≤ (measureGame v α α).cost ν μ := by
      simp only [measureGame]
      rw [meanCost_swap]
      exact neg_nonneg.mpr (hle ν)
    exact ⟨μ, fun μ' ν' => (hle ν').trans (hge μ'), le_antisymm (hle μ) (hge μ)⟩

end

end GameTheoryLib.ZeroSumGame.ContinuousBlotto
