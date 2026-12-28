module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The formula of Dynkin for Brownian motion with drift

Let `B` be a Brownian motion. For a smooth function `V` of time and space, the mean of
`V(t, x₀ + c t + σ B(t))` changes at the mean rate `∂ₜV + c ∂ₓV + σ²/2 ∂ₓₓV`. This is Itô's formula
in mean. The proof uses the law of `B(t)` for each `t` and integration by parts for the normal
distribution, so no stochastic integral is needed.
-/

namespace GameTheoryLib.MathlibExtras

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

/-- **Integration by parts for the normal distribution**, also known as Stein's lemma. -/
theorem integral_mul_gaussianReal {f f' : ℝ → ℝ} {C : ℝ} (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf' : Continuous f') (hC : ∀ z, |f z| ≤ C) (hC' : ∀ z, |f' z| ≤ C) :
    ∫ z, z * f z ∂gaussianReal 0 1 = ∫ z, f' z ∂gaussianReal 0 1 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  let φ := gaussianPDFReal 0 1
  have hφ (z : ℝ) : HasDerivAt φ (-(z * φ z)) z := by
    have h : HasDerivAt (fun z : ℝ => (√(2 * π * (1 : ℝ≥0)))⁻¹ *
        rexp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0)))) _ z :=
      ((((((hasDerivAt_id z).sub_const 0).pow 2).fun_neg).div_const _).exp).const_mul _
    refine h.congr_deriv ?_
    simp only [φ, gaussianPDFReal, id, NNReal.coe_one, Pi.pow_apply]
    ring
  have hint {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1)) :
      Integrable (fun z => g z * φ z) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (by simp [gaussianPDF])] at hg
    simpa [gaussianPDF, φ, gaussianPDFReal_nonneg, mul_comm] using hg
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hbf : Integrable f (gaussianReal 0 1) :=
    .of_bound hfc.aestronglyMeasurable C (.of_forall hC)
  have hbf' : Integrable f' (gaussianReal 0 1) :=
    .of_bound hf'.aestronglyMeasurable C (.of_forall hC')
  have hzf : Integrable (fun z => z * f z) (gaussianReal 0 1) :=
    hz.mul_bdd hfc.aestronglyMeasurable (.of_forall hC)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (v := φ) (u' := f')
    (v' := fun z => -(z * φ z)) (fun z _ => hf z) (fun z _ => hφ z)
    ((hint hzf).neg.congr (.of_forall fun z => by simp; ring)) (hint hbf') (hint hbf)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  calc ∫ z, gaussianPDFReal 0 1 z • (z * f z) = -∫ z, f z * -(z * φ z) := by
        rw [← integral_neg]
        exact integral_congr_ae (.of_forall fun z => by simp [φ]; ring)
    _ = ∫ z, gaussianPDFReal 0 1 z • f' z := by
        rw [h, neg_neg]
        exact integral_congr_ae (.of_forall fun z => mul_comm _ _)

variable {V : ℝ × ℝ → ℝ} {C : ℝ} (x₀ c σ : ℝ)

/-- The mean rate of change of `V(t, X(t))` at time `t` and position `x`, if `X` is a Brownian
motion with drift `c` and volatility `σ`. The second derivative is taken in the position. -/
@[expose] noncomputable def driftGenerator (V : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ V z (1, c) + σ ^ 2 / 2 * fderiv ℝ (fun w => fderiv ℝ V w (0, 1)) z (0, 1)

private theorem contDiff_space (hV : ContDiff ℝ 2 V) :
    ContDiff ℝ 1 fun w => fderiv ℝ V w (0, 1) :=
  (hV.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- The generator is continuous if `V` is twice continuously differentiable. -/
theorem continuous_driftGenerator (hV : ContDiff ℝ 2 V) : Continuous (driftGenerator c σ V) :=
  ((hV.continuous_fderiv (by norm_num)).clm_apply continuous_const).add
    (continuous_const.mul
      (((contDiff_space hV).continuous_fderiv one_ne_zero).clm_apply continuous_const))

/-- The generator is bounded if the derivatives of `V` are bounded. -/
theorem abs_driftGenerator_le (hC : ∀ z, ‖fderiv ℝ V z‖ ≤ C)
    (hC' : ∀ z, |fderiv ℝ (fun w => fderiv ℝ V w (0, 1)) z (0, 1)| ≤ C) (z : ℝ × ℝ) :
    |driftGenerator c σ V z| ≤ C * ‖((1 : ℝ), c)‖ + σ ^ 2 / 2 * C := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((fderiv ℝ V z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC' z) (by positivity)

/-- A function with a bounded derivative grows at most linearly. -/
theorem abs_le_add_mul_norm (hV : Differentiable ℝ V) (hC : ∀ z, ‖fderiv ℝ V z‖ ≤ C) (z : ℝ × ℝ) :
    |V z| ≤ |V 0| + C * ‖z‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hV w) (fun w _ => hC w) (mem_univ 0) (mem_univ z)
  rw [sub_zero, Real.norm_eq_abs] at h
  linarith [abs_sub_abs_le_abs_sub (V z) (V 0)]

/-- The mean of `V` for a normal variable with mean `x₀ + c t` and variance `σ² t`. -/
private noncomputable def gaussianMean (V : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z, V (t, x₀ + c * t + σ * √t * z) ∂gaussianReal 0 1

private theorem hasDerivAt_gaussianMean (hV : ContDiff ℝ 2 V) (hC : ∀ z, ‖fderiv ℝ V z‖ ≤ C)
    (hC' : ∀ z, |fderiv ℝ (fun w => fderiv ℝ V w (0, 1)) z (0, 1)| ≤ C) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gaussianMean x₀ c σ V) (gaussianMean x₀ c σ (driftGenerator c σ V) t) t := by
  have hVd := hV.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  -- The derivative for a fixed value of the normal variable.
  let F' (r z : ℝ) : ℝ := fderiv ℝ V (r, x₀ + c * r + σ * √r * z) (1, c + σ * (1 / (2 * √r)) * z)
  have hline (r z : ℝ) (hr : 0 < r) : HasDerivAt (fun r => V (r, x₀ + c * r + σ * √r * z))
      (F' r z) r := by
    have h : HasDerivAt (fun r => x₀ + c * r + σ * √r * z) (c + σ * (1 / (2 * √r)) * z) r := by
      simpa using ((((hasDerivAt_id r).const_mul c).const_add x₀).fun_add
        (((hasDerivAt_sqrt hr.ne').const_mul σ).mul_const z))
    exact (hVd _).hasFDerivAt.comp_hasDerivAt r (f := fun r => (r, x₀ + c * r + σ * √r * z))
      (HasDerivAt.prodMk (hasDerivAt_id' r) h)
  have hmeas (r : ℝ) : Continuous fun z => V (r, x₀ + c * r + σ * √r * z) :=
    hV.continuous.comp (by fun_prop)
  have hmeas' : Continuous (F' t) :=
    ((hV.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply (by fun_prop)
  let bound (z : ℝ) : ℝ := C * (1 + |c| + |σ| * (1 / (2 * √(t / 2))) * |z|)
  have hbound : Integrable bound (gaussianReal 0 1) :=
    ((integrable_const _).add (hz.abs.const_mul _)).const_mul _
  have hintV : Integrable (fun z => V (t, x₀ + c * t + σ * √t * z)) (gaussianReal 0 1) := by
    refine Integrable.mono' (g := fun z => |V 0| + C * (|t| + (|x₀ + c * t| + |σ * √t| * |z|)))
      ((integrable_const _).add (((integrable_const _).add ((integrable_const _).add
        (hz.abs.const_mul _))).const_mul _)) (hmeas t).aestronglyMeasurable (.of_forall fun z => ?_)
    refine (abs_le_add_mul_norm hVd hC _).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hC₀) _)
    refine max_le (le_add_of_nonneg_right (by positivity)) ?_
    refine ((abs_add_le _ _).trans_eq (by rw [abs_mul _ z])).trans
      (le_add_of_nonneg_left (abs_nonneg t))
  have hF' (z r : ℝ) (hr : r ∈ Ioi (t / 2)) : ‖F' r z‖ ≤ bound z := by
    refine ((fderiv ℝ V _).le_opNorm _).trans (mul_le_mul (hC _) ?_ (norm_nonneg _) hC₀)
    have hr₀ : 0 < √(t / 2) := sqrt_pos.mpr (half_pos ht)
    have hr' : √(t / 2) ≤ √r := sqrt_le_sqrt (le_of_lt hr)
    have h₁ : 1 / (2 * √r) ≤ 1 / (2 * √(t / 2)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h₂ : 0 ≤ 1 / (2 * √r) := by positivity
    refine max_le ?_ ?_
    · rw [norm_one, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h₂, add_assoc]
      refine (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
        (abs_nonneg σ)) (abs_nonneg z)) _).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r z => V (r, x₀ + c * r + σ * √r * z)) (F' := F') (bound := bound)
    (Ioi_mem_nhds (half_lt_self ht)) (.of_forall fun r => (hmeas r).aestronglyMeasurable) hintV
    hmeas'.aestronglyMeasurable (.of_forall hF') hbound
    (.of_forall fun z r hr => hline r z ((half_pos ht).trans hr))
  refine hderiv.congr_deriv ?_
  -- Integration by parts turns the factor `z` into a second derivative.
  let f (z : ℝ) : ℝ := fderiv ℝ V (t, x₀ + c * t + σ * √t * z) (0, 1)
  let f' (z : ℝ) : ℝ := fderiv ℝ (fun w => fderiv ℝ V w (0, 1)) (t, x₀ + c * t + σ * √t * z)
    (0, 1) * (σ * √t)
  have hf (z : ℝ) : HasDerivAt f (f' z) z := by
    have h := (((contDiff_space hV).differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt z
      (f := fun z => (t, x₀ + c * t + σ * √t * z)) (HasDerivAt.prodMk (hasDerivAt_const z t)
        (((hasDerivAt_id' z).const_mul (σ * √t)).const_add (x₀ + c * t)))
    refine h.congr_deriv ?_
    rw [show ((0 : ℝ), σ * √t * 1) = (σ * √t) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul,
      smul_eq_mul, mul_comm]
  have hf'c : Continuous f' :=
    ((((contDiff_space hV).continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply
      continuous_const).mul continuous_const
  have hstein := integral_mul_gaussianReal (C := C * (1 + |σ * √t|)) hf hf'c (fun z => ?_)
    fun z => ?_
  · have hfi : Integrable (fun z => z * f z) (gaussianReal 0 1) := by
      have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
      refine hz.mul_bdd (c := C) hfc.aestronglyMeasurable (.of_forall fun z => ?_)
      exact ((fderiv ℝ V _).le_opNorm _).trans (by simpa using hC _)
    have hsplit (z : ℝ) : F' t z = fderiv ℝ V (t, x₀ + c * t + σ * √t * z) (1, c) +
        σ * (1 / (2 * √t)) * (z * f z) := by
      have : ((1 : ℝ), c + σ * (1 / (2 * √t)) * z) =
          (1, c) + (σ * (1 / (2 * √t)) * z) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      simp only [F', f]
      rw [this, map_add, map_smul, smul_eq_mul]
      ring
    have hfi₀ : Integrable (fun z => fderiv ℝ V (t, x₀ + c * t + σ * √t * z) (1, c))
        (gaussianReal 0 1) := by
      refine .of_bound (((hV.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply
        continuous_const).aestronglyMeasurable (C * ‖((1 : ℝ), c)‖) (.of_forall fun z => ?_)
      exact ((fderiv ℝ V _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    have hfi' : Integrable f' (gaussianReal 0 1) := by
      refine .of_bound hf'c.aestronglyMeasurable (C * |σ * √t|) (.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC' _) (abs_nonneg _)
    simp only [hsplit]
    rw [integral_add hfi₀ (hfi.const_mul _), integral_const_mul, hstein, ← integral_const_mul,
      ← integral_add hfi₀ (hfi'.const_mul _)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have hs : √t ≠ 0 := (sqrt_pos.mpr ht).ne'
    simp only [driftGenerator, f']
    field_simp
  · refine ((fderiv ℝ V _).le_opNorm _).trans ?_
    have : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp
    rw [this, mul_one]
    exact (hC _).trans (le_mul_of_one_le_right hC₀ (le_add_of_nonneg_right (abs_nonneg _)))
  · rw [abs_mul]
    exact mul_le_mul (hC' _) (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) hC₀

private theorem continuousOn_gaussianMean (hV : Continuous V) {K : ℝ}
    (hK : ∀ z, |V z| ≤ K + K * ‖z‖) (hK₀ : 0 ≤ K) (T : ℝ) :
    ContinuousOn (gaussianMean x₀ c σ V) (Icc 0 T) := by
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  refine continuousOn_of_dominated
    (bound := fun z => K + K * (T + (|x₀| + |c| * T + |σ| * √T * |z|)))
    (fun t _ => (hV.comp (by fun_prop)).aestronglyMeasurable) (fun t ht => .of_forall fun z => ?_)
    ((integrable_const _).add (((integrable_const _).add ((integrable_const _).add
      (hz.abs.const_mul _))).const_mul _))
    (.of_forall fun z => (hV.comp (by fun_prop)).continuousOn)
  have hT : 0 ≤ T := ht.1.trans ht.2
  refine (hK _).trans (add_le_add_right (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hK₀) _)
  · rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans (le_add_of_nonneg_right (by positivity))
  · refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_right ?_ _))
      ?_)).trans (le_add_of_nonneg_left hT)
    · rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg c)
    · rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg t)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht.2)
        (abs_nonneg σ)) (abs_nonneg z)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private theorem integral_comp_brownian (hB : IsPreBrownianReal B P) {f : ℝ → ℝ}
    (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, f (x₀ + c * t + σ * B t.toNNReal ω) ∂P =
      ∫ z, f (x₀ + c * t + σ * √t * z) ∂gaussianReal 0 1 := by
  have hlaw := hB.hasLaw_eval t.toNNReal
  have hg : gaussianReal 0 t.toNNReal = (gaussianReal 0 1).map (√t * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [sq_sqrt ht, coe_toNNReal t ht]
  have h := hlaw.integral_comp (f := fun y => f (x₀ + c * t + σ * y))
    (hf.comp (by fun_prop)).aestronglyMeasurable
  rw [hg, integral_map (f := fun y => f (x₀ + c * t + σ * y)) (by fun_prop)
    (hf.comp (by fun_prop)).aestronglyMeasurable] at h
  simpa only [Function.comp_def, mul_assoc] using h

/-- **The formula of Dynkin for Brownian motion with drift.** Let `V` be twice continuously
differentiable with bounded first derivatives and a bounded second derivative in space. Then the
mean of `V` along `x₀ + c t + σ B(t)` changes by the mean of the integral of its generator. This is
Itô's formula in mean.

Reference: Karatzas & Shreve, *Brownian Motion and Stochastic Calculus* (2nd ed., 1991), §3.3. -/
theorem integral_brownian_eq_add (hB : IsPreBrownianReal B P) (hcont : ∀ ω, Continuous (B · ω))
    (hmeas : ∀ t, Measurable (B t)) (hV : ContDiff ℝ 2 V) (hC : ∀ z, ‖fderiv ℝ V z‖ ≤ C)
    (hC' : ∀ z, |fderiv ℝ (fun w => fderiv ℝ V w (0, 1)) z (0, 1)| ≤ C) {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω, V (T, x₀ + c * T + σ * B T.toNNReal ω) ∂P = V (0, x₀) +
      ∫ ω, (∫ t in (0)..T, driftGenerator c σ V (t, x₀ + c * t + σ * B t.toNNReal ω)) ∂P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure_iff.mpr inferInstance
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hgc := continuous_driftGenerator c σ hV
  have hgb := abs_driftGenerator_le c σ hC hC'
  set K := C * ‖((1 : ℝ), c)‖ + σ ^ 2 / 2 * C with hK
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hgb 0)
  -- Integrate the derivative of the mean.
  have hmean := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (continuousOn_gaussianMean x₀ c σ hV.continuous (K := |V 0| + C) (fun z =>
      (abs_le_add_mul_norm (hV.differentiable (by norm_num)) hC z).trans (add_le_add
        (le_add_of_nonneg_right hC₀)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (norm_nonneg z))))
      (by positivity) T)
    (fun t ht => hasDerivAt_gaussianMean x₀ c σ hV hC hC' ht.1)
    (ContinuousOn.intervalIntegrable_of_Icc hT (continuousOn_gaussianMean x₀ c σ hgc
      (fun z => (hgb z).trans (le_add_of_nonneg_right (by positivity))) hK₀ T))
  have hzero : gaussianMean x₀ c σ V 0 = V (0, x₀) := by simp [gaussianMean]
  have hswap : ∫ ω, (∫ t in (0)..T, driftGenerator c σ V (t, x₀ + c * t + σ * B t.toNNReal ω)) ∂P =
      ∫ t in (0)..T, gaussianMean x₀ c σ (driftGenerator c σ V) t := by
    have hjoint : Measurable fun z : Ω × ℝ => B z.2.toNNReal z.1 :=
      ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (u := fun (t : ℝ) ω => B t.toNNReal ω) (fun ω => (hcont ω).comp continuous_real_toNNReal)
        fun t => (hmeas _).stronglyMeasurable).measurable).comp measurable_swap
    simp only [intervalIntegral.integral_of_le hT]
    rw [integral_integral_swap]
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      exact integral_comp_brownian x₀ c σ hB (f := fun y => driftGenerator c σ V (t, y))
        (hgc.comp (by fun_prop)) ht.1.le
    · refine .of_bound ?_ K (.of_forall fun z => hgb _)
      exact (hgc.measurable.comp (measurable_snd.prodMk (((measurable_snd.const_mul c).const_add
        x₀).add (hjoint.const_mul σ)))).aestronglyMeasurable
  rw [hswap, hmean, hzero, add_sub_cancel]
  exact integral_comp_brownian x₀ c σ hB (f := fun y => V (T, y))
    (hV.continuous.comp (by fun_prop)) hT

end

end GameTheoryLib.MathlibExtras
