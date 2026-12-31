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

The derivatives of `V` may grow like a power of the distance to the origin, because a normal
variable has all moments. In particular, `V` can be quadratic.

The theorems about paths assume that `B` is a pre-Brownian motion whose paths are all continuous and
whose values are measurable. `IsBrownianReal` in Mathlib only gives continuity almost surely. With
continuity everywhere, `B` is jointly measurable in time and in the outcome, which the exchange of
the two integrals needs.
-/

namespace GameTheoryLib.MathlibExtras

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

/-- Every power of a normal variable has a mean. -/
private theorem integrable_growth (M : ℝ) (k : ℕ) :
    Integrable (fun z => (M * (1 + |z|)) ^ k) (gaussianReal 0 1) := by
  have h : MemLp (fun z : ℝ => 1 + |z|) k (gaussianReal 0 1) :=
    (memLp_const 1).add (memLp_id_gaussianReal' k (by simp)).abs
  refine (h.integrable_norm_pow'.const_mul (M ^ k)).congr (.of_forall fun z => ?_)
  simp only [Real.norm_eq_abs, mul_pow]
  rw [abs_of_nonneg (by positivity)]

/-- **Integration by parts for the normal distribution**, also known as Stein's lemma. -/
theorem integral_mul_gaussianReal {f f' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z)
    (hfi : Integrable f (gaussianReal 0 1)) (hfi' : Integrable f' (gaussianReal 0 1))
    (hzf : Integrable (fun z => z * f z) (gaussianReal 0 1)) :
    ∫ z, z * f z ∂gaussianReal 0 1 = ∫ z, f' z ∂gaussianReal 0 1 := by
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
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (v := φ) (u' := f')
    (v' := fun z => -(z * φ z)) (fun z _ => hf z) (fun z _ => hφ z)
    ((hint hzf).neg.congr (.of_forall fun z => by simp; ring)) (hint hfi') (hint hfi)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  calc ∫ z, gaussianPDFReal 0 1 z • (z * f z) = -∫ z, f z * -(z * φ z) := by
        rw [← integral_neg]
        exact integral_congr_ae (.of_forall fun z => by simp [φ]; ring)
    _ = ∫ z, gaussianPDFReal 0 1 z • f' z := by
        rw [h, neg_neg]
        exact integral_congr_ae (.of_forall fun z => mul_comm _ _)

variable {V : ℝ × ℝ → ℝ} {C : ℝ} {k : ℕ} (x₀ c σ : ℝ)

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

/-- The generator grows at most as fast as the derivatives of `V`. -/
theorem abs_driftGenerator_le (hC : ∀ z, ‖fderiv ℝ V z‖ ≤ C * (1 + ‖z‖) ^ k)
    (hC' : ∀ z, |fderiv ℝ (fun w => fderiv ℝ V w (0, 1)) z (0, 1)| ≤ C * (1 + ‖z‖) ^ k)
    (z : ℝ × ℝ) :
    |driftGenerator c σ V z| ≤ C * (‖((1 : ℝ), c)‖ + σ ^ 2 / 2) * (1 + ‖z‖) ^ k := by
  have h₁ := ((fderiv ℝ V z).le_opNorm (1, c)).trans
    (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_left (hC' z) (by positivity : 0 ≤ σ ^ 2 / 2)
  rw [driftGenerator]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 / 2)]
  rw [Real.norm_eq_abs] at h₁
  linarith

/-- If the derivative grows like a power, then the function grows at most like the next power. -/
theorem abs_le_mul_pow_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → ℝ}
    (hV : Differentiable ℝ V) (hC : ∀ z, ‖fderiv ℝ V z‖ ≤ C * (1 + ‖z‖) ^ k) (z : E) :
    |V z| ≤ (|V 0| + C) * (1 + ‖z‖) ^ (k + 1) := by
  have hC₀ : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have h := (convex_closedBall (0 : E) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hV w) (C := C * (1 + ‖z‖) ^ k) (fun w hw => (hC w).trans ?_)
    (Metric.mem_closedBall_self (norm_nonneg z)) (by simp : z ∈ _)
  · rw [sub_zero, Real.norm_eq_abs] at h
    have h₁ : 1 ≤ (1 + ‖z‖) ^ (k + 1) := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z))
    have h₂ : 0 ≤ C * (1 + ‖z‖) ^ k := by positivity
    have h₃ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (V 0))
    calc |V z| ≤ |V 0| + |V z - V 0| := by linarith [abs_sub_abs_le_abs_sub (V z) (V 0)]
      _ ≤ |V 0| * (1 + ‖z‖) ^ (k + 1) + C * (1 + ‖z‖) ^ k * (1 + ‖z‖) := by linarith
      _ = _ := by ring
  · have : ‖w‖ ≤ ‖z‖ := by simpa using hw
    gcongr

/-- The mean of `V` for a normal variable with mean `x₀ + c t` and variance `σ² t`. -/
private noncomputable def gaussianMean (V : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z, V (t, x₀ + c * t + σ * √t * z) ∂gaussianReal 0 1

/-- A factor that bounds the size of the path until time `T`. -/
private noncomputable def pathBound (T : ℝ) : ℝ := 1 + T + |x₀| + |c| * T + |σ| * √T

private theorem one_add_norm_le {T t : ℝ} (ht : t ∈ Icc 0 T) (z : ℝ) :
    1 + ‖(t, x₀ + c * t + σ * √t * z)‖ ≤ pathBound x₀ c σ T * (1 + |z|) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h₁ : |c * t| ≤ |c| * T := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg c)
  have h₂ : |σ * √t * z| ≤ |σ| * √T * |z| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg t)]
    have := sqrt_le_sqrt ht.2
    gcongr
  have h₃ : |x₀ + c * t + σ * √t * z| ≤ |x₀| + |c| * T + |σ| * √T * |z| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_right h₁ _)) h₂)
  have h₄ : 0 ≤ (1 + T + |x₀| + |c| * T) * |z| := by positivity
  have h₅ : 0 ≤ |x₀| + |c| * T + |σ| * √T * |z| := by positivity
  have h₆ : ‖(t, x₀ + c * t + σ * √t * z)‖ ≤ T + (|x₀| + |c| * T + |σ| * √T * |z|) := by
    refine max_le ?_ (h₃.trans (le_add_of_nonneg_left hT))
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans (le_add_of_nonneg_right h₅)
  have h₇ : 0 ≤ |σ| * √T := by positivity
  rw [pathBound]
  linarith

private theorem growth_path {g : ℝ × ℝ → ℝ} (hC₀ : 0 ≤ C) (hg : ∀ z, |g z| ≤ C * (1 + ‖z‖) ^ k)
    {T t : ℝ} (ht : t ∈ Icc 0 T) (z : ℝ) :
    ‖g (t, x₀ + c * t + σ * √t * z)‖ ≤ C * (pathBound x₀ c σ T * (1 + |z|)) ^ k := by
  have := one_add_norm_le x₀ c σ ht z
  refine (hg _).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
  gcongr

private theorem integrable_path {g : ℝ × ℝ → ℝ} (hgc : Continuous g)
    (hg : ∀ z, |g z| ≤ C * (1 + ‖z‖) ^ k) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z => g (t, x₀ + c * t + σ * √t * z)) (gaussianReal 0 1) := by
  have hC₀ : 0 ≤ C := by simpa using (abs_nonneg _).trans (hg 0)
  exact ((integrable_growth _ k).const_mul C).mono' (hgc.comp (by fun_prop)).aestronglyMeasurable
    (.of_forall (growth_path x₀ c σ hC₀ hg ⟨ht, le_rfl⟩))

private theorem continuousOn_gaussianMean {g : ℝ × ℝ → ℝ} (hgc : Continuous g)
    (hg : ∀ z, |g z| ≤ C * (1 + ‖z‖) ^ k) (T : ℝ) :
    ContinuousOn (gaussianMean x₀ c σ g) (Icc 0 T) := by
  have hC₀ : 0 ≤ C := by simpa using (abs_nonneg _).trans (hg 0)
  exact continuousOn_of_dominated
    (fun t _ => (hgc.comp (by fun_prop)).aestronglyMeasurable)
    (fun t ht => .of_forall (growth_path x₀ c σ hC₀ hg ht))
    ((integrable_growth _ k).const_mul C)
    (.of_forall fun z => (hgc.comp (by fun_prop)).continuousOn)

private theorem hasDerivAt_gaussianMean (hV : ContDiff ℝ 2 V)
    (hC : ∀ z, ‖fderiv ℝ V z‖ ≤ C * (1 + ‖z‖) ^ k)
    (hC' : ∀ z, |fderiv ℝ (fun w => fderiv ℝ V w (0, 1)) z (0, 1)| ≤ C * (1 + ‖z‖) ^ k)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gaussianMean x₀ c σ V) (gaussianMean x₀ c σ (driftGenerator c σ V) t) t := by
  have hVd := hV.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hC₀ : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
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
  -- Near `t`, the derivative is at most a power of the normal variable.
  have ht₂ : 0 ≤ 2 * t := by positivity
  let L : ℝ := 1 + |c| + |σ| * (1 / (2 * √(t / 2)))
  let bound (z : ℝ) : ℝ := C * (pathBound x₀ c σ (2 * t) * (1 + |z|)) ^ k * (L * (1 + |z|))
  have hbound : Integrable bound (gaussianReal 0 1) := by
    refine ((integrable_growth 1 (k + 1)).const_mul
      (C * pathBound x₀ c σ (2 * t) ^ k * L)).congr (.of_forall fun z => ?_)
    simp only [bound, mul_pow]
    ring
  have hF' (z r : ℝ) (hr : r ∈ Ioo (t / 2) (2 * t)) : ‖F' r z‖ ≤ bound z := by
    have hr₁ : r ∈ Icc 0 (2 * t) := ⟨(half_pos ht).le.trans hr.1.le, hr.2.le⟩
    have hpath := one_add_norm_le x₀ c σ hr₁ z
    have hr₀ : 0 < √(t / 2) := sqrt_pos.mpr (half_pos ht)
    have hr' : √(t / 2) ≤ √r := sqrt_le_sqrt hr.1.le
    have h₁ : 1 / (2 * √r) ≤ 1 / (2 * √(t / 2)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h₂ : 0 ≤ 1 / (2 * √r) := by positivity
    have h₃ : |c + σ * (1 / (2 * √r)) * z| ≤ |c| + |σ| * (1 / (2 * √(t / 2))) * |z| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h₂]
      gcongr
    have h₄ : ‖((1 : ℝ), c + σ * (1 / (2 * √r)) * z)‖ ≤ L * (1 + |z|) := by
      have h₅ : 0 ≤ (1 + |c|) * |z| := by positivity
      have h₆ : 0 ≤ |σ| * (1 / (2 * √(t / 2))) * (1 + |z|) := by positivity
      have h₇ : 0 ≤ |σ| * (1 / (2 * √(t / 2))) := by positivity
      refine max_le ?_ (h₃.trans ?_)
      · rw [norm_one]
        simp only [L]
        linarith [abs_nonneg c]
      · simp only [L]
        linarith
    refine ((fderiv ℝ V _).le_opNorm _).trans (mul_le_mul ((hC _).trans ?_) h₄ (norm_nonneg _) ?_)
    · refine mul_le_mul_of_nonneg_left ?_ hC₀
      gcongr
    · have : 0 ≤ pathBound x₀ c σ (2 * t) := by unfold pathBound; positivity
      positivity
  have hintV := integrable_path x₀ c σ hV.continuous (abs_le_mul_pow_of_fderiv hVd hC) ht.le
  obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r z => V (r, x₀ + c * r + σ * √r * z)) (F' := F') (bound := bound)
    (Ioo_mem_nhds (half_lt_self ht) (by linarith))
    (.of_forall fun r => (hmeas r).aestronglyMeasurable) hintV
    hmeas'.aestronglyMeasurable (.of_forall hF') hbound
    (.of_forall fun z r hr => hline r z ((half_pos ht).trans hr.1))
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
  -- The derivatives in space are integrable, also with the factor `z`.
  have hspace (z : ℝ × ℝ) : |fderiv ℝ V z (0, 1)| ≤ C * (1 + ‖z‖) ^ k :=
    ((fderiv ℝ V z).le_opNorm _).trans (by simpa using hC z)
  have hspacec : Continuous fun w => fderiv ℝ V w (0, 1) := (contDiff_space hV).continuous
  have hfi₁ : Integrable f (gaussianReal 0 1) := integrable_path x₀ c σ hspacec hspace ht.le
  have hfi' : Integrable f' (gaussianReal 0 1) :=
    (integrable_path x₀ c σ (((contDiff_space hV).continuous_fderiv one_ne_zero).clm_apply
      continuous_const) hC' ht.le).mul_const _
  have hfi : Integrable (fun z => z * f z) (gaussianReal 0 1) := by
    refine ((integrable_growth 1 (k + 1)).const_mul (C * pathBound x₀ c σ t ^ k)).mono'
      (continuous_id.mul (hspacec.comp (by fun_prop))).aestronglyMeasurable
      (.of_forall fun z => ?_)
    have h₁ := growth_path x₀ c σ hC₀ hspace ⟨ht.le, le_rfl⟩ z
    rw [norm_mul, Real.norm_eq_abs]
    calc |z| * ‖f z‖ ≤ (1 + |z|) * (C * (pathBound x₀ c σ t * (1 + |z|)) ^ k) :=
          mul_le_mul (le_add_of_nonneg_left zero_le_one) h₁ (norm_nonneg _) (by positivity)
      _ = _ := by
        simp only [mul_pow]
        ring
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
    refine integrable_path x₀ c σ (g := fun w => fderiv ℝ V w (1, c)) (k := k)
      (C := C * ‖((1 : ℝ), c)‖) ((hV.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      (fun w => ?_) ht.le
    refine ((fderiv ℝ V w).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hC w)
      (norm_nonneg _)).trans_eq ?_)
    ring
  simp only [hsplit]
  rw [integral_add hfi₀ (hfi.const_mul _), integral_const_mul,
    integral_mul_gaussianReal hf hfi₁ hfi' hfi, ← integral_const_mul,
    ← integral_add hfi₀ (hfi'.const_mul _)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hs : √t ≠ 0 := (sqrt_pos.mpr ht).ne'
  simp only [driftGenerator, f']
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private theorem gaussianReal_eq_map {t : ℝ} (ht : 0 ≤ t) :
    gaussianReal 0 t.toNNReal = (gaussianReal 0 1).map (√t * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp [sq_sqrt ht, coe_toNNReal t ht]

private theorem integral_comp_brownian (hB : IsPreBrownianReal B P) {f : ℝ → ℝ}
    (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, f (x₀ + c * t + σ * B t.toNNReal ω) ∂P =
      ∫ z, f (x₀ + c * t + σ * √t * z) ∂gaussianReal 0 1 := by
  have h := (hB.hasLaw_eval t.toNNReal).integral_comp (f := fun y => f (x₀ + c * t + σ * y))
    (hf.comp (by fun_prop)).aestronglyMeasurable
  rw [gaussianReal_eq_map ht, integral_map (f := fun y => f (x₀ + c * t + σ * y)) (by fun_prop)
    (hf.comp (by fun_prop)).aestronglyMeasurable] at h
  simpa only [Function.comp_def, mul_assoc] using h

/-- A function with polynomial growth has a mean along a Brownian motion with drift. -/
theorem integrable_comp_brownian (hB : IsPreBrownianReal B P) {g : ℝ × ℝ → ℝ}
    (hgc : Continuous g) (hg : ∀ z, |g z| ≤ C * (1 + ‖z‖) ^ k) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω => g (t, x₀ + c * t + σ * B t.toNNReal ω)) P := by
  have hlaw := hB.hasLaw_eval t.toNNReal
  have h := integrable_path x₀ c σ hgc hg ht
  have hc : Continuous fun y => g (t, x₀ + c * t + σ * y) := hgc.comp (by fun_prop)
  refine Integrable.comp_aemeasurable (f := B t.toNNReal)
    (g := fun y => g (t, x₀ + c * t + σ * y)) ?_ hlaw.aemeasurable
  rw [hlaw.map_eq, gaussianReal_eq_map ht,
    integrable_map_measure hc.aestronglyMeasurable (by fun_prop)]
  simpa only [Function.comp_def, mul_assoc] using h

/-- A function with polynomial growth has an integral over time and chance along a Brownian motion
with drift. -/
theorem integrable_prod_brownian (hB : IsPreBrownianReal B P) (hcont : ∀ ω, Continuous (B · ω))
    (hmeas : ∀ t, Measurable (B t)) {g : ℝ × ℝ → ℝ} (hgc : Continuous g)
    (hg : ∀ z, |g z| ≤ C * (1 + ‖z‖) ^ k) (T : ℝ) :
    Integrable (fun z : ℝ × Ω => g (z.1, x₀ + c * z.1 + σ * B z.1.toNNReal z.2))
      ((volume.restrict (Ioc 0 T)).prod P) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure_iff.mpr inferInstance
  have hjoint : Measurable fun z : ℝ × Ω => B z.1.toNNReal z.2 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (t : ℝ) ω => B t.toNNReal ω) (fun ω => (hcont ω).comp continuous_real_toNNReal)
      fun t => (hmeas _).stronglyMeasurable).measurable
  have hm : Measurable fun z : ℝ × Ω => g (z.1, x₀ + c * z.1 + σ * B z.1.toNNReal z.2) :=
    hgc.measurable.comp (measurable_fst.prodMk
      (((measurable_fst.const_mul c).const_add x₀).add (hjoint.const_mul σ)))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact integrable_comp_brownian x₀ c σ hB hgc hg ht.1.le
  · have h := (continuousOn_gaussianMean x₀ c σ hgc.norm (C := C) (k := k)
      (fun z => by simpa using hg z) T).integrableOn_Icc (μ := volume)
    refine (h.mono_set Ioc_subset_Icc_self).congr_fun (fun t ht => ?_) measurableSet_Ioc
    exact (integral_comp_brownian x₀ c σ hB (f := fun y => ‖g (t, y)‖)
      (hgc.norm.comp (by fun_prop)) ht.1.le).symm

/-- **The formula of Dynkin for Brownian motion with drift.** Let `V` be twice continuously
differentiable, and let its first derivatives and its second derivative in space have polynomial
growth. Then the mean of `V` along `x₀ + c t + σ B(t)` changes by the mean of the integral of its
generator. This is Itô's formula in mean.

Reference: Karatzas & Shreve, *Brownian Motion and Stochastic Calculus* (2nd ed., 1991), §3.3. -/
theorem integral_brownian_eq_add (hB : IsPreBrownianReal B P) (hcont : ∀ ω, Continuous (B · ω))
    (hmeas : ∀ t, Measurable (B t)) (hV : ContDiff ℝ 2 V)
    (hC : ∀ z, ‖fderiv ℝ V z‖ ≤ C * (1 + ‖z‖) ^ k)
    (hC' : ∀ z, |fderiv ℝ (fun w => fderiv ℝ V w (0, 1)) z (0, 1)| ≤ C * (1 + ‖z‖) ^ k)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω, V (T, x₀ + c * T + σ * B T.toNNReal ω) ∂P = V (0, x₀) +
      ∫ ω, (∫ t in (0)..T, driftGenerator c σ V (t, x₀ + c * t + σ * B t.toNNReal ω)) ∂P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure_iff.mpr inferInstance
  have hgc := continuous_driftGenerator c σ hV
  have hgb := abs_driftGenerator_le c σ hC hC'
  -- Integrate the derivative of the mean.
  have hmean := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (continuousOn_gaussianMean x₀ c σ hV.continuous
      (abs_le_mul_pow_of_fderiv (hV.differentiable (by norm_num)) hC) T)
    (fun t ht => hasDerivAt_gaussianMean x₀ c σ hV hC hC' ht.1)
    (ContinuousOn.intervalIntegrable_of_Icc hT (continuousOn_gaussianMean x₀ c σ hgc hgb T))
  have hzero : gaussianMean x₀ c σ V 0 = V (0, x₀) := by simp [gaussianMean]
  have hswap : ∫ ω, (∫ t in (0)..T, driftGenerator c σ V (t, x₀ + c * t + σ * B t.toNNReal ω)) ∂P =
      ∫ t in (0)..T, gaussianMean x₀ c σ (driftGenerator c σ V) t := by
    simp only [intervalIntegral.integral_of_le hT]
    rw [← integral_integral_swap (f := fun t ω =>
      driftGenerator c σ V (t, x₀ + c * t + σ * B t.toNNReal ω))
        (integrable_prod_brownian x₀ c σ hB hcont hmeas hgc hgb T)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    exact integral_comp_brownian x₀ c σ hB (f := fun y => driftGenerator c σ V (t, y))
      (hgc.comp (by fun_prop)) ht.1.le
  rw [hswap, hmean, hzero, add_sub_cancel]
  exact integral_comp_brownian x₀ c σ hB (f := fun y => V (T, y))
    (hV.continuous.comp (by fun_prop)) hT

end

end GameTheoryLib.MathlibExtras
