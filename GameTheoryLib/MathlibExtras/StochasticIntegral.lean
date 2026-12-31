module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An interface for the stochastic integral

Mathlib has no stochastic integral yet. The structure `StochasticIntegral` lists the few properties
that the library needs. It contains a vector space of integrands, and the integral of each of them
over the time interval from `0` to `T`. There is one main property: the stochastic exponential of
each integrand has the mean one. For integrands of bounded energy, this is a case of the theorem of
Novikov.

This is an interface for the games with noise in this library. It is not a general theory of
stochastic integration: it only contains the integral at the time `T`, for integrands of bounded
energy. When Mathlib has the integral, it gives an element of the structure.

The structure is not an axiom. A theorem that uses it takes it as an argument, and each construction
of the integral gives an element of it.

The other facts follow from this property:

* `StochasticIntegral.integral_eq_zero`: the stochastic integral has the mean zero.
* `StochasticIntegral.shift`: the theorem of Girsanov. Under the law with the density of `θ`, the
  integral minus the drift `∫ z ⬝ᵥ θ` has all properties of a stochastic integral again.
* `StochasticIntegral.integral_law`: under this law, the integral of `z` has the mean of the drift.

Reference: Karatzas & Shreve, *Brownian Motion and Stochastic Calculus* (2nd ed., 1991), §§3.2, 3.5.
-/

namespace GameTheoryLib.MathlibExtras

@[expose] public section

open MeasureTheory Filter Matrix Topology
open scoped ENNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]

/-- The integral over time of the product of two processes. -/
noncomputable def StochasticIntegral.bracket (T : ℝ) (z θ : ℝ → Ω → ι → ℝ) (ω : Ω) : ℝ :=
  ∫ t in 0..T, z t ω ⬝ᵥ θ t ω

/-- A stochastic integral over the time from `0` to `T`, for a noise with the directions `ι`. The
integrands have a bounded energy `∫ |z|² dt`. -/
structure StochasticIntegral (P : Measure Ω) (T : ℝ) (ι : Type*) [Fintype ι] where
  /-- The time interval is not empty. -/
  horizon_nonneg : 0 ≤ T
  /-- The processes that can be integrated. -/
  integrands : Submodule ℝ (ℝ → Ω → ι → ℝ)
  /-- The integral at the time `T`. -/
  integral : (ℝ → Ω → ι → ℝ) → Ω → ℝ
  /-- The integral is measurable. -/
  aemeasurable_integral : ∀ z ∈ integrands, AEMeasurable (integral z) P
  /-- The integral of a sum. -/
  integral_add : ∀ z ∈ integrands, ∀ θ ∈ integrands,
    integral (z + θ) =ᵐ[P] fun ω => integral z ω + integral θ ω
  /-- The integral of a multiple. -/
  integral_smul : ∀ (c : ℝ), ∀ z ∈ integrands, integral (c • z) =ᵐ[P] fun ω => c * integral z ω
  /-- On almost every path, the integrand is square-integrable in time. -/
  memLp : ∀ z ∈ integrands, ∀ᵐ ω ∂P, ∀ i,
    MemLp (fun t => z t ω i) 2 (volume.restrict (Set.uIoc 0 T))
  /-- The energy is measurable. -/
  aemeasurable_bracket : ∀ z ∈ integrands, AEMeasurable (StochasticIntegral.bracket T z z) P
  /-- The energy is bounded. -/
  bracket_le : ∀ z ∈ integrands, ∃ C, ∀ᵐ ω ∂P, StochasticIntegral.bracket T z z ω ≤ C
  /-- The stochastic exponential has the mean one. -/
  integral_exp : ∀ z ∈ integrands,
    ∫ ω, Real.exp (integral z ω - StochasticIntegral.bracket T z z ω / 2) ∂P = 1

namespace StochasticIntegral

variable {P : Measure Ω} {T : ℝ} (I : StochasticIntegral P T ι) {z z' θ : ℝ → Ω → ι → ℝ}

/-- On almost every path, the product of two integrands is integrable in time. -/
theorem ae_intervalIntegrable (hz : z ∈ I.integrands) (hθ : θ ∈ I.integrands) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun t => z t ω ⬝ᵥ θ t ω) volume 0 T := by
  filter_upwards [I.memLp z hz, I.memLp θ hθ] with ω h₁ h₂
  rw [intervalIntegrable_iff]
  exact integrable_finsetSum _ fun i _ => (h₁ i).integrable_mul (h₂ i)

/-- The product of processes is additive in the first process. -/
theorem bracket_add_left (hz : z ∈ I.integrands) (hz' : z' ∈ I.integrands)
    (hθ : θ ∈ I.integrands) :
    ∀ᵐ ω ∂P, bracket T (z + z') θ ω = bracket T z θ ω + bracket T z' θ ω := by
  filter_upwards [I.ae_intervalIntegrable hz hθ, I.ae_intervalIntegrable hz' hθ] with ω h₁ h₂
  simp only [bracket, Pi.add_apply, add_dotProduct]
  exact intervalIntegral.integral_add h₁ h₂

omit mΩ in
theorem bracket_comm (T : ℝ) (z θ : ℝ → Ω → ι → ℝ) (ω : Ω) :
    bracket T z θ ω = bracket T θ z ω := by
  simp only [bracket, dotProduct_comm]

omit mΩ in
theorem bracket_smul_left (T c : ℝ) (z θ : ℝ → Ω → ι → ℝ) (ω : Ω) :
    bracket T (c • z) θ ω = c * bracket T z θ ω := by
  simp [bracket, smul_dotProduct]

omit mΩ in
theorem bracket_smul_smul (T c : ℝ) (z : ℝ → Ω → ι → ℝ) (ω : Ω) :
    bracket T (c • z) (c • z) ω = c ^ 2 * bracket T z z ω := by
  rw [bracket_smul_left, bracket_comm, bracket_smul_left]
  ring

/-- The energy of a sum. -/
theorem bracket_add_add (hz : z ∈ I.integrands) (hθ : θ ∈ I.integrands) :
    ∀ᵐ ω ∂P, bracket T (z + θ) (z + θ) ω =
      bracket T z z ω + 2 * bracket T z θ ω + bracket T θ θ ω := by
  have h := I.integrands.add_mem hz hθ
  filter_upwards [I.bracket_add_left hz hθ h, I.bracket_add_left hz hθ hz,
    I.bracket_add_left hz hθ hθ] with ω h₁ h₂ h₃
  rw [h₁, bracket_comm T z, bracket_comm T θ, h₂, h₃, bracket_comm T θ z]
  ring

/-- The product of two integrands is measurable. -/
theorem aemeasurable_bracket' (hz : z ∈ I.integrands) (hθ : θ ∈ I.integrands) :
    AEMeasurable (bracket T z θ) P := by
  refine ((((I.aemeasurable_bracket _ (I.integrands.add_mem hz hθ)).sub
    (I.aemeasurable_bracket _ hz)).sub (I.aemeasurable_bracket _ hθ)).div_const 2).congr ?_
  filter_upwards [I.bracket_add_add hz hθ] with ω h
  simp only [Pi.sub_apply, h]
  ring

/-- The stochastic exponential of `θ`. It is the density of the law in the theorem of Girsanov. -/
noncomputable def density (θ : ℝ → Ω → ι → ℝ) (ω : Ω) : ℝ :=
  Real.exp (I.integral θ ω - bracket T θ θ ω / 2)

/-- The law under which the noise has the drift `θ`. -/
noncomputable def law (θ : ℝ → Ω → ι → ℝ) : Measure Ω :=
  P.withDensity fun ω => ENNReal.ofReal (I.density θ ω)

theorem density_pos (θ : ℝ → Ω → ι → ℝ) (ω : Ω) : 0 < I.density θ ω := Real.exp_pos _

theorem integrable_density (hθ : θ ∈ I.integrands) : Integrable (I.density θ) P :=
  not_not.mp fun h => one_ne_zero ((I.integral_exp θ hθ).symm.trans (integral_undef h))

theorem law_absolutelyContinuous (θ : ℝ → Ω → ι → ℝ) : I.law θ ≪ P :=
  withDensity_absolutelyContinuous _ _

/-- The mean under the new law. -/
theorem integral_law_eq (hθ : θ ∈ I.integrands) (X : Ω → ℝ) :
    ∫ ω, X ω ∂I.law θ = ∫ ω, I.density θ ω * X ω ∂P := by
  rw [law, integral_withDensity_eq_integral_toReal_smul₀
    (I.integrable_density hθ).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (I.density_pos θ _).le]

theorem integrable_law_iff (hθ : θ ∈ I.integrands) {X : Ω → ℝ} :
    Integrable X (I.law θ) ↔ Integrable (fun ω => I.density θ ω * X ω) P := by
  rw [law, integrable_withDensity_iff_integrable_smul₀'
    (I.integrable_density hθ).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (I.density_pos θ _).le]

theorem isProbabilityMeasure_law (hθ : θ ∈ I.integrands) : IsProbabilityMeasure (I.law θ) := by
  constructor
  rw [law, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (I.integrable_density hθ)
      (ae_of_all _ fun ω => (I.density_pos θ ω).le)]
  simpa [density] using congrArg ENNReal.ofReal (I.integral_exp θ hθ)

/-- The product of two exponentials is an exponential, up to the drift. -/
theorem density_mul (hz : z ∈ I.integrands) (hθ : θ ∈ I.integrands) :
    ∀ᵐ ω ∂P, I.density θ ω *
      Real.exp (I.integral z ω - bracket T z θ ω - bracket T z z ω / 2) = I.density (z + θ) ω := by
  filter_upwards [I.bracket_add_add hz hθ, I.integral_add z hz θ hθ] with ω h₁ h₂
  rw [density, density, h₁, h₂, ← Real.exp_add]
  ring_nf

/-- **The theorem of Girsanov.** Under the law with the density of `θ`, the stochastic integral
minus the drift is a stochastic integral.

Reference: Karatzas & Shreve (1991), Theorem 3.5.1. -/
noncomputable def shift (θ : ℝ → Ω → ι → ℝ) (hθ : θ ∈ I.integrands) :
    StochasticIntegral (I.law θ) T ι where
  horizon_nonneg := I.horizon_nonneg
  integrands := I.integrands
  integral z ω := I.integral z ω - bracket T z θ ω
  aemeasurable_integral z hz :=
    ((I.aemeasurable_integral z hz).sub (I.aemeasurable_bracket' hz hθ)).mono_ac
      (I.law_absolutelyContinuous θ)
  integral_add z hz z' hz' := (I.law_absolutelyContinuous θ).ae_le <| by
    filter_upwards [I.integral_add z hz z' hz', I.bracket_add_left hz hz' hθ] with ω h₁ h₂
    rw [h₁, h₂]
    ring
  integral_smul c z hz := (I.law_absolutelyContinuous θ).ae_le <| by
    filter_upwards [I.integral_smul c z hz] with ω h
    rw [h, bracket_smul_left]
    ring
  memLp z hz := (I.law_absolutelyContinuous θ).ae_le (I.memLp z hz)
  aemeasurable_bracket z hz :=
    (I.aemeasurable_bracket z hz).mono_ac (I.law_absolutelyContinuous θ)
  bracket_le z hz := (I.bracket_le z hz).imp fun _ h => (I.law_absolutelyContinuous θ).ae_le h
  integral_exp z hz := by
    rw [I.integral_law_eq hθ, integral_congr_ae (I.density_mul hz hθ)]
    exact I.integral_exp _ (I.integrands.add_mem hz hθ)

/-- The exponential moments of the integral are at most those of a normal law. -/
theorem integral_exp_mul_le (hz : z ∈ I.integrands) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, bracket T z z ω ≤ C) (c : ℝ) :
    Integrable (fun ω => Real.exp (c * I.integral z ω)) P ∧
      ∫ ω, Real.exp (c * I.integral z ω) ∂P ≤ Real.exp (c ^ 2 * C / 2) := by
  have hcz := I.integrands.smul_mem c hz
  have hle : ∀ᵐ ω ∂P, Real.exp (c * I.integral z ω) ≤
      Real.exp (c ^ 2 * C / 2) * I.density (c • z) ω := by
    filter_upwards [hC, I.integral_smul c z hz] with ω h₁ h₂
    rw [density, h₂, bracket_smul_smul, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg c)]
  have hint : Integrable (fun ω => Real.exp (c * I.integral z ω)) P := by
    refine ((I.integrable_density hcz).const_mul (Real.exp (c ^ 2 * C / 2))).mono'
      ((I.aemeasurable_integral z hz).const_mul c).exp.aestronglyMeasurable ?_
    filter_upwards [hle] with ω h
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨hint, (integral_mono_ae hint ((I.integrable_density hcz).const_mul _) hle).trans_eq ?_⟩
  rw [integral_const_mul]
  exact (congrArg _ (I.integral_exp _ hcz)).trans (mul_one _)

/-- The stochastic integral has a mean. -/
theorem integrable_integral (hz : z ∈ I.integrands) : Integrable (I.integral z) P := by
  obtain ⟨C, hC⟩ := I.bracket_le z hz
  refine ((I.integral_exp_mul_le hz hC 1).1.add (I.integral_exp_mul_le hz hC (-1)).1).mono'
    (I.aemeasurable_integral z hz).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have h₁ := Real.add_one_le_exp (I.integral z ω)
  have h₂ := Real.add_one_le_exp (-I.integral z ω)
  have h₃ := Real.exp_pos (I.integral z ω)
  have h₄ := Real.exp_pos (-I.integral z ω)
  simp only [Pi.add_apply, one_mul, neg_mul, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The mean of the stochastic integral is at most zero. The other bound is the same statement for
`-z`. -/
private theorem integral_nonpos (hP : IsProbabilityMeasure P) (hz : z ∈ I.integrands) :
    ∫ ω, I.integral z ω ∂P ≤ 0 := by
  obtain ⟨C, hC⟩ := I.bracket_le z hz
  have h (c : ℝ) (hc : 0 < c) : ∫ ω, I.integral z ω ∂P ≤ (Real.exp (c ^ 2 * C / 2) - 1) / c := by
    obtain ⟨hi, hle⟩ := I.integral_exp_mul_le hz hC c
    have := integral_mono (((I.integrable_integral hz).const_mul c).add (integrable_const 1)) hi
      fun ω => Real.add_one_le_exp (c * I.integral z ω)
    simp only [Pi.add_apply] at this
    rw [MeasureTheory.integral_add ((I.integrable_integral hz).const_mul c) (integrable_const 1),
      integral_const_mul] at this
    rw [le_div_iff₀ hc]
    simp at this
    linarith
  have hd : HasDerivAt (fun c : ℝ => Real.exp (c ^ 2 * C / 2)) 0 0 := by
    have := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const C).div_const 2).exp
    simpa using this
  have ht := hd.tendsto_slope_zero_right
  simp only [zero_add, zero_pow two_ne_zero, zero_mul, zero_div, Real.exp_zero, smul_eq_mul] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  simpa [div_eq_inv_mul] using h c hc

/-- **The stochastic integral has the mean zero.** -/
theorem integral_eq_zero (hz : z ∈ I.integrands) : ∫ ω, I.integral z ω ∂P = 0 := by
  have hP : IsProbabilityMeasure P := by
    have := I.isProbabilityMeasure_law I.integrands.zero_mem
    have h0 : ∀ᵐ ω ∂P, I.density 0 ω = 1 := by
      filter_upwards [I.integral_smul 0 0 I.integrands.zero_mem] with ω h
      rw [zero_smul, zero_mul] at h
      simp [density, h, bracket]
    rwa [law, withDensity_congr_ae (g := 1) (h0.mono fun ω h => by simp [h]),
      withDensity_one] at this
  refine le_antisymm (I.integral_nonpos hP hz) ?_
  have h := I.integral_nonpos hP (I.integrands.smul_mem (-1) hz)
  rw [integral_congr_ae (I.integral_smul (-1) z hz), integral_const_mul] at h
  linarith

/-- The product of two integrands is bounded by their energies. -/
theorem abs_bracket_le (hz : z ∈ I.integrands) (hθ : θ ∈ I.integrands) :
    ∀ᵐ ω ∂P, |bracket T z θ ω| ≤ (bracket T z z ω + bracket T θ θ ω) / 2 := by
  have hnn (y : ℝ → Ω → ι → ℝ) (ω : Ω) : 0 ≤ bracket T y y ω :=
    intervalIntegral.integral_nonneg I.horizon_nonneg fun t _ =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hθ' := I.integrands.smul_mem (-1) hθ
  filter_upwards [I.bracket_add_add hz hθ, I.bracket_add_add hz hθ'] with ω h₁ h₂
  have h₃ := hnn (z + θ) ω
  have h₄ := hnn (z + (-1 : ℝ) • θ) ω
  rw [h₁] at h₃
  rw [h₂, bracket_smul_smul, bracket_comm T z (_ • θ), bracket_smul_left,
    bracket_comm T θ z] at h₄
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The product of two integrands has a mean under every law of a drift. -/
theorem integrable_bracket_law {η : ℝ → Ω → ι → ℝ} (hη : η ∈ I.integrands)
    (hz : z ∈ I.integrands) (hθ : θ ∈ I.integrands) :
    Integrable (bracket T z θ) (I.law η) := by
  obtain ⟨C, hC⟩ := I.bracket_le z hz
  obtain ⟨D, hD⟩ := I.bracket_le θ hθ
  have := I.isProbabilityMeasure_law hη
  refine .of_bound ((I.aemeasurable_bracket' hz hθ).mono_ac
    (I.law_absolutelyContinuous η)).aestronglyMeasurable ((C + D) / 2)
      ((I.law_absolutelyContinuous η).ae_le ?_)
  filter_upwards [I.abs_bracket_le hz hθ, hC, hD] with ω h₁ h₂ h₃
  exact h₁.trans (by linarith)

/-- **The mean of the integral under the new law** is the mean of the drift. -/
theorem integral_law (hz : z ∈ I.integrands) (hθ : θ ∈ I.integrands) :
    Integrable (I.integral z) (I.law θ) ∧
      ∫ ω, I.integral z ω ∂I.law θ = ∫ ω, bracket T z θ ω ∂I.law θ := by
  have h₁ := (I.shift θ hθ).integrable_integral hz
  have h₂ := I.integrable_bracket_law hθ hz hθ
  have h₃ := (I.shift θ hθ).integral_eq_zero hz
  have h₄ : Integrable (I.integral z) (I.law θ) :=
    (h₁.add h₂).congr (ae_of_all _ fun ω => by simp [shift])
  refine ⟨h₄, sub_eq_zero.mp ?_⟩
  rw [← MeasureTheory.integral_sub h₄ h₂]
  exact h₃

end StochasticIntegral

end

end GameTheoryLib.MathlibExtras
