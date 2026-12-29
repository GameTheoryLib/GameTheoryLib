module

public import GameTheoryLib.Dynamic.Differential.Stochastic.Blotto
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Values of Blotto games in continuous time

Let the payoff at the end be a function `ψ` of the set of battlefields that the maximizer wins. A
battlefield is won if the difference `x₁ - x₂` is positive there. Without actions, the maximizer
wins battlefield `i` with the probability `Φ (yᵢ / √(2 (T - t)))`, where `y` is the current
difference and `Φ` is the distribution function of the standard normal law. The battlefields are
independent. So the mean of `ψ` is a sum over all sets of battlefields. This function solves the
backward heat equation, and with equal budgets it is the value of the game.

The derivative for battlefield `i` contains the gains `ψ (S ∪ {i}) - ψ S` for the sets `S` without
`i`. Examples are the total value of the battlefields won, the majority of the battlefields, and
functions of a network in which player one keeps the edges that they win.
-/

namespace GameTheoryLib.BlottoDiffusion

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology

/-- The probability that a difference `y` at time `t` is positive at time `T`, if it only changes by
the noise of two players. At the end, the difference is known. -/
noncomputable def winProb (T t y : ℝ) : ℝ :=
  if t < T then cdf (gaussianReal 0 1) (y / √(2 * (T - t))) else if 0 < y then 1 else 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability that the maximizer wins exactly the battlefields in `S`, for the difference `y`
at time `t`. -/
noncomputable def winLaw (T t : ℝ) (y : ι → ℝ) (S : Finset ι) : ℝ :=
  ∏ i, if i ∈ S then winProb T t (y i) else 1 - winProb T t (y i)

/-- The mean of `ψ` for the set of battlefields that the maximizer wins without further actions. -/
noncomputable def winValue (T : ℝ) (ψ : Finset ι → ℝ) (z : ℝ × (ι → ℝ)) : ℝ :=
  ∑ S, ψ S * winLaw T z.1 z.2 S

/-- The payoff at the end as a function of the difference of the resources. -/
noncomputable def winPayoff (ψ : Finset ι → ℝ) (y : ι → ℝ) : ℝ := by
  classical exact ψ (univ.filter fun i => 0 < y i)

section Gaussian

private theorem hasDerivAt_cdf (u : ℝ) :
    HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 u) u := by
  have hint := integrable_gaussianPDFReal 0 1
  have hF (v : ℝ) : cdf (gaussianReal 0 1) v = ∫ x in Set.Iic v, gaussianPDFReal 0 1 x := by
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
  have h (v : ℝ) : cdf (gaussianReal 0 1) v =
      (∫ x in u..v, gaussianPDFReal 0 1 x) + cdf (gaussianReal 0 1) u := by
    rw [hF, hF, ← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]
    ring
  rw [funext h]
  have hc : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

private theorem hasDerivAt_gaussianPDFReal (u : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-u * gaussianPDFReal 0 1 u) u := by
  have h : gaussianPDFReal 0 1 = fun x => (√(2 * π * 1))⁻¹ * exp (-(x ^ 2) / 2) := by
    rw [gaussianPDFReal_def]
    simp
  rw [h]
  have := ((((hasDerivAt_pow 2 u).neg).div_const 2).exp).const_mul (√(2 * π * 1))⁻¹
  refine this.congr_deriv ?_
  simp
  ring

end Gaussian

/-- The two players win a battlefield with probabilities that sum to one. -/
theorem winProb_neg {T t : ℝ} (ht : t < T) (y : ℝ) :
    winProb T t (-y) = 1 - winProb T t y := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have h : gaussianReal 0 1 = (gaussianReal 0 1).map (fun x : ℝ => -x) := by
    rw [gaussianReal_map_neg, neg_zero]
  have hcdf (u : ℝ) : cdf (gaussianReal 0 1) (-u) = 1 - cdf (gaussianReal 0 1) u := by
    have h₁ : (gaussianReal 0 1).real (Set.Iic (-u)) = (gaussianReal 0 1).real (Set.Ici u) := by
      conv_lhs => rw [h]
      rw [map_measureReal_apply measurable_neg measurableSet_Iic]
      congr 1
      ext x
      simp
    have h₂ : (gaussianReal 0 1).real (Set.Ici u) = (gaussianReal 0 1).real (Set.Iic u)ᶜ := by
      rw [Set.compl_Iic, measureReal_def, measureReal_def, measure_congr Ioi_ae_eq_Ici]
    rw [cdf_eq_real, cdf_eq_real, h₁, h₂, probReal_compl_eq_one_sub measurableSet_Iic]
  simp only [winProb, ht, ite_true, neg_div, hcdf]

/-- A factor of a product solution: it solves the heat equation in one space dimension. -/
private structure IsHeatFactor (T : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  diff : ∀ t < T, ∀ y, DifferentiableAt ℝ (Function.uncurry f) (t, y)
  diff₂ : ∀ t < T, ∀ y, DifferentiableAt ℝ (deriv (f t)) y
  heat : ∀ t < T, ∀ y, deriv (fun τ => f τ y) t + deriv (deriv (f t)) y = 0

private theorem deriv_winProb {T t : ℝ} (ht : t < T) (y : ℝ) :
    HasDerivAt (winProb T t)
      (gaussianPDFReal 0 1 (y / √(2 * (T - t))) / √(2 * (T - t))) y := by
  have h : winProb T t = fun y => cdf (gaussianReal 0 1) (y / √(2 * (T - t))) := by
    funext y
    simp [winProb, ht]
  rw [h]
  refine ((hasDerivAt_cdf _).comp y ((hasDerivAt_id y).div_const _)).congr_deriv ?_
  simp only [id_eq]
  ring

private theorem isHeatFactor_winProb (T : ℝ) : IsHeatFactor T (winProb T) := by
  have hs (t : ℝ) (ht : t < T) : 0 < √(2 * (T - t)) := sqrt_pos.mpr (by linarith)
  have hsd (t : ℝ) (ht : t < T) :
      HasDerivAt (fun τ => √(2 * (T - τ))) (-(1 / √(2 * (T - t)))) t := by
    refine ((((hasDerivAt_id t).const_sub T).const_mul 2).sqrt (by
      simp only [id_eq]; linarith)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hev (t : ℝ) (ht : t < T) : ∀ᶠ τ in 𝓝 t, τ < T := eventually_lt_nhds ht
  refine ⟨fun t ht y => ?_, fun t ht y => ?_, fun t ht y => ?_⟩
  · have h : Function.uncurry (winProb T) =ᶠ[𝓝 (t, y)]
        fun z => cdf (gaussianReal 0 1) (z.2 / √(2 * (T - z.1))) := by
      filter_upwards [(hev t ht).prod_inl_nhds y] with z hz
      simp [Function.uncurry, winProb, hz]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h
    refine (hasDerivAt_cdf _).differentiableAt.comp (t, y) (f := fun z : ℝ × ℝ =>
      z.2 / √(2 * (T - z.1))) ?_
    have h₁ : DifferentiableAt ℝ (fun z : ℝ × ℝ => √(2 * (T - z.1))) (t, y) :=
      (hsd t ht).differentiableAt.comp (t, y) (f := Prod.fst) differentiableAt_fst
    have h₂ : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.2) (t, y) := differentiableAt_snd
    simpa only [div_eq_mul_inv] using h₂.fun_mul (h₁.fun_inv (hs t ht).ne')
  · rw [funext fun y => (deriv_winProb ht y).deriv]
    exact (((hasDerivAt_gaussianPDFReal _).differentiableAt.comp y
      (differentiableAt_id.div_const _))).div_const _
  · have h₁ : HasDerivAt (fun τ => winProb T τ y) (gaussianPDFReal 0 1 (y / √(2 * (T - t))) *
        (y / √(2 * (T - t)) ^ 3)) t := by
      have h : (fun τ => winProb T τ y) =ᶠ[𝓝 t]
          fun τ => cdf (gaussianReal 0 1) (y / √(2 * (T - τ))) := by
        filter_upwards [hev t ht] with τ hτ
        simp [winProb, hτ]
      refine HasDerivAt.congr_of_eventuallyEq ?_ h
      refine ((hasDerivAt_cdf _).comp t ((hasDerivAt_const t y).div (hsd t ht)
        (hs t ht).ne')).congr_deriv ?_
      have := (hs t ht).ne'
      simp only [Pi.div_apply]
      field_simp
      ring
    have h₂ : HasDerivAt (deriv (winProb T t)) (-(y / √(2 * (T - t))) *
        gaussianPDFReal 0 1 (y / √(2 * (T - t))) / √(2 * (T - t)) / √(2 * (T - t))) y := by
      rw [funext fun y => (deriv_winProb ht y).deriv]
      refine (((hasDerivAt_gaussianPDFReal _).comp y
        ((hasDerivAt_id y).div_const _)).div_const _).congr_deriv ?_
      simp only [id_eq]
      ring
    rw [h₁.deriv, h₂.deriv]
    have := (hs t ht).ne'
    field_simp
    ring

private theorem IsHeatFactor.one_sub {T : ℝ} {f : ℝ → ℝ → ℝ} (h : IsHeatFactor T f) :
    IsHeatFactor T fun t y => 1 - f t y := by
  have hd (t : ℝ) : deriv (fun y => 1 - f t y) = fun y => -deriv (f t) y :=
    funext fun y => deriv_const_sub 1
  refine ⟨fun t ht y => (h.diff t ht y).const_sub 1, fun t ht y => ?_, fun t ht y => ?_⟩
  · rw [hd]
    exact (h.diff₂ t ht y).neg
  · rw [hd, deriv_const_sub, deriv.fun_neg]
    linear_combination -h.heat t ht y

omit [Fintype ι] [DecidableEq ι] in
private theorem differentiableAt_factor [Finite ι] {T t : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsHeatFactor T f)
    (ht : t < T) (y : ι → ℝ) (i : ι) :
    DifferentiableAt ℝ (fun z : ℝ × (ι → ℝ) => f z.1 (z.2 i)) (t, y) :=
  have := Fintype.ofFinite ι
  (hf.diff t ht (y i)).comp (t, y) (f := fun z : ℝ × (ι → ℝ) => (z.1, z.2 i)) (by fun_prop)

omit [DecidableEq ι] in
private theorem differentiableAt_prod {T t : ℝ} {F : ι → ℝ → ℝ → ℝ}
    (hF : ∀ i, IsHeatFactor T (F i)) (ht : t < T) (y : ι → ℝ) :
    DifferentiableAt ℝ (fun z : ℝ × (ι → ℝ) => ∏ i, F i z.1 (z.2 i)) (t, y) := by
  classical
  exact (HasFDerivAt.finsetProd fun i _ =>
    (differentiableAt_factor (hF i) ht y i).hasFDerivAt).differentiableAt

/-- A product of one-dimensional solutions solves the heat equation. -/
private theorem solvesHeat_prod {T : ℝ} {F : ι → ℝ → ℝ → ℝ} (hF : ∀ i, IsHeatFactor T (F i)) :
    SolvesHeat T fun z : ℝ × (ι → ℝ) => ∏ i, F i z.1 (z.2 i) := by
  have hline (t : ℝ) (y : ι → ℝ) (i : ι) :
      (fun r : ℝ => ∏ j, F j t ((y + r • (Pi.single i 1 : ι → ℝ)) j)) =
        fun r => F i t (y i + r) * ∏ j ∈ univ.erase i, F j t (y j) := by
    funext r
    rw [← mul_prod_erase univ _ (mem_univ i)]
    congr 1
    · simp
    · refine prod_congr rfl fun j hj => ?_
      simp [Pi.single_eq_of_ne (ne_of_mem_erase hj)]
  have hderiv (t : ℝ) (y : ι → ℝ) (i : ι) :
      deriv (fun r : ℝ => F i t (y i + r) * ∏ j ∈ univ.erase i, F j t (y j)) =
        fun r => deriv (F i t) (y i + r) * ∏ j ∈ univ.erase i, F j t (y j) := by
    funext r
    rw [deriv_mul_const_field, deriv_comp_const_add]
  refine ⟨fun t ht y => differentiableAt_prod hF ht.2 y, fun t ht y i => ?_, fun t ht y => ?_⟩
  · simp only [hline, hderiv]
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.comp (0 : ℝ) (by simpa using (hF i).diff₂ t ht.2 (y i))
      (differentiableAt_id.const_add (y i))
  · have htime : fderiv ℝ (fun z : ℝ × (ι → ℝ) => ∏ i, F i z.1 (z.2 i)) (t, y) (1, 0) =
        ∑ i, (∏ j ∈ univ.erase i, F j t (y j)) * deriv (fun τ => F i τ (y i)) t := by
      have h₁ : HasDerivAt (fun τ : ℝ => (τ, y)) ((1 : ℝ), (0 : ι → ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      have h₂ := (differentiableAt_prod hF ht.2 y).hasFDerivAt.comp_hasDerivAt t h₁
      have h₃ : HasDerivAt (fun τ => ∏ i, F i τ (y i))
          (∑ i, (∏ j ∈ univ.erase i, F j t (y j)) • deriv (fun τ => F i τ (y i)) t) t := by
        refine HasDerivAt.fun_finsetProd fun i _ => ?_
        exact (((differentiableAt_factor (hF i) ht.2 y i).hasFDerivAt.comp_hasDerivAt t
          h₁).differentiableAt).hasDerivAt
      exact h₂.unique h₃
    have hspace (i : ι) : iteratedDeriv 2
        (fun r : ℝ => ∏ j, F j t ((y + r • (Pi.single i 1 : ι → ℝ)) j)) 0 =
          (∏ j ∈ univ.erase i, F j t (y j)) * deriv (deriv (F i t)) (y i) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hline, hderiv, deriv_mul_const_field,
        deriv_comp_const_add, add_zero, mul_comm]
    rw [htime]
    simp only [hspace]
    rw [← sum_add_distrib]
    exact sum_eq_zero fun i _ => by rw [← mul_add, (hF i).heat t ht.2, mul_zero]

/-- Sums of solutions with constant factors solve the heat equation. -/
theorem SolvesHeat.sum {κ : Type*} {T : ℝ} (s : Finset κ) (c : κ → ℝ)
    {w : κ → ℝ × (ι → ℝ) → ℝ} (hw : ∀ k ∈ s, SolvesHeat T (w k)) :
    SolvesHeat T fun z => ∑ k ∈ s, c k * w k z := by
  have hline (t : ℝ) (ht : t ∈ Set.Ioo 0 T) (y : ι → ℝ) (i : ι) (k : κ) (hk : k ∈ s) (r : ℝ) :
      DifferentiableAt ℝ (fun r : ℝ => w k (t, y + r • Pi.single i 1)) r :=
    ((hw k hk).differentiableAt t ht _).comp r
      (f := fun r : ℝ => (t, y + r • (Pi.single i 1 : ι → ℝ))) (by fun_prop)
  have hderiv (t : ℝ) (ht : t ∈ Set.Ioo 0 T) (y : ι → ℝ) (i : ι) :
      deriv (fun r : ℝ => ∑ k ∈ s, c k * w k (t, y + r • Pi.single i 1)) =
        fun r => ∑ k ∈ s, c k * deriv (fun r : ℝ => w k (t, y + r • Pi.single i 1)) r := by
    funext r
    rw [deriv_fun_sum fun k hk => (hline t ht y i k hk r).const_mul _]
    exact sum_congr rfl fun k _ => deriv_const_mul_field _
  refine ⟨fun t ht y => ?_, fun t ht y i => ?_, fun t ht y => ?_⟩
  · exact DifferentiableAt.fun_sum fun k hk => ((hw k hk).differentiableAt t ht y).const_mul _
  · rw [hderiv t ht]
    exact DifferentiableAt.fun_sum fun k hk =>
      ((hw k hk).differentiableAt_deriv t ht y i).const_mul _
  · have h₁ : fderiv ℝ (fun z => ∑ k ∈ s, c k * w k z) (t, y) (1, 0) =
        ∑ k ∈ s, c k * fderiv ℝ (w k) (t, y) (1, 0) := by
      rw [(HasFDerivAt.fun_sum fun k hk =>
        ((hw k hk).differentiableAt t ht y).hasFDerivAt.const_mul (c k)).fderiv]
      simp
    have h₂ (i : ι) : iteratedDeriv 2
        (fun r : ℝ => ∑ k ∈ s, c k * w k (t, y + r • Pi.single i 1)) 0 =
          ∑ k ∈ s, c k * iteratedDeriv 2 (fun r : ℝ => w k (t, y + r • Pi.single i 1)) 0 := by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      rw [hderiv t ht, deriv_fun_sum fun k hk =>
        ((hw k hk).differentiableAt_deriv t ht y i).const_mul _]
      exact sum_congr rfl fun k _ => deriv_const_mul_field _
    simp only [h₁, h₂]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_eq_zero fun k hk => ?_
    rw [← mul_sum, ← mul_add, (hw k hk).heat t ht y, mul_zero]

omit [Fintype ι] in
private theorem isHeatFactor_ite (T : ℝ) (S : Finset ι) (i : ι) : IsHeatFactor T fun t y =>
    if i ∈ S then winProb T t y else 1 - winProb T t y := by
  by_cases hi : i ∈ S
  · simpa only [hi, ite_true] using isHeatFactor_winProb T
  · simpa only [hi, ite_false] using (isHeatFactor_winProb T).one_sub

/-- The mean payoff without actions is differentiable at all times before the end. -/
theorem differentiableAt_winValue {T t : ℝ} (ht : t < T) (ψ : Finset ι → ℝ) (y : ι → ℝ) :
    DifferentiableAt ℝ (winValue T ψ) (t, y) :=
  DifferentiableAt.fun_sum fun S _ =>
    (differentiableAt_prod (isHeatFactor_ite T S) ht y).const_mul (ψ S)

/-- **An explicit solution of the heat equation.** The mean payoff without actions solves the
backward heat equation, for every function `ψ` of the set of battlefields won.

Reference: Hazzami, thesis (2026), §2.4. -/
theorem solvesHeat_winValue (T : ℝ) (ψ : Finset ι → ℝ) : SolvesHeat T (winValue T ψ) :=
  SolvesHeat.sum univ ψ fun S _ => solvesHeat_prod (isHeatFactor_ite T S)

/-- At the end, the value is the payoff. -/
theorem winValue_self (T : ℝ) (ψ : Finset ι → ℝ) (y : ι → ℝ) :
    winValue T ψ (T, y) = winPayoff ψ y := by
  classical
  have h (S : Finset ι) : winLaw T T y S = if S = univ.filter fun i => 0 < y i then 1 else 0 := by
    split_ifs with hS
    · subst hS
      refine prod_eq_one fun i _ => ?_
      by_cases hi : 0 < y i <;> simp [winProb, hi]
    · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ 0 < y i) := by
        by_contra! hc
        exact hS (by ext i; simp [hc i])
      refine prod_eq_zero (mem_univ i) ?_
      by_cases h₁ : i ∈ S <;> by_cases h₂ : 0 < y i <;> simp_all [winProb]
  simp only [winValue, h, winPayoff, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- The value as a function of one battlefield: the maximizer gets `ψ (S ∪ {i})` if they win
battlefield `i` in addition to the set `S`, and `ψ S` if not. -/
theorem winValue_eq_sum_erase (T : ℝ) (ψ : Finset ι → ℝ) (t : ℝ) (y : ι → ℝ) (i : ι) :
    winValue T ψ (t, y) = ∑ S ∈ (univ.erase i).powerset,
      (ψ S + (ψ (insert i S) - ψ S) * winProb T t (y i)) *
        ∏ j ∈ univ.erase i, if j ∈ S then winProb T t (y j) else 1 - winProb T t (y j) := by
  have huniv : (univ : Finset (Finset ι)) = (insert i (univ.erase i)).powerset := by
    rw [insert_erase (mem_univ i), powerset_univ]
  rw [winValue, huniv, sum_powerset_insert (notMem_erase i univ), ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := fun h => notMem_erase i univ (mem_powerset.mp hS h)
  have h₁ : ∏ j ∈ univ.erase i, (if j ∈ insert i S then winProb T t (y j)
      else 1 - winProb T t (y j)) =
        ∏ j ∈ univ.erase i, if j ∈ S then winProb T t (y j) else 1 - winProb T t (y j) :=
    prod_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
  simp only [winLaw]
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), h₁]
  simp only [hi, mem_insert_self, ite_true, ite_false]
  ring

/-- **The gain from more resources on a battlefield.** It is the density of the difference at the
level zero, times the mean of the gain `ψ (S ∪ {i}) - ψ S`, where `S` is the set of the other
battlefields won. With equal budgets, both players use the battlefield with the largest gain.

Reference: Hazzami, thesis (2026), §2.4. -/
theorem gradient_winValue {T t : ℝ} (ht : t < T) (ψ : Finset ι → ℝ) (y : ι → ℝ)
    (i : ι) :
    gradient (winValue T ψ) t y i =
      gaussianPDFReal 0 1 (y i / √(2 * (T - t))) / √(2 * (T - t)) *
        ∑ S ∈ (univ.erase i).powerset, (ψ (insert i S) - ψ S) *
          ∏ j ∈ univ.erase i, if j ∈ S then winProb T t (y j) else 1 - winProb T t (y j) := by
  have hline : HasDerivAt (fun r : ℝ => (t, y + r • (Pi.single i 1 : ι → ℝ)))
      ((0 : ℝ), (Pi.single i 1 : ι → ℝ)) 0 := by
    have h : HasDerivAt (fun r : ℝ => y + r • (Pi.single i 1 : ι → ℝ)) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : ι → ℝ)).const_add y
    exact (hasDerivAt_const (0 : ℝ) t).prodMk h
  have hw : HasFDerivAt (winValue T ψ) (fderiv ℝ (winValue T ψ) (t, y))
      (t, y + (0 : ℝ) • (Pi.single i 1 : ι → ℝ)) := by
    simpa using (differentiableAt_winValue ht ψ y).hasFDerivAt
  have h₁ := hw.comp_hasDerivAt 0 hline
  have h₂ : winValue T ψ ∘ (fun r : ℝ => (t, y + r • (Pi.single i 1 : ι → ℝ))) = fun r =>
      ∑ S ∈ (univ.erase i).powerset, (ψ S + (ψ (insert i S) - ψ S) * winProb T t (y i + r)) *
        ∏ j ∈ univ.erase i, if j ∈ S then winProb T t (y j) else 1 - winProb T t (y j) := by
    funext r
    rw [Function.comp_apply, winValue_eq_sum_erase T ψ t _ i]
    refine sum_congr rfl fun S _ => ?_
    congr 1
    · simp
    · refine prod_congr rfl fun j hj => ?_
      simp [Pi.single_eq_of_ne (ne_of_mem_erase hj)]
  rw [h₂] at h₁
  have h₃ : HasDerivAt (fun r : ℝ => winProb T t (y i + r))
      (gaussianPDFReal 0 1 (y i / √(2 * (T - t))) / √(2 * (T - t))) 0 := by
    have := (show HasDerivAt (winProb T t) _ (y i + 0) from
      (add_zero (y i)).symm ▸ deriv_winProb ht (y i)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add (y i))
    simpa [Function.comp_def] using this
  have h₄ := HasDerivAt.fun_sum (u := (univ.erase i).powerset) fun S _ =>
    ((h₃.const_mul (ψ (insert i S) - ψ S)).const_add (ψ S)).mul_const
      (∏ j ∈ univ.erase i, if j ∈ S then winProb T t (y j) else 1 - winProb T t (y j))
  rw [gradient, h₁.unique h₄, mul_sum]
  exact sum_congr rfl fun S _ => by ring

/-- The value converges to the payoff at the end, except where a battlefield is tied. -/
theorem tendsto_winValue (T : ℝ) (ψ : Finset ι → ℝ) {y : ι → ℝ} (hy : ∀ i, y i ≠ 0) :
    Tendsto (fun t => winValue T ψ (t, y)) (𝓝[<] T) (𝓝 (winPayoff ψ y)) := by
  have hs : Tendsto (fun t => (√(2 * (T - t)))⁻¹) (𝓝[<] T) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have : Continuous fun t => √(2 * (T - t)) := by fun_prop
      simpa using (this.tendsto T).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sqrt_pos.mpr (by linarith [Set.mem_Iio.mp ht])
  have hp (i : ι) : Tendsto (fun t => winProb T t (y i)) (𝓝[<] T) (𝓝 (winProb T T (y i))) := by
    have h : (fun t => cdf (gaussianReal 0 1) (y i * (√(2 * (T - t)))⁻¹)) =ᶠ[𝓝[<] T]
        fun t => winProb T t (y i) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [winProb, Set.mem_Iio.mp ht, div_eq_mul_inv]
    refine Tendsto.congr' h ?_
    rcases lt_or_gt_of_ne (hy i) with hi | hi
    · simpa [winProb, hi.not_gt, Function.comp_def] using
        (tendsto_cdf_atBot (gaussianReal 0 1)).comp (hs.const_mul_atTop_of_neg hi)
    · simpa [winProb, hi, Function.comp_def] using
        (tendsto_cdf_atTop (gaussianReal 0 1)).comp (hs.const_mul_atTop hi)
  rw [← winValue_self T ψ y]
  refine tendsto_finsetSum _ fun S _ => Tendsto.const_mul _ (tendsto_finsetProd _ fun i _ => ?_)
  by_cases hi : i ∈ S
  · simpa only [hi, ite_true] using hp i
  · simpa only [hi, ite_false] using (hp i).const_sub 1

end

end GameTheoryLib.BlottoDiffusion
