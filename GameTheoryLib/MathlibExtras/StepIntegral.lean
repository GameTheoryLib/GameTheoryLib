module

public import GameTheoryLib.MathlibExtras.StochasticIntegral
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The stochastic integral of step processes

This file constructs a `StochasticIntegral` without any assumption. The integrands change only at
the times `τ 0 ≤ τ 1 ≤ ... ≤ τ n`. The value on each interval depends on the past and is bounded.
The integral is a finite sum. The increments of the noise are normal and independent of the past.

* `GaussianSteps`: the properties of the increments of the noise.
* `GaussianSteps.stochasticIntegral`: the integral.
* `gaussianSteps_brownian`: the increments of independent Brownian motions have these properties.

So the theorem of Girsanov holds for Brownian motion and drifts that change at finitely many times.

Reference: Karatzas & Shreve, *Brownian Motion and Stochastic Calculus* (2nd ed., 1991), §§3.2, 3.5.
-/

namespace GameTheoryLib.MathlibExtras

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal NNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]

/-- The increments `X k` of a noise between the times `τ k` and `τ (k + 1)`. The σ-algebra `𝒢 k`
contains the past of the time `τ k`. The increment is independent of the past, and it has the
exponential moments of a normal law with the variance `τ (k + 1) - τ k` in each direction. -/
structure GaussianSteps (P : Measure Ω) (τ : ℕ → ℝ) (𝒢 : Filtration ℕ mΩ)
    (X : ℕ → Ω → ι → ℝ) : Prop where
  /-- The times are ordered. -/
  monotone : Monotone τ
  /-- The first time is zero. -/
  zero : τ 0 = 0
  /-- The increment belongs to the past of the next time. -/
  measurable : ∀ k, Measurable[𝒢 (k + 1)] (X k)
  /-- The increment is independent of the past. -/
  indep : ∀ k, Indep (𝒢 k) (MeasurableSpace.comap (X k) inferInstance) P
  /-- The exponential moments. -/
  integral_exp : ∀ k c, ∫ ω, Real.exp (c ⬝ᵥ X k ω) ∂P =
    Real.exp ((τ (k + 1) - τ k) * (c ⬝ᵥ c) / 2)

/-- The processes that are constant between the times of the grid, bounded, and known at the start
of each interval. -/
def stepIntegrands (τ : ℕ → ℝ) (𝒢 : Filtration ℕ mΩ) (n : ℕ) (ι : Type*) :
    Submodule ℝ (ℝ → Ω → ι → ℝ) where
  carrier := {z | ∀ k < n, Measurable[𝒢 k] (z (τ k)) ∧ (∃ C, ∀ ω i, |z (τ k) ω i| ≤ C) ∧
    ∀ t ∈ Ico (τ k) (τ (k + 1)), z t = z (τ k)}
  add_mem' {y z} hy hz k hk := by
    obtain ⟨h₁, ⟨C, hC⟩, h₂⟩ := hy k hk
    obtain ⟨h₃, ⟨D, hD⟩, h₄⟩ := hz k hk
    refine ⟨h₁.add h₃, ⟨C + D, fun ω i => ?_⟩, fun t ht => ?_⟩
    · exact (abs_add_le _ _).trans (add_le_add (hC ω i) (hD ω i))
    · simp only [Pi.add_apply, h₂ t ht, h₄ t ht]
  zero_mem' k _ := ⟨measurable_const, ⟨0, by simp⟩, by simp⟩
  smul_mem' c z hz k hk := by
    obtain ⟨h₁, ⟨C, hC⟩, h₂⟩ := hz k hk
    refine ⟨h₁.const_smul c, ⟨|c| * C, fun ω i => ?_⟩, fun t ht => ?_⟩
    · simpa [abs_mul] using mul_le_mul_of_nonneg_left (hC ω i) (abs_nonneg c)
    · simp only [Pi.smul_apply, h₂ t ht]

namespace GaussianSteps

variable {P : Measure Ω} {τ : ℕ → ℝ} {𝒢 : Filtration ℕ mΩ} {X : ℕ → Ω → ι → ℝ}

/-- One step: the factor of the new increment has the mean one, also after a product with a function
of the past. -/
theorem lintegral_mul_exp (h : GaussianSteps P τ 𝒢 X) [IsProbabilityMeasure P] (k : ℕ)
    {A : Ω → ℝ≥0∞} (hA : Measurable[𝒢 k] A) {Z : Ω → ι → ℝ} (hZ : Measurable[𝒢 k] Z) :
    ∫⁻ ω, A ω * ENNReal.ofReal
      (Real.exp (Z ω ⬝ᵥ X k ω - (τ (k + 1) - τ k) * (Z ω ⬝ᵥ Z ω) / 2)) ∂P = ∫⁻ ω, A ω ∂P := by
  have hAZ : Measurable[𝒢 k] fun ω => (A ω, Z ω) := hA.prodMk hZ
  have hAZ' : Measurable fun ω => (A ω, Z ω) := hAZ.mono (𝒢.le k) le_rfl
  have hX : Measurable (X k) := (h.measurable k).mono (𝒢.le _) le_rfl
  have hind : IndepFun (fun ω => (A ω, Z ω)) (X k) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (h.indep k) hAZ.comap_le
  let F : (ℝ≥0∞ × (ι → ℝ)) × (ι → ℝ) → ℝ≥0∞ := fun p => p.1.1 * ENNReal.ofReal
    (Real.exp (p.1.2 ⬝ᵥ p.2 - (τ (k + 1) - τ k) * (p.1.2 ⬝ᵥ p.1.2) / 2))
  have hF : Measurable F := by
    simp only [F, dotProduct]
    fun_prop
  have hone (c : ι → ℝ) : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (c ⬝ᵥ X k ω - (τ (k + 1) - τ k) * (c ⬝ᵥ c) / 2)) ∂P = 1 := by
    have hi : Integrable (fun ω => Real.exp (c ⬝ᵥ X k ω)) P := not_not.mp fun hn =>
      (Real.exp_pos _).ne ((integral_undef hn).symm.trans (h.integral_exp k c))
    simp only [Real.exp_sub]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (ae_of_all _ fun ω => by positivity), integral_div, h.integral_exp,
      div_self (Real.exp_pos _).ne', ENNReal.ofReal_one]
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hAZ'.aemeasurable hX.aemeasurable).mp hind
  calc _ = ∫⁻ p, F p ∂P.map fun ω => ((A ω, Z ω), X k ω) :=
        (lintegral_map hF (hAZ'.prodMk hX)).symm
    _ = ∫⁻ q, ∫⁻ x, F (q, x) ∂P.map (X k) ∂P.map fun ω => (A ω, Z ω) := by
        rw [hprod, lintegral_prod _ hF.aemeasurable]
    _ = ∫⁻ q, q.1 ∂P.map fun ω => (A ω, Z ω) := by
        refine lintegral_congr fun q => ?_
        rw [lintegral_map (f := fun x => F (q, x)) (hF.comp measurable_prodMk_left) hX]
        simp only [F]
        rw [lintegral_const_mul _ (by simp only [dotProduct]; fun_prop), hone, mul_one]
    _ = _ := lintegral_map measurable_fst hAZ'

variable {n : ℕ} {z : ℝ → Ω → ι → ℝ}

/-- On each interval of the grid, a step process does not change, except at the last time. -/
private theorem ae_eq_left (h : GaussianSteps P τ 𝒢 X) (hz : z ∈ stepIntegrands τ 𝒢 n ι) {k : ℕ}
    (hk : k < n) (ω : Ω) :
    ∀ᵐ t, t ∈ uIoc (τ k) (τ (k + 1)) → z t ω = z (τ k) ω := by
  filter_upwards [Measure.ae_ne volume (τ (k + 1))] with t hne ht
  rw [uIoc_of_le (h.monotone k.le_succ)] at ht
  rw [(hz k hk).2.2 t ⟨ht.1.le, lt_of_le_of_ne ht.2 hne⟩]

private theorem intervalIntegrable_step (h : GaussianSteps P τ 𝒢 X)
    (hz : z ∈ stepIntegrands τ 𝒢 n ι) (φ : (ι → ℝ) → ℝ) (ω : Ω) {k : ℕ} (hk : k < n) :
    IntervalIntegrable (fun t => φ (z t ω)) volume (τ k) (τ (k + 1)) :=
  (intervalIntegrable_const (c := φ (z (τ k) ω))).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr
      ((h.ae_eq_left hz hk ω).mono fun t h₁ h₂ => by simp only [h₁ h₂]))

private theorem intervalIntegrable_comp (h : GaussianSteps P τ 𝒢 X)
    (hz : z ∈ stepIntegrands τ 𝒢 n ι) (φ : (ι → ℝ) → ℝ) (ω : Ω) :
    IntervalIntegrable (fun t => φ (z t ω)) volume 0 (τ n) :=
  h.zero ▸ IntervalIntegrable.trans_iterate fun _ hk => h.intervalIntegrable_step hz φ ω hk

/-- The energy of a step process is a finite sum. -/
theorem bracket_eq_sum (h : GaussianSteps P τ 𝒢 X) (hz : z ∈ stepIntegrands τ 𝒢 n ι) (ω : Ω) :
    StochasticIntegral.bracket (τ n) z z ω =
      ∑ k ∈ Finset.range n, (τ (k + 1) - τ k) * (z (τ k) ω ⬝ᵥ z (τ k) ω) := by
  rw [StochasticIntegral.bracket, ← h.zero,
    ← intervalIntegral.sum_integral_adjacent_intervals (a := τ) fun _ hk =>
      h.intervalIntegrable_step hz (fun v => v ⬝ᵥ v) ω hk]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_congr_ae ((h.ae_eq_left hz (Finset.mem_range.mp hk) ω).mono
    fun t h₁ h₂ => by rw [h₁ h₂]), intervalIntegral.integral_const, smul_eq_mul]

/-- The integral of a step process is measurable. -/
theorem measurable_sum (h : GaussianSteps P τ 𝒢 X) (hz : z ∈ stepIntegrands τ 𝒢 n ι) :
    Measurable fun ω => ∑ k ∈ Finset.range n, z (τ k) ω ⬝ᵥ X k ω := by
  refine Finset.measurable_fun_sum _ fun k hk => ?_
  have h₁ : Measurable (z (τ k)) := (hz k (Finset.mem_range.mp hk)).1.mono (𝒢.le _) le_rfl
  have h₂ : Measurable (X k) := (h.measurable k).mono (𝒢.le _) le_rfl
  simp only [dotProduct]
  fun_prop

/-- The energy of a step process is measurable. -/
theorem measurable_bracket (h : GaussianSteps P τ 𝒢 X)
    (hz : z ∈ stepIntegrands τ 𝒢 n ι) : Measurable (StochasticIntegral.bracket (τ n) z z) := by
  rw [funext (h.bracket_eq_sum hz)]
  refine Finset.measurable_fun_sum _ fun k hk => ?_
  have h₁ : Measurable (z (τ k)) := (hz k (Finset.mem_range.mp hk)).1.mono (𝒢.le _) le_rfl
  simp only [dotProduct]
  fun_prop

/-- The exponentials of step processes have the mean one. -/
theorem lintegral_exp_sum (h : GaussianSteps P τ 𝒢 X) [IsProbabilityMeasure P] {Z : ℕ → Ω → ι → ℝ}
    (n : ℕ) (hZ : ∀ k < n, Measurable[𝒢 k] (Z k)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range n,
      (Z k ω ⬝ᵥ X k ω - (τ (k + 1) - τ k) * (Z k ω ⬝ᵥ Z k ω) / 2))) ∂P = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmeas : Measurable[𝒢 n] fun ω => ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range n,
        (Z k ω ⬝ᵥ X k ω - (τ (k + 1) - τ k) * (Z k ω ⬝ᵥ Z k ω) / 2))) := by
      refine (Real.measurable_exp.comp (Finset.measurable_fun_sum _ fun k hk => ?_)).ennreal_ofReal
      have hk := Finset.mem_range.mp hk
      have h₁ : Measurable[𝒢 n] (Z k) := (hZ k (hk.trans n.lt_succ_self)).mono (𝒢.mono hk.le) le_rfl
      have h₂ : Measurable[𝒢 n] (X k) := (h.measurable k).mono (𝒢.mono hk) le_rfl
      simp only [dotProduct]
      fun_prop
    simp only [Finset.sum_range_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [h.lintegral_mul_exp n hmeas (hZ n n.lt_succ_self)]
    exact ih fun k hk => hZ k (hk.trans n.lt_succ_self)

/-- **The stochastic integral of step processes.** It is a finite sum, and it has all properties in
`StochasticIntegral`. -/
noncomputable def stochasticIntegral (h : GaussianSteps P τ 𝒢 X) [IsProbabilityMeasure P] (n : ℕ) :
    StochasticIntegral P (τ n) ι where
  horizon_nonneg := h.zero.symm.trans_le (h.monotone n.zero_le)
  integrands := stepIntegrands τ 𝒢 n ι
  integral z ω := ∑ k ∈ Finset.range n, z (τ k) ω ⬝ᵥ X k ω
  aemeasurable_integral z hz := (h.measurable_sum hz).aemeasurable
  integral_add y _ z _ := ae_of_all _ fun ω => by
    simp [add_dotProduct, Finset.sum_add_distrib]
  integral_smul c z _ := ae_of_all _ fun ω => by
    simp [smul_dotProduct, Finset.mul_sum]
  memLp z hz := ae_of_all _ fun ω i => by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact (intervalIntegrable_iff.mp
        (h.intervalIntegrable_comp hz (fun v => v i) ω)).aestronglyMeasurable
    · exact intervalIntegrable_iff.mp (h.intervalIntegrable_comp hz (fun v => v i ^ 2) ω)
  aemeasurable_bracket z hz := (h.measurable_bracket hz).aemeasurable
  bracket_le z hz := by
    have hk (k : ℕ) (hk : k ∈ Finset.range n) :
        ∃ C, ∀ ω, (τ (k + 1) - τ k) * (z (τ k) ω ⬝ᵥ z (τ k) ω) ≤ C := by
      obtain ⟨C, hC⟩ := (hz k (Finset.mem_range.mp hk)).2.1
      refine ⟨(τ (k + 1) - τ k) * ∑ _i : ι, C ^ 2, fun ω => ?_⟩
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
        (sub_nonneg.mpr (h.monotone k.le_succ))
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC ω i) 2
    choose! C hC using hk
    refine ⟨∑ k ∈ Finset.range n, C k, ae_of_all _ fun ω => ?_⟩
    rw [h.bracket_eq_sum hz]
    exact Finset.sum_le_sum fun k hk => hC k hk ω
  integral_exp z hz := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (Real.exp_pos _).le)]
    · have := h.lintegral_exp_sum (Z := fun k => z (τ k)) n fun k hk => (hz k hk).1
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← h.bracket_eq_sum hz] at this
      rw [this, ENNReal.toReal_one]
    · exact ((h.measurable_sum hz).sub
        ((h.measurable_bracket hz).div_const 2)).exp.aestronglyMeasurable

end GaussianSteps

section Brownian

variable {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ} {τ : ℕ → ℝ≥0}

/-- The past of the noise at the times of a grid. -/
def pastFiltration (hB : ∀ i t, Measurable (B i t)) (hτ : Monotone τ) : Filtration ℕ mΩ where
  seq k := ⨆ (i : ι) (s : Iic (τ k)), MeasurableSpace.comap (B i s) inferInstance
  mono' _ l hkl := iSup_mono fun _ => iSup_le fun s =>
    le_iSup_of_le (⟨s, s.2.trans (hτ hkl)⟩ : Iic (τ l)) le_rfl
  le' _ := iSup₂_le fun i s => (hB i s).comap_le

omit [Fintype ι] in
theorem measurable_pastFiltration (hB : ∀ i t, Measurable (B i t)) (hτ : Monotone τ) (i : ι)
    {k : ℕ} {s : ℝ≥0} (hs : s ≤ τ k) : Measurable[pastFiltration hB hτ k] (B i s) :=
  Measurable.of_comap_le (le_iSup₂_of_le i (⟨s, hs⟩ : Iic (τ k)) le_rfl)

-- The path before the time `t₀` (for `false`) and the path after it (for `true`).
private def splitPath (t₀ : ℝ≥0) (b : Bool) (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  if b then f (t₀ + s) - f t₀ else f (min s t₀)

private theorem measurable_splitPath (t₀ : ℝ≥0) (b : Bool) : Measurable (splitPath t₀ b) := by
  refine Measurable.of_eval fun s => ?_
  cases b <;> simp only [splitPath, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

omit [Fintype ι] in
private theorem iIndepFun_splitPath (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hmeas : ∀ i t, Measurable (B i t)) (hind : iIndepFun (fun i ω t => B i t ω) P) (t₀ : ℝ≥0) :
    iIndepFun (fun (p : ι × Bool) ω => splitPath t₀ p.2 (fun t => B p.1 t ω)) P := by
  have hpath (i : ι) : Measurable fun ω t => B i t ω := Measurable.of_eval (hmeas i)
  refine iIndepFun_uncurry' (X := fun i b ω => splitPath t₀ b fun t => B i t ω)
    (fun i b => (measurable_splitPath t₀ b).comp (hpath i)) ?_ fun i => ?_
  · exact hind.comp (fun _ f b => splitPath t₀ b f)
      fun _ => Measurable.of_eval (measurable_splitPath t₀)
  · have h := ((hB i).indepFun_shift t₀).comp (φ := id)
      (ψ := fun (f : Iic t₀ → ℝ) (s : ℝ≥0) => f ⟨min s t₀, min_le_right _ _⟩) measurable_id
      (Measurable.of_eval fun s => measurable_pi_apply _)
    have hP := hind.isProbabilityMeasure
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s hs
    have h' := (indepFun_iff_measure_inter_preimage_eq_mul.mp h) (s true) (s false)
    have hS : ∀ S : Finset Bool, S = ∅ ∨ S = {true} ∨ S = {false} ∨ S = {true, false} := by
      decide
    rcases hS S with rfl | rfl | rfl | rfl
    · simp
    · simp only [Finset.mem_singleton, iInter_iInter_eq_left, Finset.prod_singleton]
    · simp only [Finset.mem_singleton, iInter_iInter_eq_left, Finset.prod_singleton]
    · rw [Finset.prod_pair (by decide), Finset.set_biInter_insert, Finset.set_biInter_singleton]
      exact h' (hs true (by simp)) (hs false (by simp))

/-- **Brownian motion.** The increments of finitely many independent Brownian motions have the
properties that the step integral needs. -/
theorem gaussianSteps_brownian (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hmeas : ∀ i t, Measurable (B i t)) (hind : iIndepFun (fun i ω t => B i t ω) P)
    (hτ : Monotone τ) (h₀ : τ 0 = 0) :
    GaussianSteps P (fun k => (τ k : ℝ)) (pastFiltration hmeas hτ)
      (fun k ω i => B i (τ (k + 1)) ω - B i (τ k) ω) where
  monotone := fun _ _ h => NNReal.coe_le_coe.mpr (hτ h)
  zero := by simp [h₀]
  measurable k := (@measurable_pi_iff _ _ _ (_) _ _).mpr fun i =>
    (measurable_pastFiltration hmeas hτ i le_rfl).sub
      ((measurable_pastFiltration hmeas hτ i le_rfl).mono
        ((pastFiltration hmeas hτ).mono k.le_succ) le_rfl)
  indep k := by
    have h := iIndepFun_splitPath hB hmeas hind (τ k)
    let m (p : ι × Bool) : MeasurableSpace Ω := MeasurableSpace.comap
      (fun ω => splitPath (τ k) p.2 (fun t => B p.1 t ω)) inferInstance
    have hm (p : ι × Bool) : m p ≤ mΩ := ((measurable_splitPath (τ k) p.2).comp
      (Measurable.of_eval (hmeas p.1))).comap_le
    have hS := indep_iSup_of_disjoint (m := m) hm h
      (S := {p | p.2 = false}) (T := {p | p.2 = true})
      (disjoint_left.mpr fun p (h₁ : p.2 = false) (h₂ : p.2 = true) => by simp [h₁] at h₂)
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hS ?_) ?_
    · refine Measurable.comap_le ((@measurable_pi_iff _ _ _ (_) _ _).mpr fun i => ?_)
      refine Measurable.mono (?_ : Measurable[m (i, true)] _)
        (le_iSup₂_of_le (i, true) rfl le_rfl) le_rfl
      have h₁ := (measurable_pi_apply (τ (k + 1) - τ k)).comp (comap_measurable
        (fun ω => splitPath (τ k) true (fun t => B i t ω)))
      have h₂ : τ k + (τ (k + 1) - τ k) = τ (k + 1) := add_tsub_cancel_of_le (hτ k.le_succ)
      simpa only [Function.comp_def, splitPath, ite_true, h₂] using h₁
    · refine iSup₂_le fun i s => ?_
      refine le_trans ?_ (le_iSup₂_of_le (i, false) rfl le_rfl)
      refine Measurable.comap_le (?_ : Measurable[m (i, false)] _)
      have h₁ := (measurable_pi_apply (s : ℝ≥0)).comp (comap_measurable
        (fun ω => splitPath (τ k) false (fun t => B i t ω)))
      simpa only [Function.comp_def, splitPath, Bool.false_eq_true, ite_false,
        min_eq_left (show (s : ℝ≥0) ≤ τ k from s.2)] using h₁
  integral_exp k c := by
    have hd : iIndepFun (fun i ω => c i * (B i (τ (k + 1)) ω - B i (τ k) ω)) P :=
      hind.comp (fun i (f : ℝ≥0 → ℝ) => c i * (f (τ (k + 1)) - f (τ k))) fun i => by fun_prop
    have hm := hd.mgf_sum (t := 1) (fun i => ((hmeas i _).sub (hmeas i _)).const_mul (c i))
      Finset.univ
    have hle : τ k ≤ τ (k + 1) := hτ k.le_succ
    have hi (i : ι) : mgf (fun ω => c i * (B i (τ (k + 1)) ω - B i (τ k) ω)) P 1 =
        Real.exp ((τ (k + 1) - τ k) * (c i * c i) / 2) := by
      have h := (hB i).hasLaw_sub (τ (k + 1)) (τ k)
      have h' := mgf_gaussianReal h (c i * 1)
      rw [← mgf_const_mul] at h'
      refine h'.trans ?_
      congr 1
      have : |(τ (k + 1) : ℝ) - τ k| = τ (k + 1) - τ k :=
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))
      simp only [coe_nndist, NNReal.val_eq_coe, Real.dist_eq, this]
      ring
    simp only [hi, ← Real.exp_sum] at hm
    simp only [mgf, one_mul, Finset.sum_apply] at hm
    simp only [dotProduct]
    rw [hm, Finset.mul_sum, Finset.sum_div]

end Brownian

end

end GameTheoryLib.MathlibExtras
