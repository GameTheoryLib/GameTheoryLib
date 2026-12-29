module

public import GameTheoryLib.Population.Entropic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightLim

/-!
# Rewards for ranks and mean-field Blotto games

A member of a large population chooses an action `x`, such as an allocation of a budget to
battlefields. The number `c i x` is the effort of this action on battlefield `i`. The member wins
battlefield `i`, with the value `v i`, if at least the share `α i` of the population makes no
greater effort there.

This payoff has jumps in the action and in the state. With an entropy cost, an equilibrium still
exists if the reference measure `ρ` gives no weight to any single level of effort. In an
equilibrium, there is a threshold for every battlefield, and the density depends only on which
thresholds are reached. The share `α i` of the population stays at or below threshold `i`.

The payoff of almost every action is continuous at a state `μ` with `ρ ≪ μ`. This can fail at other
states: if no member has an effort between two levels, then the share of the population at or below
these levels can be exactly `α i`, and a small change of the state changes the payoff of all actions
between them.
-/

namespace GameTheoryLib

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ContinuumPopulationGame

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]

/-- The game with rewards for ranks. Action `x` earns `v i` if at least the share `α i` of the
population has an effort of at most `c i x`. -/
noncomputable def rankReward (c : ι → X → ℝ) (v α : ι → ℝ) : ContinuumPopulationGame X where
  payoff μ x := ∑ i, if α i ≤ (μ : Measure X).real {y | c i y ≤ c i x} then v i else 0

/-- The payoff if effort `c i x` earns `v i` when it reaches the threshold `q i`. -/
noncomputable def thresholdReward (c : ι → X → ℝ) (v q : ι → ℝ) (x : X) : ℝ :=
  ∑ i, if q i ≤ c i x then v i else 0

variable {c : ι → X → ℝ} {v α q : ι → ℝ} {ρ : Measure X} {η : ℝ}

/-- If the reference measure has no atoms at levels of effort and `ρ ≪ μ`, then almost no action
has a level of effort whose share in the state `μ` is exactly `a`. -/
private theorem ae_measure_real_ne {c : X → ℝ} (hc : Measurable c) (hρ : ∀ t, ρ {x | c x = t} = 0)
    {μ : Measure X} [IsProbabilityMeasure μ] (hac : ρ ≪ μ) (a : ℝ) :
    ∀ᵐ x ∂ρ, μ.real {y | c y ≤ c x} ≠ a := by
  suffices h : ρ {x | μ.real {y | c y ≤ c x} = a} = 0 by simpa [ae_iff] using h
  -- The levels with the share `a`. They form an interval.
  let F (t : ℝ) : ℝ := μ.real {y | c y ≤ t}
  have hF : Monotone F := fun s t h => measureReal_mono fun y (hy : c y ≤ s) => hy.trans h
  let J : Set ℝ := {t | F t = a}
  have hsub : {x | F (c x) = a} ⊆ c ⁻¹' interior J ∪ c ⁻¹' (J \ interior J) := by
    rw [← preimage_union, union_sdiff_self]
    exact fun x hx => Or.inr hx
  refine measure_mono_null hsub (measure_union_null (hac ?_) ?_)
  · -- No member has an effort in the interior.
    rw [← Measure.map_apply hc isOpen_interior.measurableSet]
    refine measure_null_of_locally_null _ fun t ht => ?_
    obtain ⟨l, u, ⟨hl, hu⟩, hJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds ht)
    obtain ⟨s, hls, hst⟩ := exists_between hl
    obtain ⟨r, htr, hru⟩ := exists_between hu
    refine ⟨Ioc s r, mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds hst htr), ?_⟩
    have hs : F s = a := interior_subset (hJ ⟨hls, hst.trans hu⟩)
    have hr : F r = a := interior_subset (hJ ⟨hl.trans htr, hru⟩)
    rw [Measure.map_apply hc measurableSet_Ioc]
    have hdiff : c ⁻¹' Ioc s r = {y | c y ≤ r} \ {y | c y ≤ s} := by
      ext y
      simp [and_comm]
    have hsr : {y | c y ≤ s} ⊆ {y | c y ≤ r} :=
      fun y (hy : c y ≤ s) => hy.trans (hst.trans htr).le
    rw [hdiff, ← measureReal_eq_zero_iff, measureReal_sdiff hsr (hc measurableSet_Iic)]
    exact sub_eq_zero.mpr (hr.trans hs.symm)
  · -- Only the two ends remain.
    have hends : J \ interior J ⊆ {t | IsLeast J t} ∪ {t | IsGreatest J t} := by
      rintro t ⟨ht, hint⟩
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, IsLeast, IsGreatest, ht, true_and,
        mem_lowerBounds, mem_upperBounds, not_forall, not_le] at h
      obtain ⟨⟨s, hs, hst⟩, r, hr, htr⟩ := h
      refine hint (mem_interior.mpr ⟨Ioo s r, fun u hu => ?_, isOpen_Ioo, hst, htr⟩)
      exact le_antisymm ((hF hu.2.le).trans_eq hr) ((hF hu.1.le).trans_eq' hs)
    have hmin : {t | IsLeast J t}.Subsingleton := fun s hs t ht => IsLeast.unique hs ht
    have hmax : {t | IsGreatest J t}.Subsingleton := fun s hs t ht => IsGreatest.unique hs ht
    have hcount : (J \ interior J).Countable := (hmin.countable.union hmax.countable).mono hends
    rw [← biUnion_of_singleton (J \ interior J), preimage_iUnion₂]
    exact (measure_biUnion_null_iff hcount).mpr fun t _ => hρ t

variable [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ρ] in
/-- If `α i` is the share of the population at or below the threshold `q i`, then almost every
action has the payoffs given by the thresholds. -/
theorem payoff_rankReward_ae_eq (hc : ∀ i, Measurable (c i)) (hρ : ∀ i t, ρ {x | c i x = t} = 0)
    {μ : ProbabilityMeasure X} (hac : ρ ≪ (μ : Measure X))
    (hq : ∀ i, (μ : Measure X).real {x | c i x ≤ q i} = α i) :
    (rankReward c v α).payoff μ =ᵐ[ρ] thresholdReward c v q := by
  have h : ∀ᵐ x ∂ρ, ∀ i, (μ : Measure X).real {y | c i y ≤ c i x} ≠ α i :=
    ae_all_iff.mpr fun i => ae_measure_real_ne (hc i) (hρ i) hac (α i)
  filter_upwards [h] with x hx
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine propext ⟨fun hle => le_of_not_gt fun hlt => ?_, fun hle => ?_⟩
  · have hsub : {y | c i y ≤ c i x} ⊆ {y | c i y ≤ q i} :=
      fun y (hy : c i y ≤ c i x) => hy.trans hlt.le
    exact hx i (((measureReal_mono hsub).trans_eq (hq i)).antisymm hle)
  · have hsub : {y | c i y ≤ q i} ⊆ {y | c i y ≤ c i x} :=
      fun y (hy : c i y ≤ q i) => hy.trans hle
    exact (hq i).symm.trans_le (measureReal_mono hsub)

/-- The payoff is measurable as a function of the action. -/
theorem measurable_payoff_rankReward (hc : ∀ i, Measurable (c i)) (μ : ProbabilityMeasure X) :
    Measurable ((rankReward c v α).payoff μ) := by
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  have hF : Monotone fun t => (μ : Measure X).real {y | c i y ≤ t} :=
    fun s t h => measureReal_mono fun y (hy : c i y ≤ s) => hy.trans h
  exact measurableSet_le measurable_const (hF.measurable.comp (hc i))

/-- No payoff is larger than the sum of the absolute values of the battlefields. -/
theorem abs_payoff_rankReward_le (μ : ProbabilityMeasure X) (x : X) :
    |(rankReward c v α).payoff μ x| ≤ ∑ i, |v i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp

/-- The payoff for given thresholds is measurable. -/
theorem measurable_thresholdReward (hc : ∀ i, Measurable (c i)) :
    Measurable (thresholdReward c v q) :=
  Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_le measurable_const (hc i)) measurable_const measurable_const

omit [MeasurableSpace X] in
/-- No payoff for given thresholds is larger than the sum of the absolute values of the
battlefields. -/
theorem abs_thresholdReward_le (x : X) : |thresholdReward c v q x| ≤ ∑ i, |v i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp

/-- The Gibbs measure for some thresholds is an equilibrium if the share of the population at or
below every threshold `q i` is `α i`. For equal battlefields and an exchangeable reference measure,
one common threshold is enough. Then this is one equation for one number.

Reference: Hazzami, thesis (2026), Propositions 4.6.3 and 4.6.6, for the uniform reference measure
on a simplex. -/
theorem isEntropicEquilibrium_rankReward (hη : 0 < η) (hc : ∀ i, Measurable (c i))
    (hρ : ∀ i t, ρ {x | c i x = t} = 0) {μ : ProbabilityMeasure X}
    (hμ : (μ : Measure X) = ρ.tilted fun x => thresholdReward c v q x / η)
    (hq : ∀ i, (μ : Measure X).real {x | c i x ≤ q i} = α i) :
    (rankReward c v α).IsEntropicEquilibrium ρ η μ := by
  have hm : Measurable (thresholdReward c v q) := measurable_thresholdReward hc
  have hb (x : X) : |thresholdReward c v q x| ≤ ∑ i, |v i| := abs_thresholdReward_le x
  have hac : ρ ≪ (μ : Measure X) := by
    rw [hμ]
    refine absolutelyContinuous_tilted (.of_bound (hm.div_const η).exp.aestronglyMeasurable
      (Real.exp ((∑ i, |v i|) / η)) (.of_forall fun x => ?_))
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hb x)) hη.le
  refine (isEntropicEquilibrium_iff hη (measurable_payoff_rankReward hc μ)
    ⟨_, abs_payoff_rankReward_le μ⟩).mpr (hμ.trans (tilted_congr ?_))
  filter_upwards [payoff_rankReward_ae_eq (v := v) hc hρ hac hq] with x hx
  rw [hx]

/-- Every equilibrium has thresholds. The share `α i` of the population has an effort of at most
`q i` on battlefield `i`, and the density depends only on which thresholds are reached. -/
theorem IsEntropicEquilibrium.exists_threshold (hη : 0 < η) (hc : ∀ i, Measurable (c i))
    (hρ : ∀ i t, ρ {x | c i x = t} = 0) (hα : ∀ i, α i ∈ Ioo 0 1) {μ : ProbabilityMeasure X}
    (h : (rankReward c v α).IsEntropicEquilibrium ρ η μ) :
    ∃ q, (∀ i, (μ : Measure X).real {x | c i x ≤ q i} = α i) ∧
      (μ : Measure X) = ρ.tilted fun x => thresholdReward c v q x / η := by
  have hm := measurable_payoff_rankReward (v := v) (α := α) hc μ
  have hμ := (isEntropicEquilibrium_iff hη hm ⟨_, abs_payoff_rankReward_le μ⟩).mp h
  have hac : ρ ≪ (μ : Measure X) := by
    rw [hμ]
    refine absolutelyContinuous_tilted (.of_bound (hm.div_const η).exp.aestronglyMeasurable
      (Real.exp ((∑ i, |v i|) / η)) (.of_forall fun x => ?_))
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right
      ((le_abs_self _).trans (abs_payoff_rankReward_le μ x)) hη.le
  have hac' : (μ : Measure X) ≪ ρ := by
    rw [hμ]
    exact tilted_absolutelyContinuous ρ _
  -- The share at or below a level is continuous in the level, and it goes from `0` to `1`.
  have hq (i : ι) : ∃ t, (μ : Measure X).real {x | c i x ≤ t} = α i := by
    let κ := (μ : Measure X).map (c i)
    have : IsProbabilityMeasure κ := ⟨by simp [κ, Measure.map_apply (hc i)]⟩
    have hF (t : ℝ) : ProbabilityTheory.cdf κ t = (μ : Measure X).real {x | c i x ≤ t} := by
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply (hc i)
        measurableSet_Iic]
      rfl
    have hcont : Continuous (ProbabilityTheory.cdf κ) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      rw [(ProbabilityTheory.cdf κ).mono.continuousAt_iff_leftLim_eq_rightLim,
        StieltjesFunction.rightLim_eq]
      have h₀ : κ {t} = 0 := by
        rw [Measure.map_apply (hc i) (measurableSet_singleton t)]
        exact hac' (hρ i t)
      rw [← ProbabilityTheory.measure_cdf κ, StieltjesFunction.measure_singleton,
        ENNReal.ofReal_eq_zero, sub_nonpos] at h₀
      exact ((ProbabilityTheory.cdf κ).mono.leftLim_le le_rfl).antisymm h₀
    obtain ⟨s, hs⟩ := ((ProbabilityTheory.tendsto_cdf_atBot κ).eventually_lt_const (hα i).1).exists
    obtain ⟨r, hr⟩ := ((ProbabilityTheory.tendsto_cdf_atTop κ).eventually_const_lt (hα i).2).exists
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨s, hs.le⟩ ⟨r, hr.le⟩
    exact ⟨t, (hF t).symm.trans ht⟩
  choose q hq using hq
  refine ⟨q, hq, hμ.trans (tilted_congr ?_)⟩
  filter_upwards [payoff_rankReward_ae_eq (v := v) hc hρ hac hq] with x hx
  rw [hx]

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X]

/-- A game with rewards for ranks has an equilibrium with an entropy cost if efforts are continuous
in the action and the reference measure gives no weight to any single level of effort. -/
theorem exists_isEntropicEquilibrium_rankReward (hη : 0 < η) (hc : ∀ i, Continuous (c i))
    (hρ : ∀ i t, ρ {x | c i x = t} = 0) :
    ∃ μ, (rankReward c v α).IsEntropicEquilibrium ρ η μ := by
  refine exists_isEntropicEquilibrium hη (measurable_payoff_rankReward fun i => (hc i).measurable)
    ⟨_, abs_payoff_rankReward_le⟩ fun μ hac => ?_
  have h₁ : ∀ᵐ x ∂ρ, ∀ i, (μ : Measure X).real {y | c i y ≤ c i x} ≠ α i :=
    ae_all_iff.mpr fun i => ae_measure_real_ne (hc i).measurable (hρ i) hac (α i)
  -- Only countably many levels of effort have a positive weight in the state.
  have h₂ : ∀ᵐ x ∂ρ, ∀ i, (μ : Measure X) {y | c i y = c i x} = 0 := by
    refine ae_all_iff.mpr fun i => ?_
    have hcount := Measure.countable_meas_level_set_pos (μ := (μ : Measure X)) (hc i).measurable
    refine measure_mono_null (t := ⋃ t ∈ {t | 0 < (μ : Measure X) {y | c i y = t}}, {x | c i x = t})
      (fun x hx => mem_iUnion₂.mpr ⟨c i x, pos_iff_ne_zero.mpr hx, rfl⟩) ?_
    exact (measure_biUnion_null_iff hcount).mpr fun t _ => hρ i t
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  refine tendsto_finsetSum _ fun i _ => ?_
  have h : Tendsto (fun ν : ProbabilityMeasure X => (ν : Measure X).real {y | c i y ≤ c i x})
      (𝓝 μ) (𝓝 ((μ : Measure X).real {y | c i y ≤ c i x})) := by
    refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' tendsto_id ?_)
    exact measure_mono_null (frontier_le_subset_eq (hc i) continuous_const) (hx₂ i)
  refine tendsto_const_nhds.congr' ?_
  rcases (hx₁ i).lt_or_gt with hlt | hgt
  · filter_upwards [h.eventually_lt_const hlt] with ν hν
    rw [ite_eq_right hlt.not_ge, ite_eq_right hν.not_ge]
  · filter_upwards [h.eventually_const_lt hgt] with ν hν
    rw [ite_eq_left hgt.le, ite_eq_left hν.le]

end ContinuumPopulationGame

end

end GameTheoryLib
