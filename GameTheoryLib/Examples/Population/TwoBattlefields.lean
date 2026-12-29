module

public import GameTheoryLib.Population.RankReward
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A mean-field Blotto game with two battlefields

A member of the population sends the part `x` of a budget to the first battlefield, and `1 - x` to
the second one. A battlefield is won with an effort that at least the share `α ≤ 1 / 2` of the
population does not exceed there. The reference measure is uniform on the unit interval.

With `a = exp (1 / η)`, there is an equilibrium with the threshold `q = α a / (1 + 2 α (a - 1))` on
both battlefields. The splits with `q ≤ x ≤ 1 - q` win both battlefields, and their density is `a`
times the density of the other splits, which win one battlefield.
-/

namespace GameTheoryLib.Examples.TwoBattlefields

@[expose] public section

open ContinuumPopulationGame MeasureTheory Real Set
open scoped unitInterval

/-- The efforts on the two battlefields. -/
def effort (i : Fin 2) (x : I) : ℝ := if i = 0 then x else 1 - x

/-- The common threshold. -/
noncomputable def threshold (α η : ℝ) : ℝ :=
  α * exp (1 / η) / (1 + 2 * α * (exp (1 / η) - 1))

/-- The effort on a battlefield is a measurable function of the split. -/
theorem measurable_effort (i : Fin 2) : Measurable (effort i) := by
  unfold effort
  split_ifs <;> fun_prop

/-- The uniform measure gives no weight to a single level of effort. -/
theorem volume_effort_eq (i : Fin 2) (t : ℝ) : volume {x | effort i x = t} = 0 := by
  refine Set.Subsingleton.measure_zero (fun x hx y hy => Subtype.ext ?_) _
  have h : effort i x = effort i y := hx.trans hy.symm
  unfold effort at h
  split_ifs at h <;> linarith

/-- The distribution of the splits in equilibrium, for `0 < α ≤ 1 / 2` and `0 < η`. It is the Gibbs
measure for the common threshold. -/
noncomputable def equilibrium (α η : ℝ) : ProbabilityMeasure I :=
  ⟨volume.tilted fun x => thresholdReward effort (fun _ => 1) (fun _ => threshold α η) x / η, by
    refine isProbabilityMeasure_tilted (.of_bound (C := exp (2 / |η|))
      ((measurable_thresholdReward measurable_effort).div_const η).exp.aestronglyMeasurable
      (.of_forall fun x => ?_))
    rw [norm_eq_abs, abs_exp, exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_div]
    exact div_le_div_of_nonneg_right ((abs_thresholdReward_le x).trans (by simp)) (abs_nonneg η)⟩

variable {α η : ℝ}

private theorem volume_real_effort_le {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (i : Fin 2) :
    volume.real {x | effort i x ≤ q} = q := by
  fin_cases i
  · have h : {x | effort 0 x ≤ q} = Iic ⟨q, h₀, h₁⟩ := by
      ext x
      simp [effort, ← Subtype.coe_le_coe]
    change volume.real {x | effort 0 x ≤ q} = q
    rw [h, measureReal_def, unitInterval.volume_Iic]
    exact ENNReal.toReal_ofReal h₀
  · have h : {x | effort 1 x ≤ q} = Ici ⟨1 - q, sub_nonneg.mpr h₁, sub_le_self _ h₀⟩ := by
      ext x
      simp [effort, ← Subtype.coe_le_coe, add_comm]
    change volume.real {x | effort 1 x ≤ q} = q
    rw [h, measureReal_def, unitInterval.volume_Ici]
    simp [h₀]

/-- The distribution `equilibrium α η` is an equilibrium.

Reference: Hazzami, thesis (2026), Proposition 4.6.8, for `α ≤ 1 / 2`. -/
theorem isEntropicEquilibrium (hη : 0 < η) (h₀ : 0 < α) (h₁ : α ≤ 1 / 2) :
    (rankReward effort (fun _ => 1) fun _ => α).IsEntropicEquilibrium volume η
      (equilibrium α η) := by
  have hμ : (equilibrium α η : Measure I) = volume.tilted fun x =>
    thresholdReward effort (fun _ => 1) (fun _ => threshold α η) x / η := rfl
  set a := exp (1 / η) with ha
  have ha₁ : 1 < a := one_lt_exp_iff.mpr (by positivity)
  have hD : 0 < 1 + 2 * α * (a - 1) := by
    have := mul_pos (mul_pos two_pos h₀) (sub_pos.mpr ha₁)
    linarith
  set q := threshold α η with hq
  have hqD : q * (1 + 2 * α * (a - 1)) = α * a := div_mul_cancel₀ _ hD.ne'
  have hq₀ : 0 < q := div_pos (mul_pos h₀ (exp_pos _)) hD
  have hq₁ : q ≤ 1 / 2 := by
    rw [hq, threshold, div_le_iff₀ hD]
    linarith
  let S (i : Fin 2) : Set I := {x | effort i x ≤ q}
  have hS (i) : MeasurableSet (S i) := measurableSet_le (measurable_effort i) measurable_const
  have hvol (i) : volume.real (S i) = q := volume_real_effort_le hq₀.le (by linarith) i
  let E (x : I) : ℝ := exp (thresholdReward effort (fun _ => 1) (fun _ => q) x / η)
  -- An effort below the threshold loses one battlefield. Nobody loses both.
  have hE : ∀ᵐ x : I, (∀ i, x ∈ S i → E x = a) ∧
      E x = a ^ 2 - (a ^ 2 - a) * ((S 0).indicator 1 x + (S 1).indicator 1 x) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_effort_eq 0 q),
      measure_eq_zero_iff_ae_notMem.mp (volume_effort_eq 1 q)] with x hx₀ hx₁
    have e₀ : effort 0 x = x := rfl
    have e₁ : effort 1 x = 1 - x := rfl
    have hx₀ : effort 0 x ≠ q := hx₀
    have hx₁ : effort 1 x ≠ q := hx₁
    have hsq : exp ((1 + 1) / η) = a ^ 2 := by
      rw [ha, ← exp_nat_mul]
      congr 1
      ring
    simp only [E, S, thresholdReward, Fin.sum_univ_two, Fin.forall_fin_two, indicator,
      mem_ofPred_eq, Pi.one_apply]
    rcases lt_or_gt_of_ne hx₀ with h | h <;> rcases lt_or_gt_of_ne hx₁ with h' | h'
    · linarith
    · simp [h.le, h.not_ge, h'.le, h'.not_ge, ha]
    · simp [h.le, h.not_ge, h'.le, h'.not_ge, ha]
    · simp [h.le, h.not_ge, h'.le, h'.not_ge, hsq]
  have hint (i) : Integrable ((S i).indicator (1 : I → ℝ)) volume :=
    (integrable_const (1 : ℝ)).indicator (hS i)
  have hZ : α * ∫ x, E x = a * q := by
    have h : ∫ x, E x = a ^ 2 - (a ^ 2 - a) * (q + q) := by
      rw [integral_congr_ae (hE.mono fun x hx => hx.2),
        integral_sub (f := fun _ : I => a ^ 2)
          (g := fun x => (a ^ 2 - a) * ((S 0).indicator 1 x + (S 1).indicator 1 x))
          (integrable_const _) (((hint 0).add (hint 1)).const_mul _), integral_const_mul,
        integral_add (hint 0) (hint 1), integral_indicator_one (hS 0),
        integral_indicator_one (hS 1), hvol, hvol]
      simp
    rw [h]
    linear_combination -a * hqD
  have hZ₀ : ∫ x, E x ≠ 0 := fun h => by
    rw [h, mul_zero] at hZ
    exact (mul_pos (exp_pos _) hq₀).ne hZ
  refine isEntropicEquilibrium_rankReward (q := fun _ => q) hη measurable_effort
    volume_effort_eq hμ fun i => ?_
  rw [measureReal_def, hμ, tilted_apply_eq_ofReal_integral]
  have h : ∫ x in S i, E x / (∫ x, E x) = α := by
    rw [integral_div, setIntegral_congr_ae (hS i) (hE.mono fun x hx => hx.1 i),
      setIntegral_const, hvol, smul_eq_mul, div_eq_iff hZ₀, hZ, mul_comm]
  change (ENNReal.ofReal (∫ x in S i, E x / (∫ x, E x))).toReal = α
  rw [h, ENNReal.toReal_ofReal h₀.le]

end

end GameTheoryLib.Examples.TwoBattlefields
