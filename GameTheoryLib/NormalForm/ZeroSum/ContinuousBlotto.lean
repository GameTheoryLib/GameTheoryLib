module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blotto games with divisible budgets

Two players split budgets `α` and `β` among battlefields, and every split into real numbers is
possible. A mixed strategy is a probability measure on the splits.

A mixed strategy is optimal if the budget on battlefield `i` is uniform on `[0, 2 α vᵢ / V]`, where
`vᵢ` is the value of the battlefield and `V` is the sum of all values. If all values are equal and
there are at least two battlefields, then such a strategy exists. It uses one random number for all
battlefields: pairs get the shares `u` and `1 - u`, and one group of three gets three shares that
sum to `3 / 2`.

The uniform law on all splits does not have this property for three battlefields. See the example
`UniformSplit`.
-/

namespace GameTheoryLib.ZeroSumGame.ContinuousBlotto

@[expose] public section

open MeasureTheory Set

/-- A split of the budget `α` among the battlefields in `ι`. -/
abbrev Split (ι : Type*) [Fintype ι] (α : ℝ) := {x : ι → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = α}

/-- The loss of a player who uses `x` on a battlefield against `y`: one for a defeat, minus one for
a victory, and zero for a tie. -/
noncomputable def battleLoss (x y : ℝ) : ℝ := if x < y then 1 else if y < x then -1 else 0

/-- The Blotto game with the divisible budgets `α` and `β`. The first player pays the value of each
battlefield that they lose, and receives the value of each battlefield that they win.

Reference: Gross & Wagner, *A continuous Colonel Blotto game* (1950), p. 1. -/
noncomputable def game {ι : Type*} [Fintype ι] (value : ι → ℝ) (α β : ℝ) :
    ZeroSumGame (Split ι α) (Split ι β) ℝ where
  cost x y := ∑ i, value i * battleLoss (x.1 i) (y.1 i)

/-- An exchange of the players changes the sign of the loss on a battlefield. -/
theorem battleLoss_swap (x y : ℝ) : battleLoss x y = -battleLoss y x := by
  rcases lt_trichotomy x y with h | h | h
  · simp [battleLoss, h, h.not_gt]
  · simp [battleLoss, h]
  · simp [battleLoss, h, h.not_gt]

/-- The loss on a battlefield is at most one. -/
theorem abs_battleLoss_le (x y : ℝ) : |battleLoss x y| ≤ 1 := by
  unfold battleLoss
  split_ifs <;> simp

/-- The loss on a battlefield is measurable if both budgets there are. -/
theorem measurable_battleLoss {X : Type*} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => battleLoss (f x) (g x) :=
  Measurable.ite (measurableSet_lt hf hg) measurable_const
    (Measurable.ite (measurableSet_lt hg hf) measurable_const measurable_const)

variable {ι : Type*} [Fintype ι] {value : ι → ℝ} {α β : ℝ}

/-- The mean loss of the first player if the players choose their splits independently from `μ` and
`ν`. -/
noncomputable def meanCost (value : ι → ℝ) (μ : Measure (Split ι α)) (ν : Measure (Split ι β)) :
    ℝ := ∫ z, (game value α β).cost z.1 z.2 ∂μ.prod ν

/-- The game with probability measures on the splits as mixed strategies. -/
noncomputable def measureGame (value : ι → ℝ) (α β : ℝ) :
    ZeroSumGame (ProbabilityMeasure (Split ι α)) (ProbabilityMeasure (Split ι β)) ℝ where
  cost μ ν := meanCost value (μ : Measure (Split ι α)) (ν : Measure (Split ι β))

/-- The budget on battlefield `i` is uniform on the interval from zero to `2 α vᵢ / V`. No
battlefield can get more than the budget `α`. So this is only possible if no battlefield has more
than half of the total value, see `HasUniformShares.two_mul_le_sum`. -/
def HasUniformShares (value : ι → ℝ) (μ : Measure (Split ι α)) : Prop :=
  ∀ i, ∀ t ∈ Icc 0 (2 * α * value i / ∑ j, value j),
    μ.real {x | x.1 i ≤ t} = t / (2 * α * value i / ∑ j, value j)

/-- With uniform shares, no battlefield has more than half of the total value. -/
theorem HasUniformShares.two_mul_le_sum {μ : Measure (Split ι α)} [IsProbabilityMeasure μ]
    (hμ : HasUniformShares value μ) (hα : 0 < α) (hV : 0 < ∑ j, value j) (i : ι) :
    2 * value i ≤ ∑ j, value j := by
  by_contra! h
  have hb : α < 2 * α * value i / ∑ j, value j := by
    rw [lt_div_iff₀ hV]
    linarith [mul_lt_mul_of_pos_left h hα]
  have huniv : {x : Split ι α | x.1 i ≤ α} = univ := eq_univ_of_forall fun x =>
    (Finset.single_le_sum (fun j _ => x.2.1 j) (Finset.mem_univ i)).trans_eq x.2.2
  have h₁ := hμ i α ⟨hα.le, hb.le⟩
  rw [huniv, probReal_univ, eq_div_iff (hα.trans hb).ne'] at h₁
  linarith

private theorem measurable_cost : Measurable fun z : Split ι α × Split ι β =>
    (game value α β).cost z.1 z.2 := by
  refine Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _
  exact measurable_battleLoss
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst))
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd))

private theorem integrable_cost (μ : Measure (Split ι α × Split ι β)) [IsFiniteMeasure μ] :
    Integrable (fun z => (game value α β).cost z.1 z.2) μ := by
  refine Integrable.of_bound measurable_cost.aestronglyMeasurable (∑ i, |value i|)
    (ae_of_all _ fun z => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_battleLoss_le _ _)

/-- The mean loss against a fixed split. -/
theorem meanCost_dirac (μ : Measure (Split ι α)) [SFinite μ] (y : Split ι β) :
    meanCost value μ (Measure.dirac y) = ∫ x, (game value α β).cost x y ∂μ := by
  rw [meanCost, Measure.prod_dirac,
    integral_map (by fun_prop) measurable_cost.aestronglyMeasurable]

private theorem integral_battleLoss_le (μ : Measure (Split ι α)) [IsProbabilityMeasure μ] (i : ι)
    (y : ℝ) : ∫ x, battleLoss (x.1 i) y ∂μ ≤ 2 * μ.real {x | x.1 i ≤ y} - 1 := by
  have hm : Measurable fun x : Split ι α => x.1 i :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have hs : MeasurableSet {x : Split ι α | x.1 i ≤ y} := hm measurableSet_Iic
  have hle (x : Split ι α) :
      battleLoss (x.1 i) y ≤ 2 * {x : Split ι α | x.1 i ≤ y}.indicator 1 x - 1 := by
    unfold battleLoss
    by_cases h : x.1 i ≤ y
    · rw [indicator_of_mem (show x ∈ {x : Split ι α | x.1 i ≤ y} from h)]
      split_ifs <;> norm_num
    · rw [indicator_of_notMem (show x ∉ {x : Split ι α | x.1 i ≤ y} from h)]
      simp [not_le.mp h, (not_le.mp h).not_gt]
  have hi : Integrable ({x : Split ι α | x.1 i ≤ y}.indicator (1 : Split ι α → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  calc _ ≤ ∫ x, (2 * {x : Split ι α | x.1 i ≤ y}.indicator (1 : Split ι α → ℝ) x - 1) ∂μ := by
        refine integral_mono (Integrable.of_bound ?_ 1 (ae_of_all _ fun x =>
          abs_battleLoss_le _ _)) ((hi.const_mul 2).sub (integrable_const 1)) hle
        exact (measurable_battleLoss hm measurable_const).aestronglyMeasurable
    _ = _ := by
        rw [integral_sub (hi.const_mul 2) (integrable_const 1), integral_const_mul,
          integral_indicator_one hs]
        simp

/-- Uniform shares secure a bound against every split. The bound is the total value times
`(β - α) / α`. -/
theorem HasUniformShares.integral_cost_le {μ : Measure (Split ι α)} [IsProbabilityMeasure μ]
    (hμ : HasUniformShares value μ) (hα : 0 < α) (hv : ∀ i, 0 < value i) (y : Split ι β) :
    ∫ x, (game value α β).cost x y ∂μ ≤ (∑ i, value i) * ((β - α) / α) := by
  have hm (i : ι) : Measurable fun x : Split ι α => battleLoss (x.1 i) (y.1 i) :=
    measurable_battleLoss ((measurable_pi_apply i).comp measurable_subtype_coe) measurable_const
  have hbound (i : ι) : value i * ∫ x, battleLoss (x.1 i) (y.1 i) ∂μ ≤
      (∑ j, value j) / α * y.1 i - value i := by
    have hV : 0 < ∑ j, value j := Finset.sum_pos (fun j _ => hv j) ⟨i, Finset.mem_univ i⟩
    have hvi := hv i
    have hb : 0 < 2 * α * value i / ∑ j, value j := by positivity
    have hcdf : μ.real {x | x.1 i ≤ y.1 i} ≤ y.1 i / (2 * α * value i / ∑ j, value j) := by
      rcases le_total (y.1 i) (2 * α * value i / ∑ j, value j) with h | h
      · exact (hμ i _ ⟨y.2.1 i, h⟩).le
      · exact measureReal_le_one.trans ((one_le_div hb).mpr h)
    calc _ ≤ value i * (2 * (y.1 i / (2 * α * value i / ∑ j, value j)) - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hvi.le
          linarith [integral_battleLoss_le μ i (y.1 i)]
      _ = _ := by field_simp
  calc _ = ∑ i, value i * ∫ x, battleLoss (x.1 i) (y.1 i) ∂μ := by
        simp only [game]
        rw [integral_finsetSum _ fun i _ => ((Integrable.of_bound (hm i).aestronglyMeasurable 1
          (ae_of_all _ fun x => abs_battleLoss_le _ _)).const_mul _)]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    _ ≤ ∑ i, ((∑ j, value j) / α * y.1 i - value i) := Finset.sum_le_sum fun i _ => hbound i
    _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, y.2.2]
        field_simp

/-- A bound against every split is a bound against every mixed strategy. -/
theorem meanCost_le_of_forall {μ : Measure (Split ι α)} [IsProbabilityMeasure μ] {c : ℝ}
    (h : ∀ y : Split ι β, ∫ x, (game value α β).cost x y ∂μ ≤ c)
    (ν : Measure (Split ι β)) [IsProbabilityMeasure ν] : meanCost value μ ν ≤ c := by
  rw [meanCost, integral_prod_symm _ (integrable_cost _)]
  refine (integral_mono (integrable_cost _).integral_prod_right (integrable_const c) h).trans_eq ?_
  simp

/-- Uniform shares secure the same bound against every mixed strategy. -/
theorem HasUniformShares.meanCost_le {μ : Measure (Split ι α)} [IsProbabilityMeasure μ]
    (hμ : HasUniformShares value μ) (hα : 0 < α) (hv : ∀ i, 0 < value i)
    (ν : Measure (Split ι β)) [IsProbabilityMeasure ν] :
    meanCost value μ ν ≤ (∑ i, value i) * ((β - α) / α) :=
  meanCost_le_of_forall (hμ.integral_cost_le hα hv) ν

/-- An exchange of the players changes the sign of the mean cost. -/
theorem meanCost_swap (μ : Measure (Split ι α)) (ν : Measure (Split ι β)) [SFinite μ] [SFinite ν] :
    meanCost value μ ν = -meanCost value ν μ := by
  rw [meanCost, meanCost, ← integral_prod_swap, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [game, ← Finset.sum_neg_distrib, ← mul_neg]
  exact Finset.sum_congr rfl fun i _ => by rw [battleLoss_swap]; rfl

/-- **Optimal strategies with equal budgets.** If `μ` and `ν` have uniform shares, then they are a
saddle point in mixed strategies.

Reference: Gross & Wagner, *A continuous Colonel Blotto game* (1950), pp. 5–7. They verify
this for three battlefields, and the same proof works for any number. -/
theorem HasUniformShares.isSaddlePoint {μ ν : ProbabilityMeasure (Split ι α)}
    (hμ : HasUniformShares value (μ : Measure (Split ι α)))
    (hν : HasUniformShares value (ν : Measure (Split ι α))) (hα : 0 < α) (hv : ∀ i, 0 < value i) :
    (measureGame value α α).IsSaddlePoint μ ν := by
  intro μ' ν'
  have h₁ : meanCost value (μ : Measure (Split ι α)) (ν' : Measure (Split ι α)) ≤ 0 := by
    simpa using hμ.meanCost_le hα hv (ν' : Measure (Split ι α))
  have h₂ : 0 ≤ meanCost value (μ' : Measure (Split ι α)) (ν : Measure (Split ι α)) := by
    rw [meanCost_swap, neg_nonneg]
    simpa using hν.meanCost_le hα hv (μ' : Measure (Split ι α))
  exact h₁.trans h₂

/-- With equal budgets, the value of the game is zero: this is the mean loss if both players have
uniform shares. -/
theorem HasUniformShares.meanCost_eq_zero {μ ν : Measure (Split ι α)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : HasUniformShares value μ) (hν : HasUniformShares value ν)
    (hα : 0 < α) (hv : ∀ i, 0 < value i) : meanCost value μ ν = 0 := by
  refine le_antisymm (by simpa using hμ.meanCost_le hα hv ν) ?_
  rw [meanCost_swap, neg_nonneg]
  simpa using hν.meanCost_le hα hv μ

section Existence

/-- Functions of a uniform random number that are uniform themselves, with a constant sum. -/
private structure IsShare {κ : Type*} [Fintype κ] (f : κ → ℝ → ℝ) : Prop where
  measurable : ∀ i, Measurable (f i)
  nonneg : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f i u
  cdf : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, volume (Icc 0 1 ∩ {u | f i u ≤ s}) = ENNReal.ofReal s
  sum : ∀ u, ∑ i, f i u = Fintype.card κ / 2

private theorem isShare_id {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    volume (Icc 0 1 ∩ {u : ℝ | u ≤ s}) = ENNReal.ofReal s := by
  have : Icc 0 1 ∩ {u : ℝ | u ≤ s} = Icc 0 s := by
    ext u
    simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
  rw [this, Real.volume_Icc, sub_zero]

private theorem isShare_one_sub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    volume (Icc 0 1 ∩ {u : ℝ | 1 - u ≤ s}) = ENNReal.ofReal s := by
  have : Icc 0 1 ∩ {u : ℝ | 1 - u ≤ s} = Icc (1 - s) 1 := by
    ext u
    simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq]
    have := hs.2
    exact ⟨fun h => ⟨by linarith, h.1.2⟩, fun h => ⟨⟨by linarith, h.2⟩, by linarith⟩⟩
  rw [this, Real.volume_Icc, sub_sub_cancel]

-- Three shares that sum to `3 / 2`.
private theorem isShare_three : IsShare (κ := Fin 3) ![fun u => u,
    fun u => if u < 1 / 2 then u + 1 / 2 else u - 1 / 2,
    fun u => if u < 1 / 2 then 1 - 2 * u else 2 - 2 * u] := by
  refine ⟨fun i => ?_, fun i u hu => ?_, fun i s hs => ?_, fun u => ?_⟩
  · fin_cases i
    · exact measurable_id
    · exact Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)
    · exact Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)
  · obtain ⟨h₀, h₁⟩ := hu
    fin_cases i
    · exact h₀
    all_goals
      simp only [Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val]
      split_ifs <;> linarith
  · obtain ⟨h₀, h₁⟩ := hs
    fin_cases i
    · exact isShare_id ⟨h₀, h₁⟩
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rcases lt_or_ge s (1 / 2) with h | h
      · have : Icc 0 1 ∩ {u : ℝ | (if u < 1 / 2 then u + 1 / 2 else u - 1 / 2) ≤ s} =
            Icc (1 / 2) (s + 1 / 2) := by
          ext u
          simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq]
          split_ifs <;> constructor <;> intro h' <;> refine ⟨?_, ?_⟩ <;>
            first | linarith [h'.1.1, h'.1.2, h'.2] | (constructor <;> linarith [h'.1, h'.2]) |
              linarith [h'.1, h'.2]
        rw [this, Real.volume_Icc, add_sub_cancel_right]
      · have : Icc 0 1 ∩ {u : ℝ | (if u < 1 / 2 then u + 1 / 2 else u - 1 / 2) ≤ s} =
            Icc 0 1 \ Ioo (s - 1 / 2) (1 / 2) := by
          ext u
          simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_sdiff, mem_Ioo, not_and, not_lt]
          split_ifs with hu
          · exact ⟨fun h' => ⟨h'.1, fun _ => by linarith [h'.2]⟩, fun h' => ⟨h'.1, by
              by_contra! hc
              linarith [h'.2 (by linarith)]⟩⟩
          · exact ⟨fun h' => ⟨h'.1, fun _ => not_lt.mp hu⟩,
              fun h' => ⟨h'.1, by linarith [h'.1.2]⟩⟩
        have hsub : Ioo (s - 1 / 2) (1 / 2) ⊆ Icc (0 : ℝ) 1 := fun u hu =>
          ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hfin : volume (Ioo (s - 1 / 2) (1 / 2 : ℝ)) ≠ ⊤ := by simp
        rw [this, measure_sdiff hsub measurableSet_Ioo.nullMeasurableSet hfin, Real.volume_Icc,
          Real.volume_Ioo, ← ENNReal.ofReal_sub _ (by linarith)]
        congr 1
        ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      have : Icc 0 1 ∩ {u : ℝ | (if u < 1 / 2 then 1 - 2 * u else 2 - 2 * u) ≤ s} =
          Ico ((1 - s) / 2) (1 / 2) ∪ Icc (1 - s / 2) 1 := by
        ext u
        simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_union, mem_Ico]
        split_ifs with hu
        · exact ⟨fun h' => Or.inl ⟨by linarith [h'.2], hu⟩, fun h' => h'.elim
            (fun h' => ⟨⟨by linarith [h'.1], by linarith⟩, by linarith [h'.1]⟩)
            fun h' => by linarith [h'.1]⟩
        · exact ⟨fun h' => Or.inr ⟨by linarith [h'.2], h'.1.2⟩, fun h' => h'.elim
            (fun h' => absurd h'.2 hu)
            fun h' => ⟨⟨by linarith [h'.1], h'.2⟩, by linarith [h'.1]⟩⟩
      rw [this, measure_union (disjoint_left.mpr fun u hu hu' => by linarith [hu.2, hu'.1])
        measurableSet_Icc, Real.volume_Ico, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith)
        (by linarith)]
      congr 1
      ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fintype.card_fin]
    split_ifs <;> norm_num <;> ring

private theorem isShare_pair {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : IsShare f) :
    IsShare (κ := Fin (n + 2)) (Fin.cons (fun u => u) (Fin.cons (fun u => 1 - u) f)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun u => ?_⟩
  · refine Fin.cases measurable_id (fun i => Fin.cases ?_ (fun i => hf.measurable i) i) i
    exact measurable_const.sub measurable_id
  · refine Fin.cases (fun u hu => hu.1) (fun i => Fin.cases ?_ (fun i => hf.nonneg i) i) i
    exact fun u hu => sub_nonneg.mpr hu.2
  · refine Fin.cases (fun s hs => isShare_id hs) (fun i => Fin.cases ?_ (fun i => hf.cdf i) i) i
    exact fun s hs => isShare_one_sub hs
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hf.sum, Fintype.card_fin]
    push_cast
    ring

private theorem exists_isShare : ∀ n : ℕ, n ≠ 1 → ∃ f : Fin n → ℝ → ℝ, IsShare f
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | 1, h => absurd rfl h
  | 2, _ => ⟨_, isShare_pair (exists_isShare 0 (by norm_num)).choose_spec⟩
  | 3, _ => ⟨_, isShare_three⟩
  | n + 4, _ => ⟨_, isShare_pair (exists_isShare (n + 2) (by omega)).choose_spec⟩

/-- **Uniform shares exist.** If all battlefields have the same value and there are at least two of
them, then some mixed strategy has uniform shares. So it is optimal,
by `HasUniformShares.isSaddlePoint`.

Reference: Gross & Wagner, *A continuous Colonel Blotto game* (1950), Case III, with another
strategy: a random point on a hemisphere over a regular polygon. -/
theorem exists_hasUniformShares [Nontrivial ι] {v : ℝ} (hv : v ≠ 0) (hα : 0 < α) :
    ∃ μ : Measure (Split ι α), IsProbabilityMeasure μ ∧ HasUniformShares (fun _ => v) μ := by
  have hcard : 1 < Fintype.card ι := Fintype.one_lt_card
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast zero_lt_one.trans hcard
  obtain ⟨f, hf⟩ := exists_isShare (Fintype.card ι) hcard.ne'
  let e := Fintype.equivFin ι
  set c : ℝ := 2 * α / Fintype.card ι with hc
  have hc₀ : 0 < c := by positivity
  -- The split for the random number `u`.
  let g (u : Icc (0 : ℝ) 1) : Split ι α := ⟨fun i => c * f (e i) u,
    fun i => mul_nonneg hc₀.le (hf.nonneg _ _ u.2), by
      rw [← Finset.mul_sum, e.sum_comp fun k => f k u, hf.sum, Fintype.card_fin, hc]
      field_simp⟩
  have hg : Measurable g := by
    refine Measurable.subtype_mk (Measurable.of_eval fun i => ?_)
    exact ((hf.measurable (e i)).comp measurable_subtype_coe).const_mul c
  let P : Measure (Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
  have hP : IsProbabilityMeasure P := ⟨by
    rw [comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe, Real.volume_Icc]
    simp⟩
  refine ⟨P.map g, inferInstance, fun i t ht => ?_⟩
  have hb : 2 * α * v / ∑ _ : ι, v = c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    field_simp
  rw [hb] at ht ⊢
  have hs : t / c ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hc₀.le, (div_le_one hc₀).mpr ht.2⟩
  have hset : MeasurableSet {x : Split ι α | x.1 i ≤ t} :=
    ((measurable_pi_apply i).comp measurable_subtype_coe) measurableSet_Iic
  have hpre : g ⁻¹' {x : Split ι α | x.1 i ≤ t} =
      Subtype.val ⁻¹' {u : ℝ | f (e i) u ≤ t / c} := by
    ext u
    simp only [mem_preimage, mem_ofPred_eq, g, le_div_iff₀ hc₀, mul_comm]
  rw [measureReal_def, Measure.map_apply hg hset, hpre,
    comap_subtype_coe_apply measurableSet_Icc,
    Subtype.image_preimage_coe, hf.cdf _ _ hs, ENNReal.toReal_ofReal hs.1]

end Existence

end

end GameTheoryLib.ZeroSumGame.ContinuousBlotto
