module

public import GameTheoryLib.NormalForm.ZeroSum.ContinuousBlotto

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two battlefields with different budgets

Two players split the budgets `α > β` between two battlefields with the values `v 0` and `v 1`. Let
`d = α - β` and `m = ⌊α / d⌋`. Both players have an optimal strategy with only `m` splits, whose
probabilities are proportional to `v 0 ^ k * v 1 ^ (m - 1 - k)`. The value is

`(v 0 ^ m + v 1 ^ m) / ∑ k < m, v 0 ^ k * v 1 ^ (m - 1 - k)`.

In the proof, the loss of one split on the second battlefield cancels with the loss of the next
split on the first battlefield. Only the first and the last term remain.
-/

namespace GameTheoryLib.ZeroSumGame.ContinuousBlotto

@[expose] public section

open MeasureTheory

variable {α β : ℝ}

/-- A split between two battlefields, where `t` goes to the first one. -/
def twoSplit (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ α) : Split (Fin 2) α :=
  ⟨![t, α - t], fun i => by fin_cases i <;> simp [h₀, h₁], by simp⟩

private theorem exists_finite_mixture {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {m : ℕ} {w : ℕ → ℝ} (hw : ∀ k ∈ Finset.range m, 0 ≤ w k) (hsum : 0 < ∑ k ∈ Finset.range m, w k)
    (x : ℕ → S) :
    ∃ μ : ProbabilityMeasure S, ∀ f : S → ℝ, ∫ s, f s ∂(μ : Measure S) =
      (∑ k ∈ Finset.range m, w k * f (x k)) / ∑ k ∈ Finset.range m, w k := by
  set W := ∑ k ∈ Finset.range m, w k with hW
  have hi (g : S → ℝ) : ∀ k ∈ Finset.range m,
      Integrable g (ENNReal.ofReal (w k / W) • Measure.dirac (x k)) := fun k _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨⟨∑ k ∈ Finset.range m, ENNReal.ofReal (w k / W) • Measure.dirac (x k), ⟨?_⟩⟩,
    fun f => ?_⟩
  · simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k hk => div_nonneg (hw k hk) hsum.le, ← Finset.sum_div,
      div_self hsum.ne', ENNReal.ofReal_one]
  · rw [ProbabilityMeasure.coe_mk, integral_finsetSum_measure (hi f), Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg (hw k hk) hsum.le), div_mul_eq_mul_div]

private theorem battleLoss_sub_sub (α β x y : ℝ) :
    battleLoss (α - x) (β - y) = -battleLoss (x - (α - β)) y := by
  rw [battleLoss_swap]
  simp only [battleLoss, neg_inj]
  refine if_congr ⟨fun h => by linarith, fun h => by linarith⟩ rfl
    (if_congr ⟨fun h => by linarith, fun h => by linarith⟩ rfl rfl)

private theorem battleLoss_mono (x : ℝ) {y z : ℝ} (h : y ≤ z) :
    battleLoss x y ≤ battleLoss x z := by
  unfold battleLoss
  split_ifs <;> linarith

/-- **Two battlefields.** With the budgets `0 ≤ β < α` and `m = ⌊α / (α - β)⌋`, the game has a
saddle point in mixed strategies. The first player has the larger budget, and wins
`(v 0 ^ m + v 1 ^ m) / ∑ k < m, v 0 ^ k * v 1 ^ (m - 1 - k)` on average.

Reference: Gross & Wagner, *A continuous Colonel Blotto game* (1950), Case I. -/
theorem exists_isSaddlePoint_two {v : Fin 2 → ℝ} (hv : ∀ i, 0 < v i) (hβ : 0 ≤ β) (h : β < α) :
    ∃ μ ν, (measureGame v α β).IsSaddlePoint μ ν ∧
      (measureGame v α β).cost μ ν = -((v 0 ^ ⌊α / (α - β)⌋₊ + v 1 ^ ⌊α / (α - β)⌋₊) /
        ∑ k ∈ Finset.range ⌊α / (α - β)⌋₊, v 0 ^ k * v 1 ^ (⌊α / (α - β)⌋₊ - 1 - k)) := by
  have hα : 0 < α := hβ.trans_lt h
  have hd : 0 < α - β := sub_pos.mpr h
  set d := α - β with hd_def
  set m := ⌊α / d⌋₊ with hm_def
  have hm₁ : 1 ≤ m := (Nat.one_le_floor_iff _).mpr ((one_le_div hd).mpr (by linarith))
  have hmα : m * d ≤ α := (le_div_iff₀ hd).mp (Nat.floor_le (div_pos hα hd).le)
  have hαm : α < (m + 1) * d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have h0 := hv 0
  have h1 := hv 1
  set W := ∑ k ∈ Finset.range m, v 0 ^ k * v 1 ^ (m - 1 - k) with hW
  have hWpos : 0 < W := Finset.sum_pos (fun k _ => by positivity) ⟨0, Finset.mem_range.mpr hm₁⟩
  -- The first player starts at `p` and moves in steps of `d`.
  let p := (α - m * d + d) / 2
  have hp₀ : 0 < p := by simp only [p]; linarith
  have hpd : p < d := by simp only [p]; linarith
  have hpα : p + (m - 1) * d ≤ α := by simp only [p]; linarith
  have hpβ : β < p + (m - 1) * d := by simp only [p]; linarith
  -- The second player moves in steps of `q ≥ d`.
  obtain ⟨q, hq, hqβ⟩ : ∃ q, d ≤ q ∧ (m - 1) * q ≤ β := by
    rcases hm₁.eq_or_lt with hm | hm
    · exact ⟨d, le_rfl, by rw [← hm]; simpa using hβ⟩
    · have hm' : (0 : ℝ) < m - 1 := sub_pos.mpr (by exact_mod_cast hm)
      refine ⟨β / (m - 1), (le_div_iff₀ hm').mpr (by linarith), ?_⟩
      rw [mul_div_cancel₀ _ hm'.ne']
  have hq₀ : 0 < q := hd.trans_le hq
  have hcast {k : ℕ} (hk : k < m) : (k : ℝ) ≤ m - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hk
  let x (k : ℕ) : Split (Fin 2) α := if hk : k < m then twoSplit (p + k * d) (by positivity)
    (by linarith [mul_le_mul_of_nonneg_right (hcast hk) hd.le]) else twoSplit 0 le_rfl hα.le
  let y (k : ℕ) : Split (Fin 2) β := if hk : k < m then twoSplit (k * q) (by positivity)
    (by linarith [mul_le_mul_of_nonneg_right (hcast hk) hq₀.le]) else twoSplit 0 le_rfl hβ
  have hw : ∀ k ∈ Finset.range m, 0 ≤ v 0 ^ k * v 1 ^ (m - 1 - k) := fun k _ => by positivity
  have hw' : ∀ k ∈ Finset.range m, 0 ≤ v 0 ^ (m - 1 - k) * v 1 ^ k := fun k _ => by positivity
  have hW' : ∑ k ∈ Finset.range m, v 0 ^ (m - 1 - k) * v 1 ^ k = W := by
    rw [hW, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show m - 1 - (m - 1 - k) = k by have := Finset.mem_range.mp hk; omega]
  obtain ⟨μ, hμ⟩ := exists_finite_mixture hw hWpos x
  obtain ⟨ν, hν⟩ := exists_finite_mixture hw' (hW'.symm ▸ hWpos) y
  have hcost (s : Split (Fin 2) α) (t : Split (Fin 2) β) : (game v α β).cost s t =
      v 0 * battleLoss (s.1 0) (t.1 0) - v 1 * battleLoss (s.1 0 - d) (t.1 0) := by
    have hs := s.2.2
    have ht := t.2.2
    rw [Fin.sum_univ_two] at hs ht
    simp only [game, Fin.sum_univ_two]
    rw [show s.1 1 = α - s.1 0 by linarith, show t.1 1 = β - t.1 0 by linarith,
      battleLoss_sub_sub]
    ring
  have hμle (t : Split (Fin 2) β) : ∫ s, (game v α β).cost s t ∂(μ : Measure (Split (Fin 2) α)) ≤
      -((v 0 ^ m + v 1 ^ m) / W) := by
    have ht₀ := t.2.1 0
    have ht₁ : t.1 0 ≤ β :=
      (Finset.single_le_sum (fun j _ => t.2.1 j) (Finset.mem_univ 0)).trans_eq t.2.2
    let F (k : ℕ) : ℝ := v 0 ^ k * v 1 ^ (m - k) * battleLoss (p + (k - 1) * d) (t.1 0)
    have hterm : ∀ k ∈ Finset.range m, v 0 ^ k * v 1 ^ (m - 1 - k) * (game v α β).cost (x k) t =
        F (k + 1) - F k := by
      intro k hk
      have hk := Finset.mem_range.mp hk
      have hx : (x k).1 0 = p + k * d := by simp [x, hk, twoSplit]
      obtain ⟨e, he⟩ : ∃ e, m = k + 1 + e := ⟨m - (k + 1), by omega⟩
      rw [hcost, hx]
      simp only [F]
      rw [show m - 1 - k = e by omega, show m - (k + 1) = e by omega,
        show m - k = e + 1 by omega, show p + k * d - d = p + (k - 1) * d by ring]
      push_cast
      rw [show p + ((k : ℝ) + 1 - 1) * d = p + k * d by ring]
      ring
    rw [hμ, Finset.sum_congr rfl hterm, Finset.sum_range_sub, ← neg_div]
    refine div_le_div_of_nonneg_right (le_of_eq ?_) hWpos.le
    have hlast : battleLoss (p + (m - 1) * d) (t.1 0) = -1 := by
      have : t.1 0 < p + (m - 1) * d := ht₁.trans_lt hpβ
      simp [battleLoss, this, this.not_gt]
    have hfirst : battleLoss (p + (((0 : ℕ) : ℝ) - 1) * d) (t.1 0) = 1 := by
      have : p + (((0 : ℕ) : ℝ) - 1) * d < t.1 0 := by push_cast; linarith
      rw [battleLoss, ite_eq_left this]
    simp only [F]
    rw [hlast, hfirst]
    simp
    ring
  have hνle (s : Split (Fin 2) α) : -((v 0 ^ m + v 1 ^ m) / W) ≤
      ∫ t, (game v α β).cost s t ∂(ν : Measure (Split (Fin 2) β)) := by
    let F (k : ℕ) : ℝ := v 0 ^ (m - k) * v 1 ^ k * battleLoss (s.1 0) (k * q)
    have hterm : ∀ k ∈ Finset.range m, F k - F (k + 1) ≤
        v 0 ^ (m - 1 - k) * v 1 ^ k * (game v α β).cost s (y k) := by
      intro k hk
      have hk := Finset.mem_range.mp hk
      have hy : (y k).1 0 = k * q := by simp [y, hk, twoSplit]
      obtain ⟨e, he⟩ : ∃ e, m = k + 1 + e := ⟨m - (k + 1), by omega⟩
      have hshift : battleLoss (s.1 0 - d) (k * q) ≤ battleLoss (s.1 0) ((k + 1 : ℕ) * q) := by
        have : battleLoss (s.1 0 - d) (k * q) = battleLoss (s.1 0) (k * q + d) := by
          simp only [battleLoss, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
        rw [this]
        refine battleLoss_mono _ ?_
        push_cast
        linarith
      rw [hcost, hy]
      simp only [F]
      rw [show m - 1 - k = e by omega, show m - (k + 1) = e by omega, show m - k = e + 1 by omega]
      have := mul_le_mul_of_nonneg_left hshift (show 0 ≤ v 0 ^ e * v 1 ^ (k + 1) by positivity)
      rw [← sub_nonneg] at this ⊢
      refine this.trans_eq ?_
      ring
    rw [hν, hW', ← neg_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ (Finset.sum_le_sum hterm)) hWpos.le
    rw [Finset.sum_range_sub']
    simp only [F, pow_zero, mul_one, one_mul, Nat.sub_zero, Nat.sub_self]
    have ha := (abs_le.mp (abs_battleLoss_le (s.1 0) (((0 : ℕ) : ℝ) * q))).1
    have hb := (abs_le.mp (abs_battleLoss_le (s.1 0) ((m : ℝ) * q))).2
    have ha' := mul_le_mul_of_nonneg_left ha (pow_pos h0 m).le
    have hb' := mul_le_mul_of_nonneg_left hb (pow_pos h1 m).le
    linarith
  have h₁ (ν' : ProbabilityMeasure (Split (Fin 2) β)) :
      (measureGame v α β).cost μ ν' ≤ -((v 0 ^ m + v 1 ^ m) / W) :=
    meanCost_le_of_forall hμle (ν' : Measure (Split (Fin 2) β))
  have h₂ (μ' : ProbabilityMeasure (Split (Fin 2) α)) :
      -((v 0 ^ m + v 1 ^ m) / W) ≤ (measureGame v α β).cost μ' ν := by
    simp only [measureGame]
    rw [meanCost_swap, neg_le_neg_iff]
    refine meanCost_le_of_forall (fun s => ?_) (μ' : Measure (Split (Fin 2) α))
    refine le_of_eq_of_le ?_ (neg_le.mp (hνle s))
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [game, ← Finset.sum_neg_distrib, ← mul_neg]
    exact Finset.sum_congr rfl fun i _ => by rw [battleLoss_swap]
  exact ⟨μ, ν, fun μ' ν' => (h₁ ν').trans (h₂ μ'), le_antisymm (h₁ ν) (h₂ μ)⟩

end

end GameTheoryLib.ZeroSumGame.ContinuousBlotto
