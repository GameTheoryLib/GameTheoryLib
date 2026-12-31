module

public import GameTheoryLib.Information.Bayesian.OneSided
public import Mathlib.Basic.NNReal.Basic

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantity competition with a private cost

Two firms choose quantities, and the price is `2` minus the total quantity. The cost of the second
firm is `1` for each unit. The cost of the first firm is `c true` or `c false`, with equal
probability, and only the first firm knows it. There is one Bayesian equilibrium, also among the
mixed strategies.

The same formulas cover the cases in which both firms know the cost (take the same cost twice) or
no firm knows it (replace both costs by their mean). So we can compare what the information is
worth. No firm loses on average if the cost becomes public.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 9.55, with the names of
the firms exchanged and with arbitrary costs.
-/

namespace GameTheoryLib.Examples.PrivateCost

@[expose] public section

open BayesianGame Convexity MathlibExtras
open scoped NNReal

/-- The first firm has the cost `c` for each unit, and the second firm has the cost `1`. -/
def duopoly (c : ℝ) : TwoPlayerGame ℝ≥0 ℝ≥0 ℝ where
  payoff₁ a b := a * (2 - a - b - c)
  payoff₂ a b := b * (2 - a - b - 1)

/-- Only the first firm knows if its cost is `c true` or `c false`. -/
noncomputable def game (c : Bool → ℝ) : BayesianGame TwoPlayer (OneSidedType Bool) :=
  oneSided .barycenter fun s => duopoly (c s)

/-- The mean cost of the first firm. -/
noncomputable def meanCost (c : Bool → ℝ) : ℝ := (c true + c false) / 2

/-- The equilibrium quantity of the first firm. -/
noncomputable def quantity (c : Bool → ℝ) (s : Bool) : ℝ := 1 - c s / 2 - meanCost c / 6

private theorem average_coin (f : Bool → ℝ) :
    (StdSimplex.barycenter : StdSimplex ℝ Bool).iConvexComb f = (f true + f false) / 2 := by
  rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
  simp [StdSimplex.weights_barycenter_apply]
  ring

private theorem eq_single {p : MixedStrategy ℝ≥0} {b : ℝ≥0} (h : ∀ a ∈ p.weights.support, a = b) :
    p = .single b := by
  have hs : p.weights.support ⊆ {b} := fun a ha => Finset.mem_singleton.mpr (h a ha)
  refine StdSimplex.weights_inj.mp ?_
  have ht := p.total
  rw [Finsupp.sum_of_support_subset _ hs _ fun _ _ => rfl, Finset.sum_singleton] at ht
  rw [Finsupp.support_subset_singleton.mp hs, ht]
  rfl

/-- Only one quantity is a best response, also against mixtures. -/
private theorem best_iff {p : MixedStrategy ℝ≥0} {k : ℝ} :
    (∀ a : ℝ≥0, (a * (k - a) : ℝ) ≤ p.iConvexComb fun a : ℝ≥0 => (a * (k - a) : ℝ)) ↔
      p = .single (k / 2).toNNReal := by
  have hle (a : ℝ≥0) : (a * (k - a) : ℝ) + (a - (k / 2).toNNReal) ^ 2 ≤
      (k / 2).toNNReal * (k - (k / 2).toNNReal) := by
    rcases le_total 0 k with hk | hk
    · rw [Real.coe_toNNReal _ (by linarith)]
      nlinarith
    · rw [Real.toNNReal_of_nonpos (by linarith)]
      have := mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg hk
      norm_num
      linarith
  constructor
  · intro h
    have hq (q : MixedStrategy ℝ≥0) : q.iConvexComb (fun a : ℝ≥0 => (a * (k - a) : ℝ)) ≤
        p.iConvexComb fun a : ℝ≥0 => (a * (k - a) : ℝ) :=
      (iConvexComb_mono fun a _ => h a).trans_eq (iConvexComb_const q _)
    refine eq_single fun a ha => ?_
    have h₁ := (iConvexComb_max_iff p _).mp hq a ha (k / 2).toNNReal
    have h₂ := hle a
    exact NNReal.eq (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm (by linarith) (sq_nonneg _))))
  · rintro rfl a
    rw [iConvexComb_single]
    have := sq_nonneg ((a : ℝ) - (k / 2).toNNReal)
    linarith [hle a]

private theorem average_sub (p : MixedStrategy ℝ≥0) (k a : ℝ) :
    (p.iConvexComb fun b : ℝ≥0 => (a * (k - b) : ℝ)) =
      a * (k - p.iConvexComb fun b : ℝ≥0 => (b : ℝ)) := by
  rw [iConvexComb_const_mul, iConvexComb_sub, iConvexComb_const]

variable {c : Bool → ℝ}

private theorem equilibrium_iff {x : Bool → MixedStrategy ℝ≥0} {y : MixedStrategy ℝ≥0} :
    (game c).IsBayesianEquilibrium (oneSidedProfile x y) ↔
      (∀ s, x s = .single ((2 - c s - y.iConvexComb fun b : ℝ≥0 => (b : ℝ)) / 2).toNNReal) ∧
        y = .single ((1 - ((x true).iConvexComb (fun a : ℝ≥0 => (a : ℝ)) +
          (x false).iConvexComb fun a : ℝ≥0 => (a : ℝ)) / 2) / 2).toNNReal := by
  refine isBayesianEquilibrium_oneSided_iff.trans (and_congr (forall_congr' fun s => ?_) ?_)
  · have hw : (StdSimplex.barycenter : StdSimplex ℝ Bool).weights s ≠ 0 := by
      simp [StdSimplex.weights_barycenter_apply]
    have h (a : ℝ≥0) : y.iConvexComb ((duopoly (c s)).payoff₁ a) =
        a * (2 - c s - (y.iConvexComb fun b : ℝ≥0 => (b : ℝ)) - a) := by
      rw [show (duopoly (c s)).payoff₁ a = fun b : ℝ≥0 => (a * (2 - c s - a - b) : ℝ) from
        funext fun b => by simp only [duopoly]; ring, average_sub]
      ring
    simp only [h, hw, ne_eq, not_false_iff, true_imp_iff]
    exact best_iff
  · have h₂ (b : ℝ≥0) (s : Bool) : ((x s).iConvexComb fun a => (duopoly (c s)).payoff₂ a b) =
        b * (1 - b - (x s).iConvexComb fun a : ℝ≥0 => (a : ℝ)) := by
      rw [← average_sub]
      exact iConvexComb_congr fun a _ => by simp only [duopoly]; ring
    have h₃ (k : ℝ) : (y.iConvexComb fun b : ℝ≥0 => (b * (1 - k - b) : ℝ)) =
        (y.iConvexComb fun b : ℝ≥0 => (b * (1 - b) : ℝ)) -
          k * y.iConvexComb fun b : ℝ≥0 => (b : ℝ) := by
      rw [← iConvexComb_const_mul, ← iConvexComb_sub]
      exact iConvexComb_congr fun b _ => by ring
    have h₄ (s : Bool) : ((x s).iConvexComb fun a => y.iConvexComb ((duopoly (c s)).payoff₂ a)) =
        (y.iConvexComb fun b : ℝ≥0 => (b * (1 - b) : ℝ)) -
          ((x s).iConvexComb fun a : ℝ≥0 => (a : ℝ)) * y.iConvexComb fun b : ℝ≥0 => (b : ℝ) := by
      rw [mul_comm, ← iConvexComb_const_mul]
      refine Eq.trans (iConvexComb_congr fun a _ => ?_)
        ((iConvexComb_sub ..).trans (congrArg (· - _) (iConvexComb_const ..)))
      rw [mul_comm, ← h₃]
      exact iConvexComb_congr fun b _ => by simp only [duopoly]; ring
    rw [← best_iff]
    refine forall_congr' fun b => ?_
    rw [average_coin, average_coin, h₂, h₂, h₄, h₄]
    have h₅ := h₃ (((x true).iConvexComb (fun a : ℝ≥0 => (a : ℝ)) +
      (x false).iConvexComb fun a : ℝ≥0 => (a : ℝ)) / 2)
    rw [h₅]
    refine iff_of_eq (congrArg₂ (· ≤ ·) ?_ ?_) <;> ring

/-- **The only equilibrium.** The first firm produces `quantity c s` at the cost `c s`. The second
firm produces a third of the mean cost of its rival.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 9.55. -/
theorem isBayesianEquilibrium_iff (hc : 0 ≤ meanCost c) (hq : ∀ s, 0 ≤ quantity c s)
    {x : Bool → MixedStrategy ℝ≥0} {y : MixedStrategy ℝ≥0} :
    (game c).IsBayesianEquilibrium (oneSidedProfile x y) ↔
      (∀ s, x s = .single (quantity c s).toNNReal) ∧ y = .single (meanCost c / 3).toNNReal := by
  have hT := hq true
  have hF := hq false
  rw [equilibrium_iff]
  simp only [Bool.forall_bool]
  unfold quantity meanCost at *
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    have e₁ := congrArg (fun p => p.iConvexComb fun a : ℝ≥0 => (a : ℝ)) h₁
    have e₂ := congrArg (fun p => p.iConvexComb fun a : ℝ≥0 => (a : ℝ)) h₂
    have e₃ := congrArg (fun p => p.iConvexComb fun a : ℝ≥0 => (a : ℝ)) h₃
    simp only [iConvexComb_single, Real.coe_toNNReal'] at e₁ e₂ e₃
    have hy : (y.iConvexComb fun b : ℝ≥0 => (b : ℝ)) = (c true + c false) / 2 / 3 := by
      generalize (y.iConvexComb fun b : ℝ≥0 => (b : ℝ)) = w at *
      generalize ((x true).iConvexComb fun b : ℝ≥0 => (b : ℝ)) = u at *
      generalize ((x false).iConvexComb fun b : ℝ≥0 => (b : ℝ)) = v at *
      rcases max_cases ((2 - c true - w) / 2) 0 with h | h <;>
      rcases max_cases ((2 - c false - w) / 2) 0 with h' | h' <;>
      rcases max_cases ((1 - (u + v) / 2) / 2) 0 with h'' | h'' <;>
      linarith
    refine ⟨⟨h₁.trans ?_, h₂.trans ?_⟩, h₃.trans ?_⟩
    · rw [hy]
      congr 2
      ring
    · rw [hy]
      congr 2
      ring
    · rw [hy, max_eq_left (by linarith)] at e₁ e₂
      rw [e₁, e₂]
      congr 2
      ring
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    rw [h₁, h₂, h₃]
    simp only [iConvexComb_single, Real.coe_toNNReal _ hT, Real.coe_toNNReal _ hF,
      Real.coe_toNNReal _ (div_nonneg hc zero_le_three)]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> congr 2 <;> ring

/-- The expected payoffs in the only equilibrium, before the cost is drawn. -/
noncomputable def equilibriumPayoff (c : Bool → ℝ) (i : TwoPlayer) : ℝ :=
  (game c).exAntePayoff (oneSidedProfile (fun s => .single (quantity c s).toNNReal)
    (.single (meanCost c / 3).toNNReal)) i

/-- The informed firm gets the mean square of its quantity. -/
theorem equilibriumPayoff_row (hc : 0 ≤ meanCost c) (hq : ∀ s, 0 ≤ quantity c s) :
    equilibriumPayoff c .row = (quantity c true ^ 2 + quantity c false ^ 2) / 2 := by
  refine (exAntePayoff_oneSided_row _ _).trans ?_
  simp only [average_coin, iConvexComb_single, duopoly, Real.coe_toNNReal _ (hq _),
    Real.coe_toNNReal _ (div_nonneg hc zero_le_three)]
  unfold quantity
  ring

/-- The other firm gets the square of its quantity. -/
theorem equilibriumPayoff_col (hc : 0 ≤ meanCost c) (hq : ∀ s, 0 ≤ quantity c s) :
    equilibriumPayoff c .col = (meanCost c / 3) ^ 2 := by
  refine (exAntePayoff_oneSided_col _ _).trans ?_
  simp only [average_coin, iConvexComb_single, duopoly, Real.coe_toNNReal _ (hq _),
    Real.coe_toNNReal _ (div_nonneg hc zero_le_three)]
  unfold quantity meanCost
  ring

private theorem meanCost_nonneg (h₀ : ∀ s, 0 ≤ c s) : 0 ≤ meanCost c :=
  div_nonneg (add_nonneg (h₀ _) (h₀ _)) zero_le_two

private theorem quantity_nonneg (h₁ : ∀ s, c s ≤ 3 / 2) (s : Bool) : 0 ≤ quantity c s := by
  unfold quantity meanCost
  linarith [h₁ s, h₁ true, h₁ false]

/-- No firm loses if the first firm learns its cost. Without this information, the first firm acts
on its mean cost. -/
theorem uninformed_le_private (h₀ : ∀ s, 0 ≤ c s) (h₁ : ∀ s, c s ≤ 3 / 2) (i : TwoPlayer) :
    equilibriumPayoff (fun _ => meanCost c) i ≤ equilibriumPayoff c i := by
  have hc := meanCost_nonneg h₀
  have hc' : meanCost c ≤ 3 / 2 := by
    unfold meanCost
    linarith [h₁ true, h₁ false]
  cases i
  · rw [equilibriumPayoff_row (meanCost_nonneg fun _ => hc) (quantity_nonneg fun _ => hc'),
      equilibriumPayoff_row hc (quantity_nonneg h₁)]
    unfold quantity meanCost
    linarith [sq_nonneg (c true - c false)]
  · rw [equilibriumPayoff_col (meanCost_nonneg fun _ => hc) (quantity_nonneg fun _ => hc'),
      equilibriumPayoff_col hc (quantity_nonneg h₁)]
    unfold meanCost
    linarith

/-- **No firm loses on average if the cost becomes public.** -/
theorem private_le_public (h₀ : ∀ s, 0 ≤ c s) (h₁ : ∀ s, c s ≤ 3 / 2) (i : TwoPlayer) :
    equilibriumPayoff c i ≤
      (equilibriumPayoff (fun _ => c true) i + equilibriumPayoff (fun _ => c false) i) / 2 := by
  have hm (s : Bool) := meanCost_nonneg (c := fun _ => c s) fun _ => h₀ s
  have hq (s : Bool) := quantity_nonneg (c := fun _ => c s) fun _ => h₁ s
  cases i
  · rw [equilibriumPayoff_row (hm _) (hq _), equilibriumPayoff_row (hm _) (hq _),
      equilibriumPayoff_row (meanCost_nonneg h₀) (quantity_nonneg h₁)]
    unfold quantity meanCost
    linarith [sq_nonneg (c true - c false)]
  · rw [equilibriumPayoff_col (hm _) (hq _), equilibriumPayoff_col (hm _) (hq _),
      equilibriumPayoff_col (meanCost_nonneg h₀) (quantity_nonneg h₁)]
    unfold meanCost
    linarith [sq_nonneg (c true - c false)]

/-- The costs `5 / 4` and `3 / 4`. -/
noncomputable def costs : Bool → ℝ
  | true => 5 / 4
  | false => 3 / 4

/-- The quantities `5 / 24` and `11 / 24` of the informed firm, and `1 / 3` of the other firm.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 9.55, (9.94)–(9.96). -/
theorem quantity_costs :
    quantity costs true = 5 / 24 ∧ quantity costs false = 11 / 24 ∧ meanCost costs / 3 = 1 / 3 := by
  norm_num [quantity, meanCost, costs]

/-- The uninformed firm gets `1 / 9` if the cost is private and `17 / 144` if it is public. -/
theorem equilibriumPayoff_costs :
    equilibriumPayoff costs .col = 1 / 9 ∧
      (equilibriumPayoff (fun _ => costs true) .col +
        equilibriumPayoff (fun _ => costs false) .col) / 2 = 17 / 144 := by
  have h₀ (s : Bool) : 0 ≤ costs s := by cases s <;> norm_num [costs]
  have h₁ (s : Bool) : costs s ≤ 3 / 2 := by cases s <;> norm_num [costs]
  rw [equilibriumPayoff_col (meanCost_nonneg h₀) (quantity_nonneg h₁),
    equilibriumPayoff_col (meanCost_nonneg fun _ => h₀ _) (quantity_nonneg fun _ => h₁ _),
    equilibriumPayoff_col (meanCost_nonneg fun _ => h₀ _) (quantity_nonneg fun _ => h₁ _)]
  norm_num [meanCost, costs]

end

end GameTheoryLib.Examples.PrivateCost
