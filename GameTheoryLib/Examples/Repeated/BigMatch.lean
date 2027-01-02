module

public import GameTheoryLib.Repeated.Stochastic.Undiscounted
public import Mathlib.Basic.Sign.Basic

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Big Match

Two players repeat matching pennies until the column player, the maximizer, chooses `true` for the
first time. The payoff of that stage is then repeated forever. All normalized discounted values are
zero at the start, and so is the uniform value. The column player can thus secure almost zero on
average, but every stationary strategy fails: the row player can press the average down to almost
`-1`. So the strategies of Mertens and Neyman must remember the past payoffs.
-/

namespace GameTheoryLib.Examples.BigMatch

public section

open Convexity MathlibExtras MatrixGame Set StochasticValue ZeroSumStochasticGame

/-- The payoff of matching pennies for the column player: a match pays one. -/
@[expose]
def outcome (u w : Bool) : SignType := if u = w then 1 else -1

/-- The match runs in state `0`. The states `1` and `-1` are absorbing and repeat the payoff of the
last stage. The discount factor is a placeholder.

Reference: Mertens, *Stochastic Games* (Handbook of Game Theory, ch. 47), §2, after Blackwell &
Ferguson, *The Big Match* (1968). -/
@[expose]
noncomputable def game : ZeroSumStochasticGame SignType Bool Bool where
  cost s u w := if s = 0 then outcome u w else s
  transition s u w := .single (if s = 0 ∧ w = true then outcome u w else s)
  discount := 0
  discount_nonneg := le_rfl
  discount_lt_one := one_pos

private theorem stageMatrix_eq (l : ℝ) (s : SignType) :
    stageMatrix game.cost (fun s u w => (game.transition s u w).weights) l (fun s => (s : ℝ)) s =
      fun u w => l * game.cost s u w + (1 - l) *
        ((if s = 0 ∧ w = true then outcome u w else s : SignType) : ℝ) := by
  ext u w
  have h := iConvexComb_eq_univ_sum (game.transition s u w) fun t => (t : ℝ)
  rw [game, iConvexComb_single] at h
  rw [stageMatrix, h]
  rfl

/-- The normalized discounted value of the match is zero for every discount rate. -/
theorem normalizedValue_eq {l : ℝ} (hl : l ∈ Ioc 0 1) :
    game.normalizedValue l = fun s : SignType => (s : ℝ) := by
  refine normalizedValue_eq_of_isDiscountedValue hl fun s => ?_
  have hl₀ : 0 < 1 + l := by linarith [hl.1]
  rcases eq_or_ne s 0 with rfl | hs
  · refine ⟨⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num, fun w => ?_⟩,
      fun w => if w then l / (1 + l) else 1 / (1 + l), fun w => ?_, ?_, fun u => ?_⟩
    · rw [stageMatrix_eq]
      cases w <;> simp [game, outcome]
      linarith
    · have := hl.1.le
      dsimp only
      split_ifs <;> positivity
    · simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      field_simp
      ring
    · rw [stageMatrix_eq]
      cases u <;> simp [game, outcome] <;> field_simp <;> linarith
  · have h (u w : Bool) : stageMatrix game.cost (fun s u w => (game.transition s u w).weights) l
        (fun s => (s : ℝ)) s u w = s := by
      rw [stageMatrix_eq]
      simp only [game, hs, false_and, ite_false]
      ring
    refine ⟨⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num, fun w => ?_⟩,
      fun _ => 1 / 2, fun _ => by norm_num, by norm_num, fun u => ?_⟩
    all_goals
      simp only [h, Fintype.sum_bool]
      linarith

/-- The uniform value of the match is zero.

Reference: Blackwell & Ferguson, *The Big Match* (1968). -/
theorem isUniformValue : game.IsUniformValue fun s : SignType => (s : ℝ) := by
  have h : game.limitValue = fun s : SignType => (s : ℝ) := by
    funext s
    refine tendsto_nhds_unique (game.tendsto_normalizedValue s)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with l hl
    rw [normalizedValue_eq hl]
  exact h ▸ game.isUniformValue_limitValue

/-- **Stationary strategies fail.** Against every stationary strategy of the column player, the
row player has an answer for which the average payoff of long matches is almost `-1`.

Reference: Mertens, *Stochastic Games* (Handbook of Game Theory, ch. 47), §2. -/
theorem stationary_fails (q : SignType → MixedStrategy Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ (σ : Strategy SignType Bool Bool Bool) (N : ℕ), ∀ n ≥ N,
      game.averageCost 0 σ (stationary q) n ≤ -1 + ε := by
  let x := (q 0).weights true
  have hx : 0 ≤ x := (q 0).nonneg _
  have hq : (q 0).weights false = 1 - x := by
    have := (q 0).total
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_bool] at this
    linarith
  -- The fixed action `u` keeps the total payoff of `n` stages below `c - n`.
  have key (u : Bool) (c : ℝ) (hc : 0 ≤ c) (hu : x = 0 ∨ u = false)
      (h : (1 - x) * (outcome u false + 1 + c) ≤ c) (n : ℕ) :
      ∫ y, ∑ t ∈ Finset.range n, game.stage 0 t y
        ∂game.pathMeasure 0 (fun _ _ => .single u) (stationary q) ≤ c - n := by
    let V (k : ℕ) (s : SignType) : ℝ := (if s = 0 then c else if s = 1 then 2 * k else 0) - k
    have hV₀ (s : SignType) : 0 ≤ V 0 s := by
      simp only [V, Nat.cast_zero, mul_zero, sub_zero]
      split_ifs <;> first | exact hc | exact le_rfl
    refine (game.integral_sum_stage_le hV₀ 0 (fun k n h' => ?_) n).trans_eq (by simp [V])
    have hstep (w : Bool) : (game.transition (current h') u w).iConvexComb (fun y =>
        game.cost (current h') u w + V k y) = game.cost (current h') u w +
          V k (if current h' = 0 ∧ w = true then outcome u w else current h') := by
      rw [game, iConvexComb_single]
    rw [stepDist_average, iConvexComb_single]
    simp only [hstep, stationary]
    rcases eq_or_ne (current h') 0 with hs | hs
    · rw [hs, iConvexComb_eq_univ_sum, Fintype.sum_bool, hq]
      have hx' : (q 0).weights true = x := rfl
      rw [hx']
      rcases hu with hu | rfl
      · rw [hu] at h ⊢
        simp only [game, V, Nat.cast_add, Nat.cast_one] at h ⊢
        simp only [ite_true, Bool.false_eq_true, and_false, ite_false] at h ⊢
        linarith
      · simp [game, V, outcome] at h ⊢
        nlinarith
    · have h₁ (w : Bool) : game.cost (current h') u w +
          V k (if current h' = 0 ∧ w = true then outcome u w else current h') =
            V (k + 1) (current h') := by
        simp only [game, V, hs, false_and, ite_false, Nat.cast_add, Nat.cast_one]
        generalize current h' = s at hs
        cases s <;> simp at hs ⊢; ring
      simp only [h₁, iConvexComb_const, le_refl]
  obtain ⟨u, c, h⟩ : ∃ (u : Bool) (c : ℝ), ∀ n : ℕ, ∫ y, ∑ t ∈ Finset.range n, game.stage 0 t y
      ∂game.pathMeasure 0 (fun _ _ => .single u) (stationary q) ≤ c - n := by
    rcases hx.eq_or_lt with hx₀ | hx₀
    · exact ⟨true, 0, key true 0 le_rfl (.inl hx₀.symm) (by simp [outcome])⟩
    · have hx₁ : 0 ≤ 1 - x := hq ▸ (q 0).nonneg _
      refine ⟨false, 2 * (1 - x) / x, key false _ (by positivity) (.inr rfl) (le_of_eq ?_)⟩
      simp only [outcome, ite_true, SignType.coe_one]
      field_simp
      ring
  refine ⟨fun _ _ => .single u, max 1 ⌈c / ε⌉₊, fun n hn => ?_⟩
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast one_pos.trans_le ((le_max_left _ _).trans hn)
  have hc : c ≤ n * ε := (div_le_iff₀ hε).mp (Nat.ceil_le.mp ((le_max_right _ _).trans hn))
  rw [averageCost, div_le_iff₀ hn₀]
  linarith [h n]

end

end GameTheoryLib.Examples.BigMatch
