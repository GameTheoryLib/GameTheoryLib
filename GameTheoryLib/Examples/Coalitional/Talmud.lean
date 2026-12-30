module

public import GameTheoryLib.Coalitional.Bankruptcy
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three widows

A man owes his three widows `100`, `200` and `300`. The Talmud divides three different estates among
them. A small estate is divided equally, and an estate of half of all claims proportionally. An
estate between them is divided in a way that looks like neither rule. All three divisions are the
nucleolus of the bankruptcy game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Section 21.8.
-/

namespace GameTheoryLib.Examples.Talmud

@[expose] public section

open CoalitionalGame

/-- Two people hold a garment. One claims all of it, and the other one claims half. The first one
receives three quarters. -/
theorem garment : contestedGarment 1 1 (1 / 2) = 3 / 4 ∧ contestedGarment 1 (1 / 2) 1 = 1 / 4 := by
  norm_num [contestedGarment]

/-- The claims of the three widows. -/
def claims : Fin 3 → ℝ := ![100, 200, 300]

theorem sum_claims : ∑ i, claims i = 600 := by
  norm_num [claims, Fin.sum_univ_three]

/-- The game in which the widows share the estate `E`. -/
noncomputable def game (E : ℝ) (h : E ≤ 600) : CoalitionalGame (Fin 3) ℝ :=
  bankruptcy E claims (h.trans_eq sum_claims.symm)

private theorem nucleolus_eq_of_min {E l : ℝ} (h₀ : 0 ≤ E) (h : E ≤ 600) {x : Fin 3 → ℝ}
    (hx : x = fun i => min (claims i / 2) l) (hE : ∑ i, x i = E) : (game E h).nucleolus = {x} := by
  subst hx
  refine nucleolus_subsingleton.eq_singleton_of_mem (min_half_mem_nucleolus_bankruptcy h₀ ?_ hE)
  intro i
  fin_cases i <;> norm_num [claims]

/-- The widows share a small estate equally. -/
theorem nucleolus_100 : (game 100 (by norm_num)).nucleolus = {![100 / 3, 100 / 3, 100 / 3]} := by
  refine nucleolus_eq_of_min (l := 100 / 3) (by norm_num) _ ?_
    (by norm_num [Fin.sum_univ_three])
  ext i
  fin_cases i <;> norm_num [claims]

/-- With this estate, the first widow receives half of her claim, and the others share the rest
equally. -/
theorem nucleolus_200 : (game 200 (by norm_num)).nucleolus = {![50, 75, 75]} := by
  refine nucleolus_eq_of_min (l := 75) (by norm_num) _ ?_ (by norm_num [Fin.sum_univ_three])
  ext i
  fin_cases i <;> norm_num [claims]

/-- If the estate is half of all claims, each widow receives half of her claim. -/
theorem nucleolus_300 : (game 300 (by norm_num)).nucleolus = {![50, 100, 150]} := by
  refine nucleolus_eq_of_min (l := 150) (by norm_num) _ ?_ (by norm_num [Fin.sum_univ_three])
  ext i
  fin_cases i <;> norm_num [claims]

end

end GameTheoryLib.Examples.Talmud
