module

public import GameTheoryLib.Dynamic.FutureSelves.Equilibrium

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A task with a deadline

A task costs 3 today and 5 tomorrow, and missing the deadline costs 8. Each self counts later costs
with the weight one half. Today, the best plan is to do the task tomorrow, for a cost of 5/2 as seen
from today. But tomorrow's self would rather miss the deadline, since it counts 8 as 4. Today's self
knows this and does the task at once, for a cost of 3. So it cannot carry out its best plan.
-/

namespace GameTheoryLib.Examples.Deadline

public section

open Convexity FutureSelvesGame

/-- The state says if the task is done, and the action if the person does it now. -/
@[expose] noncomputable def game : FutureSelvesGame Bool Bool :=
  quasiHyperbolic 2 (fun _ x a => .single (x || a))
    (fun t x a => if x = false ∧ a = true then (if t = 0 then 3 else 5) else 0)
    (fun x => if x then 0 else 8) (1 / 2) 1

/-- Wait today and do the task tomorrow. -/
@[expose] def bestPlan : ℕ → Bool → Bool := fun t _ => t = 1

private theorem actionCost_one (p : ℕ → Bool → Bool) (x a : Bool) :
    game.actionCost 1 p x a = if x then 0 else if a then 5 else 4 := by
  cases x <;> cases a <;> norm_num [actionCost, game, quasiHyperbolic, costFrom]

private theorem actionCost_zero (p : ℕ → Bool → Bool) (x a : Bool) :
    game.actionCost 0 p x a =
      if x then 0 else if a then 3 else if p 1 false then 5 / 2 else 4 := by
  cases x <;> cases a <;> cases h : p 1 false <;>
    norm_num [actionCost, game, quasiHyperbolic, costFrom, h]

/-- In every equilibrium, the task is done today, because tomorrow's self would not do it. -/
theorem isEquilibrium_iff (p : ℕ → Bool → Bool) :
    game.IsEquilibrium p ↔ p 0 false = true ∧ p 1 false = false := by
  have h (t : ℕ) (ht : t < 2) := selfCost_eq_actionCost (G := game) ht p
  constructor
  · intro hp
    have h₁ := hp 1 (by decide) false false
    rw [h 1 (by decide), actionCost_one, actionCost_one] at h₁
    have hw : p 1 false = false := by
      by_contra hw
      rw [Bool.eq_true_of_not_eq_false hw] at h₁
      norm_num at h₁
    refine ⟨?_, hw⟩
    have h₀ := hp 0 (by decide) false true
    rw [h 0 (by decide), actionCost_zero, actionCost_zero, hw] at h₀
    by_contra hd
    rw [Bool.eq_false_of_not_eq_true hd] at h₀
    norm_num at h₀
  · rintro ⟨h₀, h₁⟩ t ht x a
    rw [h t ht]
    obtain rfl | rfl : t = 0 ∨ t = 1 := by
      have : t < 2 := ht
      omega
    · rw [actionCost_zero, actionCost_zero, h₁]
      cases x <;> cases a <;> norm_num [h₀]
    · rw [actionCost_one, actionCost_one]
      cases x <;> cases a <;> norm_num [h₁]

/-- Today's self pays 3 in every equilibrium. -/
theorem selfCost_of_isEquilibrium {p : ℕ → Bool → Bool} (hp : game.IsEquilibrium p) :
    game.selfCost 0 p false = 3 := by
  rw [selfCost_eq_actionCost (show 0 < game.horizon from Nat.two_pos), actionCost_zero,
    ((isEquilibrium_iff p).mp hp).1]
  norm_num

/-- With a commitment to the best plan, today's self would pay 5/2. -/
theorem selfCost_bestPlan : game.selfCost 0 bestPlan false = 5 / 2 := by
  rw [selfCost_eq_actionCost (show 0 < game.horizon from Nat.two_pos), actionCost_zero]
  norm_num [bestPlan]

/-- The selves disagree about the future. -/
theorem not_isTimeConsistent : ¬ game.IsTimeConsistent := by
  intro h
  obtain ⟨p, hp⟩ := game.exists_isEquilibrium
  have := hp.selfCost_le h 0 bestPlan false
  rw [selfCost_of_isEquilibrium hp, selfCost_bestPlan] at this
  norm_num at this

end

end GameTheoryLib.Examples.Deadline
