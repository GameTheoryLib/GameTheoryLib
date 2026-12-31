module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module

import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Games against future selves

A person decides at the times `0, …, T - 1`. At each time, their preferences can be different, so
the person is a sequence of selves. Each self controls only its own action, and judges the present
and the future by its own costs. It has to predict what the later selves will do, not what it would
like them to do. A policy is an equilibrium if no self gains by a change of its own action.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity

/-- A decision problem in which every self has its own costs. The next state is random and depends
on the state and the action. -/
structure FutureSelvesGame (X A : Type*) where
  /-- The number of decision times. -/
  horizon : ℕ
  /-- The law of the next state at a time, given the state and the action. -/
  transition : ℕ → X → A → StdSimplex ℝ X
  /-- `stageCost t s x a` is the cost of the action `a` in the state `x` at time `s`, in the
  judgment of the self at time `t`. -/
  stageCost : ℕ → ℕ → X → A → ℝ
  /-- The cost of the last state, in the judgment of the self at a given time. -/
  terminalCost : ℕ → X → ℝ

namespace FutureSelvesGame

variable {X A : Type*} (G : FutureSelvesGame X A)

/-- The expected cost of the policy `p` over the `n` decision times from time `s` on, in the
judgment of the self at time `t`. -/
noncomputable def costFrom (t : ℕ) (p : ℕ → X → A) : ℕ → ℕ → X → ℝ
  | 0, _, x => G.terminalCost t x
  | n + 1, s, x => G.stageCost t s x (p s x) +
      (G.transition s x (p s x)).iConvexComb (costFrom t p n (s + 1))

/-- The expected cost of the policy `p` for the self at time `t`, from now until the end. -/
noncomputable def selfCost (t : ℕ) (p : ℕ → X → A) (x : X) : ℝ :=
  G.costFrom t p (G.horizon - t) t x

/-- The expected cost for the self at time `t` if it takes the action `a` and the later selves
follow the policy `p`. -/
noncomputable def actionCost (t : ℕ) (p : ℕ → X → A) (x : X) (a : A) : ℝ :=
  G.stageCost t t x a +
    (G.transition t x a).iConvexComb (G.costFrom t p (G.horizon - (t + 1)) (t + 1))

/-- No self gains by a change of its own action, in any state, given what the later selves do.

Reference: Phelps & Pollak, *On Second-Best National Saving and Game-Equilibrium Growth* (1968), for
a game between generations with an infinite horizon. -/
def IsEquilibrium (p : ℕ → X → A) : Prop :=
  ∀ t < G.horizon, ∀ x a, G.selfCost t p x ≤ G.actionCost t p x a

variable {G}

/-- The future cost only depends on the later part of a policy. -/
theorem costFrom_congr {t n s : ℕ} {p q : ℕ → X → A} (h : ∀ r, s ≤ r → p r = q r) :
    G.costFrom t p n s = G.costFrom t q n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [costFrom, costFrom, h s le_rfl, ih fun r hr => h r (Nat.le_of_succ_le hr)]

/-- The cost of an action only depends on what the later selves do. -/
theorem actionCost_congr {t : ℕ} {p q : ℕ → X → A} (h : ∀ r, t < r → p r = q r) :
    G.actionCost t p = G.actionCost t q := by
  funext x a
  rw [actionCost, actionCost, costFrom_congr h]

/-- A self that follows the policy has the cost of its own action. -/
theorem selfCost_eq_actionCost {t : ℕ} (ht : t < G.horizon) (p : ℕ → X → A) (x : X) :
    G.selfCost t p x = G.actionCost t p x (p t x) := by
  rw [selfCost, show G.horizon - t = G.horizon - (t + 1) + 1 by omega]
  rfl

variable [DecidableEq X]

/-- Change the action of the self at time `t` in the state `x`. -/
def deviate (p : ℕ → X → A) (t : ℕ) (x : X) (a : A) : ℕ → X → A :=
  Function.update p t (Function.update (p t) x a)

/-- If one self changes its own action, then it has the cost of the new action. -/
theorem selfCost_deviate {t : ℕ} (ht : t < G.horizon) (p : ℕ → X → A) (x : X) (a : A) :
    G.selfCost t (deviate p t x a) x = G.actionCost t p x a := by
  have h (r : ℕ) (hr : t < r) : deviate p t x a r = p r := Function.update_of_ne hr.ne' _ _
  rw [selfCost_eq_actionCost ht, actionCost_congr h]
  simp [deviate]

/-- The strategic game in which each self in each state is a separate player.

There is a player for every time, also after the horizon, so the set of players is infinite. Results
that need finitely many players, such as those on mixed strategies, do not apply to this game. -/
noncomputable def agentGame (G : FutureSelvesGame X A) : StrategicGame (ℕ × X) ℝ where
  strategy _ := A
  payoff p z := -G.selfCost z.1 (fun t x => p (t, x)) z.2

/-- Equilibria between the selves are the pure Nash equilibria of the game between all agents. -/
theorem isEquilibrium_iff_isNashEquilibrium {p : ℕ → X → A} :
    G.IsEquilibrium p ↔ G.agentGame.IsNashEquilibrium fun z => p z.1 z.2 := by
  have hdev (t : ℕ) (x : X) (a : A) :
      (fun s y => Function.update (fun z : ℕ × X => p z.1 z.2) (t, x) a (s, y)) =
        deviate p t x a := by
    funext s y
    by_cases hs : s = t
    · subst hs
      by_cases hy : y = x
      · subst hy
        simp [deviate]
      · rw [Function.update_of_ne (by simp [hy])]
        simp [deviate, hy]
    · rw [Function.update_of_ne (by simp [hs])]
      simp [deviate, hs]
  have hpay (t : ℕ) (x : X) (a : A) :
      G.agentGame.payoff (StrategicGame.deviate (G := G.agentGame) (fun z => p z.1 z.2) (t, x) a)
        (t, x) = -G.selfCost t (deviate p t x a) x :=
    congrArg (fun q => -G.selfCost t q x) (hdev t x a)
  refine ⟨fun h z a => ?_, fun h t ht x a => ?_⟩
  · obtain ⟨t, x⟩ := z
    refine (hpay t x a).trans_le (neg_le_neg ?_)
    by_cases ht : t < G.horizon
    · exact (h t ht x a).trans_eq (selfCost_deviate ht p x a).symm
    · rw [selfCost, selfCost, Nat.sub_eq_zero_of_le (not_lt.mp ht)]
      exact le_rfl
  · have := neg_le_neg_iff.mp ((hpay t x a).symm.trans_le (h (t, x) a))
    rwa [selfCost_deviate ht] at this

end FutureSelvesGame

end

end GameTheoryLib
