module

public import GameTheoryLib.Dynamic.FutureSelves.Defs
public import Mathlib.Basic.Finite.Defs

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Data.Fintype.Lattice

/-!
# Equilibria between the selves

Backward induction gives an equilibrium between the selves. If the selves agree about the future up
to a factor, as under exponential discounting, then an equilibrium is best for every self among all
policies. Under quasi-hyperbolic discounting, each self puts a further weight `β` on the whole
future, and the selves disagree.
-/

namespace GameTheoryLib.FutureSelvesGame

public section

open Convexity MathlibExtras

variable {X A : Type*} {G : FutureSelvesGame X A}

/-- If every self has a best action against every behavior of the later selves, then there is an
equilibrium. -/
theorem exists_isEquilibrium_of_exists_min [Nonempty A]
    (h : ∀ t < G.horizon, ∀ p x, ∃ a, ∀ b, G.actionCost t p x a ≤ G.actionCost t p x b) :
    ∃ p, G.IsEquilibrium p := by
  -- Choose the actions backward in time. Earlier choices do not matter to later selves.
  suffices H : ∀ n, ∃ p : ℕ → X → A, ∀ t < G.horizon, G.horizon ≤ t + n →
      ∀ x a, G.selfCost t p x ≤ G.actionCost t p x a by
    obtain ⟨p, hp⟩ := H G.horizon
    exact ⟨p, fun t ht => hp t ht (Nat.le_add_left _ _)⟩
  intro n
  induction n with
  | zero => exact ⟨fun _ _ => Classical.arbitrary A, fun t ht h' => absurd ht (not_lt.mpr h')⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    rcases G.horizon.eq_zero_or_pos with h₀ | h₀
    · exact ⟨p, fun t ht => absurd ht (h₀ ▸ t.not_lt_zero)⟩
    choose a ha using h (G.horizon - (n + 1)) (by omega) p
    refine ⟨Function.update p (G.horizon - (n + 1)) a, fun t ht hn x b => ?_⟩
    have hlater (hr : G.horizon - (n + 1) ≤ t) (r : ℕ) (h' : t < r) :
        Function.update p (G.horizon - (n + 1)) a r = p r :=
      Function.update_of_ne (hr.trans_lt h').ne' _ _
    rw [selfCost_eq_actionCost ht, actionCost_congr (hlater (by omega))]
    by_cases hh : t = G.horizon - (n + 1)
    · subst hh
      rw [Function.update_self]
      exact ha x b
    · rw [Function.update_of_ne hh, ← selfCost_eq_actionCost ht]
      exact hp t ht (by omega) x b

/-- **Games against future selves have equilibria** if there are finitely many actions. -/
theorem exists_isEquilibrium [Finite A] [Nonempty A] (G : FutureSelvesGame X A) :
    ∃ p, G.IsEquilibrium p :=
  exists_isEquilibrium_of_exists_min fun t _ p x => Finite.exists_min (G.actionCost t p x)

variable (G) in
/-- Each self and the next one agree about the costs from the next time step onward, up to a
factor. Only the selves that act, and the costs before the horizon, matter. -/
@[expose] def IsTimeConsistent : Prop :=
  ∃ k : ℕ → ℝ, ∀ t, t + 1 < G.horizon → 0 ≤ k t ∧
    (∀ s, t < s → s < G.horizon → ∀ x a, G.stageCost t s x a = k t * G.stageCost (t + 1) s x a) ∧
    ∀ x, G.terminalCost t x = k t * G.terminalCost (t + 1) x

private theorem costFrom_eq_mul {t : ℕ} {k : ℝ}
    (hs : ∀ s, t < s → s < G.horizon → ∀ x a, G.stageCost t s x a = k * G.stageCost (t + 1) s x a)
    (hT : ∀ x, G.terminalCost t x = k * G.terminalCost (t + 1) x) (p : ℕ → X → A) (n : ℕ) {s : ℕ}
    (hts : t < s) (hn : s + n ≤ G.horizon) (x : X) :
    G.costFrom t p n s x = k * G.costFrom (t + 1) p n s x := by
  induction n generalizing s x with
  | zero => exact hT x
  | succ n ih =>
    rw [costFrom, costFrom, hs s hts (by omega), mul_add, ← iConvexComb_const_mul]
    exact congrArg _ (iConvexComb_congr fun y _ => ih (Nat.lt_succ_of_lt hts) (by omega) y)

/-- **If the selves agree, then an equilibrium is best for every self.** No self would prefer to
commit to another policy.

Reference: Strotz, *Myopia and Inconsistency in Dynamic Utility Maximization* (1955), the original
source on consistent planning. The statement here was not compared with it. -/
theorem IsEquilibrium.selfCost_le (hG : G.IsTimeConsistent) {p : ℕ → X → A} (hp : G.IsEquilibrium p)
    (t : ℕ) (q : ℕ → X → A) (x : X) : G.selfCost t p x ≤ G.selfCost t q x := by
  obtain ⟨k, hk⟩ := hG
  by_cases ht : G.horizon ≤ t
  · rw [selfCost, selfCost, Nat.sub_eq_zero_of_le ht]
    exact le_rfl
  replace ht := not_le.mp ht
  induction h : G.horizon - (t + 1) generalizing t x with
  | zero =>
    refine (hp t ht x (q t x)).trans_eq ?_
    rw [selfCost_eq_actionCost ht, actionCost, actionCost, h]
    rfl
  | succ n ih =>
    refine (hp t ht x (q t x)).trans ?_
    rw [selfCost_eq_actionCost ht, actionCost, actionCost]
    obtain ⟨hk₀, hs, hT⟩ := hk t (by omega)
    refine add_le_add_right (iConvexComb_mono fun y _ => ?_) _
    rw [costFrom_eq_mul hs hT p _ t.lt_succ_self (by omega),
      costFrom_eq_mul hs hT q _ t.lt_succ_self (by omega)]
    exact mul_le_mul_of_nonneg_left (ih (t + 1) y (by omega) (by omega)) hk₀

section QuasiHyperbolic

variable (T : ℕ) (transition : ℕ → X → A → StdSimplex ℝ X) (cost : ℕ → X → A → ℝ)
  (finalCost : X → ℝ) (β δ : ℝ)

/-- Quasi-hyperbolic discounting. Each self counts its present cost fully, and a cost after `n ≥ 1`
steps with the weight `β * δ ^ n`.

Reference: Laibson, *Golden Eggs and Hyperbolic Discounting* (1997). -/
@[expose] noncomputable def quasiHyperbolic : FutureSelvesGame X A where
  horizon := T
  transition := transition
  stageCost t s x a := if s = t then cost s x a else β * δ ^ (s - t) * cost s x a
  terminalCost t x := if T ≤ t then finalCost x else β * δ ^ (T - t) * finalCost x

/-- With `β = 1`, discounting is exponential and the selves agree. -/
theorem isTimeConsistent_quasiHyperbolic_one (hδ : 0 ≤ δ) :
    (quasiHyperbolic T transition cost finalCost 1 δ).IsTimeConsistent := by
  refine ⟨fun _ => δ, fun t ht => ⟨hδ, fun s hs _ x a => ?_, fun x => ?_⟩⟩
  · dsimp only [quasiHyperbolic]
    rw [ite_eq_right hs.ne', show s - t = s - (t + 1) + 1 by omega, pow_succ']
    split_ifs with h
    · subst h
      simp
    · ring
  · dsimp only [quasiHyperbolic] at ht ⊢
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show T - t = T - (t + 1) + 1 by omega,
      pow_succ']
    ring

end QuasiHyperbolic

end

end GameTheoryLib.FutureSelvesGame
