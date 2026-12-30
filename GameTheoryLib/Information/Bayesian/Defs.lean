module

public import GameTheoryLib.NormalForm.MixedStrategy

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith

/-!
# Bayesian games

Nature draws one type for every player from a common prior. Each player learns only their own type
and then chooses an action. The payoffs depend on all types and all actions. The actions that are
available to a player may depend on their type.

A profile is a Nash equilibrium if no player gains before they learn their type. It is a Bayesian
equilibrium if no type of a player gains. Both conditions are equivalent (Harsanyi). Types of
probability zero need no special treatment: their conditional payoff is zero by convention.

The prior has finite support, but type sets and action sets can be infinite.
-/

namespace GameTheoryLib

public section

open Convexity Function MathlibExtras StrategicGame

/-- A game with incomplete information and a common prior: `N` are the players, and `T i` are the
types of player `i`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 9.39. -/
structure BayesianGame (N : Type*) (T : N → Type*) where
  /-- The actions of player `i` with type `τ`. -/
  action : (i : N) → T i → Type*
  /-- The law of the type profile. -/
  prior : StdSimplex ℝ (∀ i, T i)
  /-- The payoffs at a type profile. -/
  payoff : (t : ∀ i, T i) → (∀ i, action i (t i)) → N → ℝ

namespace BayesianGame

variable {N : Type*} {T : N → Type*} (G : BayesianGame N T)

/-- The game that is played at the type profile `t`. -/
@[expose]
def stateGame (t : ∀ i, T i) : StrategicGame N ℝ where
  strategy i := G.action i (t i)
  payoff := G.payoff t

/-- A behavior strategy: one mixture for every type.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), (9.59). -/
abbrev Strategy (i : N) := ∀ τ : T i, MixedStrategy (G.action i τ)

/-- One behavior strategy for every player. -/
abbrev Profile := ∀ i, G.Strategy i

/-- A pure strategy as a behavior strategy. -/
@[expose]
noncomputable def pure (a : ∀ i τ, G.action i τ) : G.Profile := fun i τ => .single (a i τ)

variable [Fintype N] [DecidableEq N]

/-- The expected payoff of player `i` at the types `t`. -/
@[expose]
noncomputable def statePayoff (σ : G.Profile) (i : N) (t : ∀ i, T i) : ℝ :=
  (G.stateGame t).expectedPayoff (fun j => σ j (t j)) i

/-- The expected payoff before the types are drawn.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), (9.62). -/
@[expose]
noncomputable def exAntePayoff (σ : G.Profile) (i : N) : ℝ :=
  G.prior.iConvexComb (G.statePayoff σ i)

/-- The probability of a type. -/
@[expose]
noncomputable def typeWeight (i : N) (τ : T i) : ℝ := eventWeight G.prior {t | t i = τ}

/-- The conditional expected payoff of player `i` given their type. It is zero for types of
probability zero.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), (9.63). -/
@[expose]
noncomputable def interimPayoff (σ : G.Profile) (i : N) (τ : T i) : ℝ :=
  G.prior.iConvexComb ({t | t i = τ}.indicator (G.statePayoff σ i)) / G.typeWeight i τ

/-- For a type of positive probability, the interim payoff is the average over the conditional law
of the types. -/
theorem interimPayoff_eq_condOn (σ : G.Profile) {i : N} {τ : T i} (h : G.typeWeight i τ ≠ 0) :
    G.interimPayoff σ i τ = (condOn G.prior {t | t i = τ}).iConvexComb (G.statePayoff σ i) := by
  rw [interimPayoff, ← eventWeight_mul_iConvexComb_condOn, mul_comm]
  exact mul_div_cancel_right₀ _ h

omit [Fintype N] [DecidableEq N] in
/-- Types have nonnegative probability. -/
theorem typeWeight_nonneg (i : N) (τ : T i) : 0 ≤ G.typeWeight i τ := by
  refine (iConvexComb_const G.prior (0 : ℝ)).symm.trans_le (iConvexComb_mono fun t _ => ?_)
  by_cases ht : t i = τ <;> simp [ht]

omit [Fintype N] [DecidableEq N] in
private theorem indicator_eq_zero {i : N} {τ : T i} (h : G.typeWeight i τ = 0)
    (f : (∀ i, T i) → ℝ) : G.prior.iConvexComb ({t | t i = τ}.indicator f) = 0 := by
  rw [← eventWeight_mul_iConvexComb_condOn]
  exact mul_eq_zero_of_left h _

private theorem typeWeight_mul_interimPayoff (σ : G.Profile) (i : N) (τ : T i) :
    G.typeWeight i τ * G.interimPayoff σ i τ =
      G.prior.iConvexComb ({t | t i = τ}.indicator (G.statePayoff σ i)) := by
  by_cases h : G.typeWeight i τ = 0
  · rw [h, zero_mul, G.indicator_eq_zero h]
  · exact mul_div_cancel₀ _ h

/-- Interim payoffs are compared without dividing by the probability of the type. -/
theorem interimPayoff_le_iff {σ σ' : G.Profile} {i : N} {τ : T i} :
    G.interimPayoff σ i τ ≤ G.interimPayoff σ' i τ ↔
      G.prior.iConvexComb ({t | t i = τ}.indicator (G.statePayoff σ i)) ≤
        G.prior.iConvexComb ({t | t i = τ}.indicator (G.statePayoff σ' i)) := by
  rcases (G.typeWeight_nonneg i τ).eq_or_lt with h | h
  · simp only [interimPayoff, G.indicator_eq_zero h.symm, le_refl]
  · exact div_le_div_iff_of_pos_right h

/-- The payoff of a pure profile at given types. -/
theorem statePayoff_pure (a : ∀ i τ, G.action i τ) (i : N) (t : ∀ i, T i) :
    G.statePayoff (G.pure a) i t = G.payoff t (fun j => a j (t j)) i :=
  (G.stateGame t).expectedPayoff_single (fun j => a j (t j)) i

/-- The expected payoff is the average of the interim payoffs over the own types.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), (9.65). -/
theorem exAntePayoff_eq_sum (σ : G.Profile) (i : N) [Fintype (T i)] :
    G.exAntePayoff σ i = ∑ τ, G.typeWeight i τ * G.interimPayoff σ i τ := by
  classical
  simp only [typeWeight_mul_interimPayoff, ← iConvexComb_finsetSum]
  refine iConvexComb_congr fun t _ => ?_
  simp [Set.indicator_apply]

/-- Player `i` changes their mixture for the type `τ` only. -/
@[expose]
noncomputable def deviateAt [∀ i, DecidableEq (T i)] (σ : G.Profile) (i : N) (τ : T i)
    (p : MixedStrategy (G.action i τ)) : G.Profile :=
  update σ i (update (σ i) τ p)

/-- The payoff if one type leaves a pure profile, at types where they are present. -/
theorem statePayoff_deviateAt_pure [∀ i, DecidableEq (T i)] (s : ∀ i τ, G.action i τ) (i : N)
    (t : ∀ i, T i) (b : G.action i (t i)) :
    G.statePayoff (G.deviateAt (G.pure s) i (t i) (.single b)) i t =
      G.payoff t (update (fun j => s j (t j)) i b) i := by
  refine Eq.trans (congrArg (fun μ => (G.stateGame t).expectedPayoff μ i) (funext fun j => ?_))
    ((G.stateGame t).expectedPayoff_single (update (fun j => s j (t j)) i b) i)
  rcases eq_or_ne j i with rfl | hj
  · have h : G.deviateAt (G.pure s) j (t j) (.single b) j (t j) = .single b := by
      simp [deviateAt]
    exact h.trans (congrArg StdSimplex.single
      (update_self (β := fun j => G.action j (t j)) ..).symm)
  · have h : G.deviateAt (G.pure s) i (t i) (.single b) j (t j) = .single (s j (t j)) := by
      simp [deviateAt, pure, hj]
    exact h.trans (congrArg StdSimplex.single
      (update_of_ne (β := fun j => G.action j (t j)) hj b fun j => s j (t j)).symm)

/-- No type of a player gains from another action, given what they know.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 9.49. -/
@[expose]
def IsBayesianEquilibrium [∀ i, DecidableEq (T i)] (σ : G.Profile) : Prop :=
  ∀ i τ (a : G.action i τ),
    G.interimPayoff (G.deviateAt σ i τ (.single a)) i τ ≤ G.interimPayoff σ i τ

/-- The game before the types are drawn. The players choose behavior strategies. -/
@[expose]
noncomputable def exAnteGame : StrategicGame N ℝ where
  strategy := G.Strategy
  payoff := G.exAntePayoff

/-- Only the mixture of the own type matters after the type is known. -/
private theorem statePayoff_update (σ : G.Profile) (i : N) (s : G.Strategy i) (t : ∀ i, T i) :
    G.statePayoff (update σ i s) i t =
      (s (t i)).iConvexComb fun a =>
        (G.stateGame t).expectedPayoff (deviate (G := (G.stateGame t).mixedExtension)
          (fun j => σ j (t j)) i (.single a)) i := by
  refine Eq.trans ?_ ((G.stateGame t).expectedPayoff_update (fun j => σ j (t j)) i (s (t i)))
  refine congrArg (fun μ => (G.stateGame t).expectedPayoff μ i) (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · exact (congrFun (update_self ..) (t j)).trans
      (deviate_self (G := (G.stateGame t).mixedExtension) ..).symm
  · exact (congrFun (update_of_ne hj ..) (t j)).trans
      (deviate_of_ne (G := (G.stateGame t).mixedExtension) (fun j => σ j (t j)) (s (t i)) hj).symm

private theorem interimPayoff_congr {σ σ' : G.Profile} {i : N} {τ : T i}
    (h : ∀ t : ∀ i, T i, t i = τ → G.statePayoff σ i t = G.statePayoff σ' i t) :
    G.interimPayoff σ i τ = G.interimPayoff σ' i τ := by
  refine congrArg (· / _) (iConvexComb_congr fun t _ => ?_)
  by_cases ht : t i = τ
  · simp [ht, h t ht]
  · simp [ht]

variable [∀ i, DecidableEq (T i)]

private theorem interimPayoff_update (σ : G.Profile) (i : N) (s : G.Strategy i) (τ : T i) :
    G.interimPayoff (update σ i s) i τ = G.interimPayoff (G.deviateAt σ i τ (s τ)) i τ :=
  G.interimPayoff_congr fun t ht => by
    subst ht
    rw [deviateAt, statePayoff_update, statePayoff_update, update_self]

/-- The interim payoff is linear in the own mixture. -/
theorem interimPayoff_deviateAt (σ : G.Profile) (i : N) (τ : T i)
    (p : MixedStrategy (G.action i τ)) : G.interimPayoff (G.deviateAt σ i τ p) i τ =
      p.iConvexComb fun a => G.interimPayoff (G.deviateAt σ i τ (.single a)) i τ := by
  have h (t : ∀ i, T i) : ({t | t i = τ} : Set (∀ i, T i)).indicator
      (G.statePayoff (G.deviateAt σ i τ p) i) t = p.iConvexComb fun a =>
        ({t | t i = τ} : Set (∀ i, T i)).indicator
          (G.statePayoff (G.deviateAt σ i τ (.single a)) i) t := by
    by_cases ht : t i = τ
    · subst ht
      simp [deviateAt, statePayoff_update]
    · simp [ht]
  simp only [interimPayoff, h, div_eq_inv_mul, iConvexComb_const_mul]
  congr 1
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {G} in
/-- In a Bayesian equilibrium, no type gains from another mixture. -/
theorem IsBayesianEquilibrium.interimPayoff_le {σ : G.Profile} (h : G.IsBayesianEquilibrium σ)
    (i : N) (τ : T i) (p : MixedStrategy (G.action i τ)) :
    G.interimPayoff (G.deviateAt σ i τ p) i τ ≤ G.interimPayoff σ i τ := by
  rw [interimPayoff_deviateAt]
  exact (iConvexComb_mono fun a _ => h i τ a).trans_eq (iConvexComb_const p _)

/-- **Nash equilibria before the types are drawn are the Bayesian equilibria.** Types of
probability zero are allowed.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 9.53, after Harsanyi
(1967). -/
theorem isNashEquilibrium_exAnteGame_iff [∀ i, Finite (T i)] {σ : G.Profile} :
    G.exAnteGame.IsNashEquilibrium σ ↔ G.IsBayesianEquilibrium σ := by
  let (i : N) := Fintype.ofFinite (T i)
  refine ⟨fun h i τ a => ?_, fun h i (s : G.Strategy i) => ?_⟩
  · have hle : G.exAntePayoff (G.deviateAt σ i τ (.single a)) i ≤ G.exAntePayoff σ i :=
      h i (update (σ i) τ (.single a))
    rcases (G.typeWeight_nonneg i τ).eq_or_lt with hτ | hτ
    · simp [interimPayoff, ← hτ]
    rw [exAntePayoff_eq_sum, exAntePayoff_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ τ),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ τ)] at hle
    have hrest : ∀ τ' ∈ Finset.univ.erase τ,
        G.typeWeight i τ' * G.interimPayoff (G.deviateAt σ i τ (.single a)) i τ' =
          G.typeWeight i τ' * G.interimPayoff σ i τ' := fun τ' hτ' => by
      rw [deviateAt, interimPayoff_update, update_of_ne (Finset.ne_of_mem_erase hτ'), deviateAt,
        update_eq_self, update_eq_self]
    rw [Finset.sum_congr rfl hrest] at hle
    exact le_of_mul_le_mul_left (by linarith) hτ
  · change G.exAntePayoff (update σ i s) i ≤ G.exAntePayoff σ i
    rw [exAntePayoff_eq_sum, exAntePayoff_eq_sum]
    refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (G.typeWeight_nonneg i τ)
    rw [interimPayoff_update]
    exact h.interimPayoff_le i τ (s τ)

end BayesianGame

end

end GameTheoryLib
