module

public import GameTheoryLib.Information.Bayesian.Defs
public import Mathlib.Data.Fintype.Sigma

import GameTheoryLib.MathlibExtras.ProductLaw
import GameTheoryLib.NormalForm.Existence

/-!
# The agent form and the existence of Bayesian equilibria

In the agent form of a Bayesian game, every type of every player is a player of their own. Its
mixed Nash equilibria are the Bayesian equilibria. So every Bayesian game with finitely many
types and actions has an equilibrium.
-/

namespace GameTheoryLib.BayesianGame

public section

open Convexity Function MathlibExtras StrategicGame

variable {N : Type*} {T : N → Type*} (G : BayesianGame N T)

/-- The strategic game in which the types are the players. A type receives their interim payoff.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Definition 9.50. -/
@[expose]
noncomputable def agentForm : StrategicGame (Σ i, T i) ℝ where
  strategy k := G.action k.1 k.2
  payoff a k := G.prior.iConvexComb ({t | t k.1 = k.2}.indicator fun t =>
    G.payoff t (fun j => a ⟨j, t j⟩) k.1) / G.typeWeight k.1 k.2

/-- One mixture for every type, as a mixed profile of the agent form. -/
@[expose]
noncomputable def agentProfile (σ : G.Profile) :
    ∀ k, MixedStrategy (G.agentForm.strategy k) :=
  fun k => σ k.1 k.2

private theorem iConvexComb_comm {α β : Type*} (p : StdSimplex ℝ α) (q : StdSimplex ℝ β)
    (f : α → β → ℝ) : (p.iConvexComb fun a => q.iConvexComb (f a)) =
      q.iConvexComb fun b => p.iConvexComb fun a => f a b := by
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Fintype N] [DecidableEq N] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]

/-- The expected payoffs in the agent form are the interim payoffs. -/
theorem expectedPayoff_agentForm (σ : G.Profile) (i : N) (τ : T i) :
    G.agentForm.expectedPayoff (G.agentProfile σ) ⟨i, τ⟩ = G.interimPayoff σ i τ := by
  have hstate (t : ∀ i, T i) : ((independentProduct fun k : Σ i, T i => σ k.1 k.2).iConvexComb
      fun a => G.payoff t (fun j => a ⟨j, t j⟩) i) = G.statePayoff σ i t := by
    have he : Injective fun j => (⟨j, t j⟩ : Σ i, T i) := fun j k h => congrArg Sigma.fst h
    have h := map_independentProduct_comp (fun k : Σ i, T i => σ k.1 k.2) he
    have h' := congrArg (fun p => p.iConvexComb fun a => G.payoff t a i) h
    rw [iConvexComb_map] at h'
    exact h'.trans (iConvexComb_independentProduct _ _)
  refine (iConvexComb_independentProduct (fun k : Σ i, T i => σ k.1 k.2) _).symm.trans ?_
  simp only [agentForm, div_eq_inv_mul, iConvexComb_const_mul, interimPayoff]
  refine congrArg _ ((iConvexComb_comm _ _ _).trans (iConvexComb_congr fun t _ => ?_))
  by_cases ht : t i = τ
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ht, ite_true]
    exact hstate t
  · simp [ht]

private theorem agentProfile_deviateAt (σ : G.Profile) (i : N) (τ : T i)
    (p : MixedStrategy (G.action i τ)) : G.agentProfile (G.deviateAt σ i τ p) =
      deviate (G := G.agentForm.mixedExtension) (G.agentProfile σ) ⟨i, τ⟩ p := by
  funext ⟨j, τ'⟩
  by_cases h : (⟨j, τ'⟩ : Σ i, T i) = ⟨i, τ⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
    obtain rfl := eq_of_heq h
    refine Eq.trans ?_ (deviate_self (G := G.agentForm.mixedExtension) (G.agentProfile σ)
      ⟨j, τ'⟩ p).symm
    simp only [agentProfile, deviateAt, update_self]
    rfl
  · refine Eq.trans ?_ (deviate_of_ne (G := G.agentForm.mixedExtension) (G.agentProfile σ)
      (i := ⟨i, τ⟩) p h).symm
    rcases eq_or_ne j i with rfl | hj
    · have hτ : τ' ≠ τ := fun hτ => h (hτ ▸ rfl)
      simp only [agentProfile, deviateAt, update_self, update_of_ne hτ]
      rfl
    · simp only [agentProfile, deviateAt, update_of_ne hj]
      rfl

/-- **Bayesian equilibria are the mixed equilibria of the agent form.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 9.51. -/
theorem isNashEquilibrium_agentForm_iff {σ : G.Profile} :
    G.agentForm.mixedExtension.IsNashEquilibrium (G.agentProfile σ) ↔
      G.IsBayesianEquilibrium σ := by
  have key (i : N) (τ : T i) (p : MixedStrategy (G.action i τ)) :
      G.agentForm.mixedExtension.payoff (deviate (G.agentProfile σ) ⟨i, τ⟩ p) ⟨i, τ⟩ ≤
          G.agentForm.mixedExtension.payoff (G.agentProfile σ) ⟨i, τ⟩ ↔
        G.interimPayoff (G.deviateAt σ i τ p) i τ ≤ G.interimPayoff σ i τ := by
    rw [← agentProfile_deviateAt, mixedExtension_payoff, mixedExtension_payoff,
      expectedPayoff_agentForm, expectedPayoff_agentForm]
  exact ⟨fun h i τ a => (key i τ _).mp (h ⟨i, τ⟩ (.single a)),
    fun h ⟨i, τ⟩ p => (key i τ p).mpr (h.interimPayoff_le i τ p)⟩

omit [∀ i, Fintype (T i)] in
/-- **Every finite Bayesian game has a Bayesian equilibrium.**

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 9.52. -/
theorem exists_isBayesianEquilibrium [∀ i, Finite (T i)] [∀ i τ, Finite (G.action i τ)]
    [∀ i τ, Nonempty (G.action i τ)] : ∃ σ, G.IsBayesianEquilibrium σ := by
  let (i : N) := Fintype.ofFinite (T i)
  have : ∀ k, Finite (G.agentForm.strategy k) := fun k => ‹∀ i τ, Finite (G.action i τ)› k.1 k.2
  have : ∀ k, Nonempty (G.agentForm.strategy k) := fun k =>
    ‹∀ i τ, Nonempty (G.action i τ)› k.1 k.2
  obtain ⟨μ, hμ⟩ := G.agentForm.exists_isNashEquilibrium_mixedExtension
  exact ⟨fun i τ => μ ⟨i, τ⟩, G.isNashEquilibrium_agentForm_iff.mp hμ⟩

end

end GameTheoryLib.BayesianGame
