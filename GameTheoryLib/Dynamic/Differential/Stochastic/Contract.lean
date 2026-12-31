module

public import GameTheoryLib.Dynamic.Differential.Stochastic.Backward
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contracts in continuous time

A principal hires an agent, who defends some battlefields against a hacker. The principal gives the
agent a budget `α` and pays a contract at the end. The principal does not see how the agent uses the
budget, and the agent can keep a part of it. This is a problem of moral hazard.

The agent has the utility `-exp (-γ s)` for the total reward `s`. If the contract has the
sensitivity `z` to the resources on the battlefields, then the agent compares the gains `z i` with
one, the gain from keeping a unit of the budget. The best use does not depend on the hacker.

As in `Backward`, the equation for the contract is a hypothesis. The density `exp (-γ M)` has to
have the mean one, so the stochastic exponential in the equation has to be a martingale until the
end.

Reference: Hazzami, thesis (2026), chapter 3.
-/

namespace GameTheoryLib.Contract

@[expose] public section

open MathlibExtras Matrix MeasureTheory Set

section Utility

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ y : ℝ} {S D : Ω → ℝ}

/-- The mean of the utility `-exp (-γ s)` of a random reward. The number `γ` measures how much the
player dislikes risk. -/
noncomputable def exponentialUtility (P : Measure Ω) (γ : ℝ) (S : Ω → ℝ) : ℝ :=
  ∫ ω, -Real.exp (-γ * S ω) ∂P

/-- The backward equation for a reward `S`, for one pair of actions. The reward is a sure amount
`y`, plus the total loss or gain `D` in the static problems, plus a rest `M`. The rest is worth
nothing: `exp (-γ M)` has the mean one. -/
structure SolvesExponentialBackward (P : Measure Ω) (γ y : ℝ) (S D : Ω → ℝ) : Prop where
  /-- The utility has a mean. -/
  integrable : Integrable (fun ω => Real.exp (-γ * S ω)) P
  /-- The decomposition of the reward. -/
  exists_eq : ∃ M : Ω → ℝ, ∫ ω, Real.exp (-γ * M ω) ∂P = 1 ∧ ∀ᵐ ω ∂P, S ω = y + D ω + M ω

private theorem integral_exp_add {M : Ω → ℝ} (hM : ∫ ω, Real.exp (-γ * M ω) ∂P = 1) :
    ∫ ω, -(Real.exp (-γ * y) * Real.exp (-γ * M ω)) ∂P = -Real.exp (-γ * y) := by
  rw [integral_neg, integral_const_mul, hM, mul_one]

/-- If the actions are never better than the static optimum, then the utility is at most the utility
of the sure amount `y`. -/
theorem SolvesExponentialBackward.exponentialUtility_le (h : SolvesExponentialBackward P γ y S D)
    (hγ : 0 ≤ γ) (hD : ∀ᵐ ω ∂P, D ω ≤ 0) : exponentialUtility P γ S ≤ -Real.exp (-γ * y) := by
  obtain ⟨M, hM, hS⟩ := h.exists_eq
  have hMi : Integrable (fun ω => Real.exp (-γ * M ω)) P :=
    not_not.mp fun hn => one_ne_zero (hM.symm.trans (integral_undef hn))
  rw [← integral_exp_add hM]
  refine integral_mono_ae h.integrable.neg (hMi.const_mul _).neg ?_
  filter_upwards [hS, hD] with ω h₁ h₂
  rw [neg_le_neg_iff, ← Real.exp_add, Real.exp_le_exp, h₁]
  nlinarith

/-- If the actions are always optimal in the static problems, then the utility is the utility of the
sure amount `y`. So `y` is the certainty equivalent of the reward. -/
theorem SolvesExponentialBackward.exponentialUtility_eq (h : SolvesExponentialBackward P γ y S D)
    (hD : ∀ᵐ ω ∂P, D ω = 0) : exponentialUtility P γ S = -Real.exp (-γ * y) := by
  obtain ⟨M, hM, hS⟩ := h.exists_eq
  rw [← integral_exp_add hM]
  refine integral_congr_ae ?_
  filter_upwards [hS, hD] with ω h₁ h₂
  rw [h₁, h₂, ← Real.exp_add]
  ring_nf

end Utility

section Static

variable {ι : Type*} [Fintype ι] {α β γ : ℝ}

/-- The rate of the certainty equivalent of the agent: the gain from the drift of the resources,
plus the part of the budget that the agent keeps, minus the cost of risk. -/
noncomputable def agentRate (γ α : ℝ) (z a b : ι → ℝ) : ℝ :=
  (a - b) ⬝ᵥ z + (α - ∑ i, a i) - γ / 2 * (z ⬝ᵥ z)

/-- **The best use of the budget.** The agent puts everything on a battlefield with the largest
sensitivity if it is larger than one, and keeps the budget if not. This is best against every action
of the hacker.

Reference: Hazzami, thesis (2026), Lemma 3.3.1. -/
theorem agentRate_le_focus {a : ι → ℝ} (ha : a ∈ budgetSet ι α) (z b : ι → ℝ) :
    agentRate γ α z a b ≤ agentRate γ α z (focus α (z - 1)) b := by
  have h := dotProduct_le_focus ha (z - 1)
  simp only [dotProduct_sub, dotProduct_one] at h
  simp only [agentRate, sub_dotProduct]
  linarith

/-- The rate of the agent under the best use of the budget. -/
theorem agentRate_focus (z b : ι → ℝ) : agentRate γ α z (focus α (z - 1)) b =
    α + α * max 0 (⨆ i, (z i - 1)) - b ⬝ᵥ z - γ / 2 * (z ⬝ᵥ z) := by
  have h := focus_dotProduct α (z - 1)
  simp only [dotProduct_sub, dotProduct_one, Pi.sub_apply, Pi.one_apply] at h
  simp only [agentRate, sub_dotProduct]
  linarith

/-- The rate of the principal, who pays for the budget and for the risk of the agent. The vector `p`
contains the gains of the principal from more resources, and `c` is the cost of the budget. The
agent uses the budget in the best way for the sensitivity `z`. The hacker lowers the resources, but
then the contract also pays less. So the loss from `b` is `b ⬝ᵥ (p - z)`.

Reference: Hazzami, thesis (2026), equation (3.15). -/
noncomputable def principalRate (γ : ℝ) (c : ℝ → ℝ) (p : ι → ℝ) (α : ℝ) (z b : ι → ℝ) : ℝ :=
  focus α (z - 1) ⬝ᵥ p - b ⬝ᵥ (p - z) + (α - ∑ i, focus α (z - 1) i) - γ / 2 * (z ⬝ᵥ z) - c α

/-- The worst action of the hacker for the principal: the whole budget goes to a battlefield with
the largest difference `p i - z i`, if it is positive.

Reference: Hazzami, thesis (2026), Proposition 3.5.17. -/
theorem principalRate_focus_le (c : ℝ → ℝ) (p z : ι → ℝ) {b : ι → ℝ} (hb : b ∈ budgetSet ι β) :
    principalRate γ c p α z (focus β (p - z)) ≤ principalRate γ c p α z b := by
  have h := dotProduct_le_focus hb (p - z)
  simp only [principalRate]
  linarith

/-- The rate of the principal against the worst action of the hacker. -/
theorem principalRate_focus (c : ℝ → ℝ) (p z : ι → ℝ) :
    principalRate γ c p α z (focus β (p - z)) = focus α (z - 1) ⬝ᵥ (p - 1) + α -
      β * max 0 (⨆ i, (p i - z i)) - γ / 2 * (z ⬝ᵥ z) - c α := by
  have h := focus_dotProduct β (p - z)
  simp only [Pi.sub_apply] at h
  rw [principalRate, h, dotProduct_sub, dotProduct_one]
  ring

/-- With the quadratic cost `lam / 2 * α ^ 2`, a budget that earns `θ` per unit has the net value at
most `(max θ 0) ^ 2 / (2 * lam)`. -/
theorem mul_sub_sq_le {lam : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α) (θ : ℝ) :
    α * θ - lam / 2 * α ^ 2 ≤ max θ 0 ^ 2 / (2 * lam) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (lam * α - max θ 0), le_max_left θ 0,
    mul_le_mul_of_nonneg_left (le_max_left θ 0) (mul_nonneg hlam.le hα)]

/-- The best budget for a quadratic cost is `max θ 0 / lam`. -/
theorem mul_sub_sq_eq {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    max θ 0 / lam * θ - lam / 2 * (max θ 0 / lam) ^ 2 = max θ 0 ^ 2 / (2 * lam) := by
  have h : max θ 0 * θ = max θ 0 ^ 2 := by
    rcases le_total θ 0 with h | h <;> simp [h, sq]
  field_simp
  linarith

end Static

section Dynamic

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {γ y₁ y₂ β : ℝ}

/-- The total reward of the agent: the contract plus the part of the budget that the agent keeps. -/
noncomputable def reward (T : ℝ) (α : ℝ → Ω → ℝ) (ξ : Ω → ℝ) (a : ℝ → Ω → ι → ℝ) (ω : Ω) : ℝ :=
  ξ ω + ∫ t in 0..T, (α t ω - ∑ i, a t ω i)

/-- **Equilibrium of the agent and the hacker.** The contract of the agent has the sensitivity `z`,
and the contract of the hacker, who minimizes, has the sensitivity `z'`. Then the agent follows
`focus α (z - 1)`, and the hacker follows `focus β z'`. No player gains by another choice.

The hypotheses are the backward equations of the two contracts for the pairs of actions in the
statement. The hacker is the first player of the game `G`, and `G.terminalCost` is the contract of
the hacker.

Reference: Hazzami, thesis (2026), Proposition 3.3.6. -/
theorem agent_hacker_equilibrium (G : ControlledLawGame Ω (budgetSet ι β) (ι → ℝ))
    (hT : 0 ≤ G.horizon) (hG : ∀ t ω b a, G.runningCost t ω b a = 0) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    {α : ℝ → Ω → ℝ} {ξ : Ω → ℝ} {z z' : ℝ → Ω → ι → ℝ} {a p : ℝ → Ω → ι → ℝ}
    {b q : ℝ → Ω → budgetSet ι β} (ha : ∀ t ω, a t ω ∈ budgetSet ι (α t ω))
    (hp : p = fun t ω => focus (α t ω) (z t ω - 1))
    (hq : q = fun t ω => ⟨focus β (z' t ω), focus_mem_budgetSet hβ _⟩)
    -- The backward equation for the agent, with and without a deviation.
    (hagent : ∀ a' ∈ ({a, p} : Set (ℝ → Ω → ι → ℝ)), SolvesExponentialBackward (G.law q a') γ y₁
      (reward G.horizon α ξ a') fun ω => ∫ t in 0..G.horizon,
        (agentRate γ (α t ω) (z t ω) (a' t ω) (q t ω) -
          agentRate γ (α t ω) (z t ω) (p t ω) (q t ω)))
    -- The backward equation for the hacker, with and without a deviation.
    (hhacker : ∀ b' ∈ ({b, q} : Set (ℝ → Ω → budgetSet ι β)), G.SolvesBackward
      (fun t ω b a => (a - (b : ι → ℝ)) ⬝ᵥ z' t ω)
      (fun t ω => (p t ω - (q t ω : ι → ℝ)) ⬝ᵥ z' t ω) y₂ b' p) :
    exponentialUtility (G.law q a) γ (reward G.horizon α ξ a) ≤
        exponentialUtility (G.law q p) γ (reward G.horizon α ξ p) ∧
      G.expectedCost q p ≤ G.expectedCost b p := by
  constructor
  · rw [(hagent p (by simp)).exponentialUtility_eq (by simp)]
    refine (hagent a (by simp)).exponentialUtility_le hγ (ae_of_all _ fun ω => ?_)
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hT fun t _ => ?_
    have := agentRate_le_focus (γ := γ) (ha t ω) (z t ω) (q t ω)
    simp only [hp]
    linarith
  · rw [(hhacker q (by simp)).expectedCost_eq_start hT fun t _ ω => by
      simp [ControlledLawGame.staticGame, hG]]
    refine (hhacker b (by simp)).le_expectedCost hT fun t _ ω => ?_
    have := dotProduct_le_focus (b t ω).2 (z' t ω)
    simp only [ControlledLawGame.staticGame, hG, hq, sub_dotProduct, zero_add]
    linarith

/-- **Values of the agent and the hacker.** If both players follow their rules `p` and `q`, then the
certainty equivalent of the agent is `y₁`, the start of the backward equation of their contract. The
mean payment of the hacker is `y₂`. Only the backward equations for `p` and `q` are necessary.

Reference: Hazzami, thesis (2026), Proposition 3.3.6. -/
theorem agent_hacker_values (G : ControlledLawGame Ω (budgetSet ι β) (ι → ℝ))
    (hT : 0 ≤ G.horizon) (hG : ∀ t ω b a, G.runningCost t ω b a = 0) {α : ℝ → Ω → ℝ} {ξ : Ω → ℝ}
    {z z' : ℝ → Ω → ι → ℝ} {p : ℝ → Ω → ι → ℝ} {q : ℝ → Ω → budgetSet ι β}
    (hagent : SolvesExponentialBackward (G.law q p) γ y₁ (reward G.horizon α ξ p) fun ω =>
      ∫ t in 0..G.horizon, (agentRate γ (α t ω) (z t ω) (p t ω) (q t ω) -
        agentRate γ (α t ω) (z t ω) (p t ω) (q t ω)))
    (hhacker : G.SolvesBackward (fun t ω b a => (a - (b : ι → ℝ)) ⬝ᵥ z' t ω)
      (fun t ω => (p t ω - (q t ω : ι → ℝ)) ⬝ᵥ z' t ω) y₂ q p) :
    exponentialUtility (G.law q p) γ (reward G.horizon α ξ p) = -Real.exp (-γ * y₁) ∧
      G.expectedCost q p = y₂ :=
  ⟨hagent.exponentialUtility_eq (by simp), hhacker.expectedCost_eq_start hT fun t _ ω => by
    simp [ControlledLawGame.staticGame, hG]⟩

end Dynamic

end

end GameTheoryLib.Contract
