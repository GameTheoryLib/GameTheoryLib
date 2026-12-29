module

public import GameTheoryLib.Dynamic.Differential.Stochastic.Verification
public import GameTheoryLib.MathlibExtras.BudgetSet

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blotto games in continuous time

Two players split a budget over finitely many battlefields at every moment. The resources of each
player on a battlefield grow at the chosen rate, and they are also moved by independent noise with
the volatility one. The first player maximizes the mean of `g (x₁ - x₂)` at the end, and the second
player minimizes it.

Let `w` be a function of time and of the difference `x₁ - x₂`. In the static games of the equation
of Isaacs, a best action puts the whole budget on one battlefield, where `w` has the largest
derivative. This is the same battlefield for both players. With equal budgets, the actions of the
players cancel, and the equation of Isaacs is the backward heat equation. So a solution `w` of the
heat equation gives the value and optimal rules in feedback form.

The payoff `g` can have jumps. Then `w` is not continuous at the end of the game, so the results
here do not use `StochasticDifferentialGame.SolvesIsaacs`, which asks for continuity.
-/

namespace GameTheoryLib

@[expose] public section

open MathlibExtras Matrix MeasureTheory Set StochasticDifferentialGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Blotto game in continuous time. The state contains the resources of the maximizer and of the
minimizer. The minimizer has the budget `β` and moves the second component. The maximizer has the
budget `α` and moves the first component. There is one source of noise for every player and
battlefield.

Reference: Hazzami, thesis (2026), §2.2, in the weak formulation. -/
def blottoDiffusion (T α β : ℝ) (g : (ι → ℝ) → ℝ) : StochasticDifferentialGame
    ((ι → ℝ) × (ι → ℝ)) (budgetSet ι β × budgetSet ι α) ℝ (ι ⊕ ι) where
  horizon := T
  dynamics _ _ a := (a.2, a.1)
  runningCost _ _ _ := 0
  terminalCost x := g (x.1 - x.2)
  diffusion _ _ _ := Sum.elim (fun i => (Pi.single i 1, 0)) fun i => (0, Pi.single i 1)

namespace BlottoDiffusion

/-- The gains from more resources on each battlefield: the derivatives of `w` in space. -/
noncomputable def gradient (w : ℝ × (ι → ℝ) → ℝ) (t : ℝ) (y : ι → ℝ) (i : ι) : ℝ :=
  fderiv ℝ w (t, y) (0, Pi.single i 1)

/-- The function `w` solves the backward heat equation `∂ₜw + ∑ᵢ ∂ᵢᵢw = 0` before time `T`. All
derivatives in the equation have to exist. -/
structure SolvesHeat (T : ℝ) (w : ℝ × (ι → ℝ) → ℝ) : Prop where
  /-- The function is differentiable in time and space together. -/
  differentiableAt : ∀ t ∈ Ioo 0 T, ∀ y, DifferentiableAt ℝ w (t, y)
  /-- The second derivatives in space exist. -/
  differentiableAt_deriv : ∀ t ∈ Ioo 0 T, ∀ y i,
    DifferentiableAt ℝ (deriv fun r : ℝ => w (t, y + r • Pi.single i 1)) 0
  /-- The heat equation. -/
  heat : ∀ t ∈ Ioo 0 T, ∀ y, fderiv ℝ w (t, y) (1, 0) +
    ∑ i, iteratedDeriv 2 (fun r : ℝ => w (t, y + r • Pi.single i 1)) 0 = 0

/-- The candidate for the value of the game: it depends on the difference of the resources. -/
def value (w : ℝ × (ι → ℝ) → ℝ) (z : ℝ × (ι → ℝ) × (ι → ℝ)) : ℝ := w (z.1, z.2.1 - z.2.2)

variable {T α β : ℝ} {g : (ι → ℝ) → ℝ} {w : ℝ × (ι → ℝ) → ℝ} {t : ℝ}

omit [Fintype ι] [DecidableEq ι] in
private theorem iteratedDeriv_two_comp_neg (f : ℝ → ℝ) :
    iteratedDeriv 2 (fun r => f (-r)) 0 = iteratedDeriv 2 f 0 := by
  rw [iteratedDeriv_comp_neg, neg_zero, neg_one_sq, one_smul]

-- The derivative in time and along the drift.
omit [Fintype ι] [DecidableEq ι] in
private theorem fderiv_value [Finite ι] {x : (ι → ℝ) × (ι → ℝ)}
    (hw : DifferentiableAt ℝ w (t, x.1 - x.2))
    (a b : ι → ℝ) : fderiv ℝ (value w) (t, x) (1, (b, a)) =
      fderiv ℝ w (t, x.1 - x.2) (1, b - a) := by
  have := Fintype.ofFinite ι
  let L : ℝ × (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod
      ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ) - ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ ℝ _))
  have h : HasFDerivAt (w ∘ L) ((fderiv ℝ w (t, x.1 - x.2)).comp L) (t, x) :=
    hw.hasFDerivAt.comp (t, x) L.hasFDerivAt
  rw [show value w = w ∘ L from rfl, h.fderiv]
  rfl

private theorem fderiv_eq_gradient (y b : ι → ℝ) :
    fderiv ℝ w (t, y) (1, b) = fderiv ℝ w (t, y) (1, 0) + b ⬝ᵥ gradient w t y := by
  have hb : ((1 : ℝ), b) =
      ((1 : ℝ), (0 : ι → ℝ)) + ∑ i, b i • ((0 : ℝ), (Pi.single i 1 : ι → ℝ)) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add]
    exact pi_eq_sum_univ' b
  rw [hb, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

-- The second derivatives. A change of the resources of the minimizer has the opposite sign.
omit [Fintype ι] [DecidableEq ι] in
private theorem iteratedDeriv_value_fst (x : (ι → ℝ) × (ι → ℝ)) (e : ι → ℝ) :
    iteratedDeriv 2 (fun r : ℝ => value w (t, x + r • (e, (0 : ι → ℝ)))) 0 =
      iteratedDeriv 2 (fun r : ℝ => w (t, x.1 - x.2 + r • e)) 0 := by
  congr 1
  funext r
  simp only [value, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
    add_zero]
  rw [add_sub_right_comm]

omit [Fintype ι] [DecidableEq ι] in
private theorem iteratedDeriv_value_snd (x : (ι → ℝ) × (ι → ℝ)) (e : ι → ℝ) :
    iteratedDeriv 2 (fun r : ℝ => value w (t, x + r • ((0 : ι → ℝ), e))) 0 =
      iteratedDeriv 2 (fun r : ℝ => w (t, x.1 - x.2 + r • e)) 0 := by
  rw [← iteratedDeriv_two_comp_neg (fun r : ℝ => w (t, x.1 - x.2 + r • e))]
  congr 1
  funext r
  simp only [value, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
    add_zero, neg_smul]
  congr 2
  abel

/-- The cost rate is the left side of the heat equation plus the net gain of the players from their
actions. -/
theorem costRate_eq {x : (ι → ℝ) × (ι → ℝ)} (hw : DifferentiableAt ℝ w (t, x.1 - x.2))
    (a : budgetSet ι β × budgetSet ι α) :
    (blottoDiffusion T α β g).costRate (value w) t x a = fderiv ℝ w (t, x.1 - x.2) (1, 0) +
      ∑ i, iteratedDeriv 2 (fun r : ℝ => w (t, x.1 - x.2 + r • Pi.single i 1)) 0 +
        ((a.2 : ι → ℝ) ⬝ᵥ gradient w t (x.1 - x.2) -
          (a.1 : ι → ℝ) ⬝ᵥ gradient w t (x.1 - x.2)) := by
  simp only [costRate, generator, blottoDiffusion, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, iteratedDeriv_value_fst, iteratedDeriv_value_snd, zero_add]
  rw [fderiv_value hw, fderiv_eq_gradient, sub_dotProduct]
  ring

variable (hα : 0 ≤ α) (hβ : 0 ≤ β)

/-- The feedback rule for the budget `α`: put everything on a battlefield where `w` has the largest
derivative, if this derivative is positive. -/
noncomputable def rule {α : ℝ} (hα : 0 ≤ α) (w : ℝ × (ι → ℝ) → ℝ) (t : ℝ)
    (x : (ι → ℝ) × (ι → ℝ)) : budgetSet ι α :=
  ⟨focus α (gradient w t (x.1 - x.2)), focus_mem_budgetSet hα _⟩

/-- The rules are a saddle point of the static game at every time and state. The budgets can be
different. -/
theorem isSaddlePoint {x : (ι → ℝ) × (ι → ℝ)} (hw : DifferentiableAt ℝ w (t, x.1 - x.2)) :
    ((blottoDiffusion T α β g).isaacsGame (value w) t x).IsSaddlePoint
      (rule hβ w t x) (rule hα w t x) := by
  intro u v
  change (blottoDiffusion T α β g).costRate (value w) t x (rule hβ w t x, v) ≤
    (blottoDiffusion T α β g).costRate (value w) t x (u, rule hα w t x)
  rw [costRate_eq hw, costRate_eq hw]
  have h₁ := dotProduct_le_focus v.2 (gradient w t (x.1 - x.2))
  have h₂ := dotProduct_le_focus u.2 (gradient w t (x.1 - x.2))
  simp only [rule]
  linarith

/-- With equal budgets, the actions of the players cancel in the equation of Isaacs. So the static
games have the value zero if `w` solves the heat equation. -/
theorem costRate_rule_eq_zero (hw : SolvesHeat T w) (ht : t ∈ Ioo 0 T)
    (x : (ι → ℝ) × (ι → ℝ)) :
    (blottoDiffusion T α α g).costRate (value w) t x (rule hα w t x, rule hα w t x) = 0 := by
  rw [costRate_eq (hw.differentiableAt t ht _), hw.heat t ht, sub_self, add_zero]

section Verification

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : ℝ}
  {x : ℝ → Ω → (ι → ℝ) × (ι → ℝ)} (hw : SolvesHeat T w) (hT : ∀ y, w (T, y) = g y)
include hw hT

/-- With equal budgets, the rule of the minimizer keeps the mean payoff at most at `w`, whatever
the maximizer does. -/
theorem expectedCost_le (hs : s ∈ Icc 0 T) {a : ℝ → Ω → budgetSet ι α}
    (hx : (blottoDiffusion T α α g).IsPlay P (value w) s x
      fun t ω => (rule hα w t (x t ω), a t ω)) :
    (blottoDiffusion T α α g).expectedCost P s x (fun t ω => (rule hα w t (x t ω), a t ω)) ≤
      ∫ ω, w (s, (x s ω).1 - (x s ω).2) ∂P :=
  hx.expectedCost_le hs.2 (fun y => (hT (y.1 - y.2)).ge) fun t ht ω =>
    have ht' : t ∈ Ioo 0 T := ⟨hs.1.trans_lt ht.1, ht.2⟩
    (isSaddlePoint hα hα (hw.differentiableAt t ht' _) (rule hα w t (x t ω)) (a t ω)).trans_eq
      (costRate_rule_eq_zero hα hw ht' _)

/-- With equal budgets, the rule of the maximizer keeps the mean payoff at least at `w`, whatever
the minimizer does. -/
theorem le_expectedCost (hs : s ∈ Icc 0 T) {b : ℝ → Ω → budgetSet ι α}
    (hx : (blottoDiffusion T α α g).IsPlay P (value w) s x
      fun t ω => (b t ω, rule hα w t (x t ω))) :
    ∫ ω, w (s, (x s ω).1 - (x s ω).2) ∂P ≤
      (blottoDiffusion T α α g).expectedCost P s x fun t ω => (b t ω, rule hα w t (x t ω)) :=
  hx.le_expectedCost hs.2 (fun y => (hT (y.1 - y.2)).le) fun t ht ω =>
    have ht' : t ∈ Ioo 0 T := ⟨hs.1.trans_lt ht.1, ht.2⟩
    (costRate_rule_eq_zero hα hw ht' _).symm.trans_le
      (isSaddlePoint hα hα (hw.differentiableAt t ht' _) (b t ω) (rule hα w t (x t ω)))

/-- **The value of the Blotto game with equal budgets.** If both players follow their rules, then
the mean payoff is `w`, the solution of the backward heat equation with the payoff `g` at the end.
By the two bounds before, no player can do better alone.

Reference: Hazzami, thesis (2026), Theorem 2.3.6. -/
theorem expectedCost_eq (hs : s ∈ Icc 0 T)
    (hx : (blottoDiffusion T α α g).IsPlay P (value w) s x
      fun t ω => (rule hα w t (x t ω), rule hα w t (x t ω))) :
    (blottoDiffusion T α α g).expectedCost P s x
      (fun t ω => (rule hα w t (x t ω), rule hα w t (x t ω))) =
        ∫ ω, w (s, (x s ω).1 - (x s ω).2) ∂P :=
  le_antisymm (expectedCost_le hα hw hT hs hx) (le_expectedCost hα hw hT hs hx)

end Verification

end BlottoDiffusion

end

end GameTheoryLib
