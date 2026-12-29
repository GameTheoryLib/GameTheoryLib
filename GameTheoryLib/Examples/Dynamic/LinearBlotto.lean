module

public import GameTheoryLib.Dynamic.Differential.Stochastic.Drift
public import GameTheoryLib.Dynamic.Differential.Stochastic.StepIntegral

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Example: a Blotto game driven by Brownian motion

The noise on the battlefields is given by independent Brownian motions. The actions of both players
choose the drift, and they change at the times of a grid. The terminal payoff is linear with the
weights `c`. Each player always puts everything on a battlefield with the largest weight.

This example uses the integral of step processes, so no hypothesis is about stochastic calculus. The
theorem is about all actions that change at the times of the grid and depend on the past.
-/

namespace GameTheoryLib.Examples.LinearBlotto

@[expose] public section

open ControlledLawGame MathlibExtras Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {τ : ℕ → ℝ≥0} {α β : ℝ}

/-- The game with the budget `β` for the minimizer and `α` for the maximizer. The difference of the
actions is the drift of the noise. -/
noncomputable def game {T : ℝ} (I : StochasticIntegral P T ι) (α β : ℝ) (g : Ω → ℝ) :
    ControlledLawGame Ω (budgetSet ι β) (budgetSet ι α) :=
  driftGame I (fun _ _ b a => (a : ι → ℝ) - (b : ι → ℝ)) (fun _ _ _ _ => 0) g

/-- The actions of the players are step processes: the difference is constant between the times of
the grid, and depends on the past. -/
abbrev IsStep {T : ℝ} (I : StochasticIntegral P T ι) (b : ℝ → Ω → budgetSet ι β)
    (a : ℝ → Ω → budgetSet ι α) : Prop :=
  (fun t ω => (a t ω : ι → ℝ) - (b t ω : ι → ℝ)) ∈ I.integrands

omit [IsProbabilityMeasure P] in
private theorem isAdmissible {T : ℝ} {I : StochasticIntegral P T ι} {b : ℝ → Ω → budgetSet ι β}
    {a : ℝ → Ω → budgetSet ι α} (h : IsStep I b a) :
    IsAdmissible I (fun _ _ (b : budgetSet ι β) (a : budgetSet ι α) =>
      (a : ι → ℝ) - (b : ι → ℝ)) (fun _ _ _ _ => 0) b a where
  drift_mem := h
  ae_runningCost := ae_of_all _ fun _ => intervalIntegrable_const
  integrable_runningCost := by simp

/-- The payoff at the time `τ n` is `∑ i, c i * (B i (τ n) - B i 0)`. For equal budgets, the value
is zero. For different budgets, the value is the time times the difference of the budgets times the
largest weight, or zero if no weight is positive. The second and the third part say that no other
step process is better. -/
theorem value (hB : ∀ i, IsPreBrownianReal (B i) P) (hmeas : ∀ i t, Measurable (B i t))
    (hind : iIndepFun (fun i ω t => B i t ω) P) (hτ : Monotone τ) (h₀ : τ 0 = 0) (n : ℕ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (c : ι → ℝ) :
    let I := (gaussianSteps_brownian hB hmeas hind hτ h₀).stochasticIntegral n
    let G := game I α β fun ω => c ⬝ᵥ fun i => B i (τ n) ω - B i 0 ω
    let p : ℝ → Ω → budgetSet ι β := fun _ _ => ⟨focus β c, focus_mem_budgetSet hβ c⟩
    let q : ℝ → Ω → budgetSet ι α := fun _ _ => ⟨focus α c, focus_mem_budgetSet hα c⟩
    let v := τ n * ((α - β) * max 0 (⨆ i, c i))
    G.expectedCost p q = v ∧ (∀ a, IsStep I p a → G.expectedCost p a ≤ v) ∧
      ∀ b, IsStep I b q → v ≤ G.expectedCost b q := by
  intro I G p q v
  have hconst (x : ι → ℝ) : (fun _ _ => x) ∈ I.integrands := fun k _ =>
    ⟨measurable_const, ⟨∑ i, |x i|, fun _ i =>
      Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)⟩,
      fun _ _ => rfl⟩
  have hsaddle := isSaddlePoint_blotto G (fun _ _ _ _ => rfl) (fun _ _ => c) hα hβ
  simp only [dotProduct_comm _ c] at hsaddle
  have hsum (ω : Ω) : I.integral (fun _ _ => c) ω = c ⬝ᵥ fun i => B i (τ n) ω - B i 0 ω := by
    change ∑ k ∈ Finset.range n, c ⬝ᵥ (fun i => B i (τ (k + 1)) ω - B i (τ k) ω) = _
    rw [← dotProduct_sum]
    congr 1
    funext i
    rw [Finset.sum_apply, Finset.sum_range_sub (fun k => B i (τ k) ω), h₀]
  have hback : BackwardEquation I (fun ω => c ⬝ᵥ fun i => B i (τ n) ω - B i 0 ω)
      (fun _ _ => (α - β) * max 0 (⨆ i, c i)) v fun _ _ => c :=
    { mem_integrands := hconst c
      ae_intervalIntegrable := ae_of_all _ fun _ => intervalIntegrable_const
      aemeasurable := aemeasurable_const
      exists_abs_le := ⟨_, ae_of_all _ fun _ => le_rfl⟩
      terminal_eq := ae_of_all _ fun ω => by
        rw [hsum, intervalIntegral.integral_const]
        simp [v] }
  have hpq : IsStep I p q := hconst (focus α c - focus β c)
  have h {b : ℝ → Ω → budgetSet ι β} {a : ℝ → Ω → budgetSet ι α} (ha : IsStep I p a)
      (hb : IsStep I b q) := saddle_of_backwardEquation hback (p := p) (q := q)
    (b := fun _ _ (b : budgetSet ι β) (a : budgetSet ι α) => (a : ι → ℝ) - (b : ι → ℝ))
    (f := fun _ _ _ _ => 0) (fun t _ ω => (hsaddle t ω).1) (fun t _ ω => (hsaddle t ω).2)
    (isAdmissible ha) (isAdmissible hb)
  exact ⟨expectedCost_eq_of_backwardEquation hback (fun t _ ω => (hsaddle t ω).2)
    (isAdmissible hpq), fun a ha => (h ha hpq).1, fun b hb => (h hpq hb).2⟩

omit [IsProbabilityMeasure P] in
/-- **Weights that depend on the past.** Let the weights `c` be any process that is an integrand, so
they may change with everything that happened before. Both players have the same budget. At each
time they put everything on a battlefield that has the largest weight now, so they move their budget
when the weights change. The value is zero. -/
theorem value_changing_weights {T : ℝ} (I : StochasticIntegral P T ι) (hα : 0 ≤ α)
    {c : ℝ → Ω → ι → ℝ} (hc : c ∈ I.integrands) :
    let G := game I α α (I.integral c)
    let p : ℝ → Ω → budgetSet ι α := fun t ω => ⟨focus α (c t ω), focus_mem_budgetSet hα _⟩
    G.expectedCost p p = 0 ∧ (∀ a, IsStep I p a → G.expectedCost p a ≤ 0) ∧
      ∀ b, IsStep I b p → 0 ≤ G.expectedCost b p := by
  intro G p
  have hsaddle := isSaddlePoint_blotto G (fun _ _ _ _ => rfl) c hα hα
  simp only [sub_self, zero_mul, fun t ω x => dotProduct_comm x (c t ω)] at hsaddle
  have hback : BackwardEquation I (I.integral c) (fun _ _ => 0) 0 c :=
    { mem_integrands := hc
      ae_intervalIntegrable := ae_of_all _ fun _ => intervalIntegrable_const
      aemeasurable := aemeasurable_const
      exists_abs_le := ⟨0, ae_of_all _ fun _ => by simp⟩
      terminal_eq := ae_of_all _ fun ω => by simp }
  have hpp : IsStep I p p := by
    simp only [IsStep, sub_self]
    exact I.integrands.zero_mem
  have h {b a : ℝ → Ω → budgetSet ι α} (ha : IsStep I p a) (hb : IsStep I b p) :=
    saddle_of_backwardEquation hback (p := p) (q := p)
      (b := fun _ _ (b : budgetSet ι α) (a : budgetSet ι α) => (a : ι → ℝ) - (b : ι → ℝ))
      (f := fun _ _ _ _ => 0) (fun t _ ω => (hsaddle t ω).1) (fun t _ ω => (hsaddle t ω).2)
      (isAdmissible ha) (isAdmissible hb)
  exact ⟨expectedCost_eq_of_backwardEquation hback (fun t _ ω => (hsaddle t ω).2)
    (isAdmissible hpp), fun a ha => (h ha hpp).1, fun b hb => (h hpp hb).2⟩

end

end GameTheoryLib.Examples.LinearBlotto
