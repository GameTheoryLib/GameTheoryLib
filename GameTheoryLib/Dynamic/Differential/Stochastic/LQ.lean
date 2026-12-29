module

public import GameTheoryLib.Dynamic.Differential.LQ
public import GameTheoryLib.Dynamic.Differential.Stochastic.Verification

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-quadratic games with additive noise

Add noise to a linear-quadratic differential game that depends on time, but not on the state or the
actions. The feedback rules of the game without noise stay optimal, and the Riccati equation does
not change. The noise only adds a cost that depends on the remaining time. This property is called
certainty equivalence.
-/

namespace GameTheoryLib.ZeroSumDifferentialLQGame

@[expose] public section

open Matrix Set

variable {n m k ι : Type*} [Fintype n] [Fintype m] [Fintype k] [Fintype ι]
  (G : ZeroSumDifferentialLQGame n m k) (γ : ℝ)

/-- The linear-quadratic game in which each source of noise `i` moves the state along `σ t i`. -/
def toStochasticDifferentialGame (σ : ℝ → ι → n → ℝ) :
    StochasticDifferentialGame (n → ℝ) ((m → ℝ) × (k → ℝ)) ℝ ι where
  toDifferentialGame := G.toDifferentialGame γ
  diffusion t _ _ := σ t

private theorem hasDerivAt_deriv_quadratic (M : Matrix n n ℝ) (x v : n → ℝ) (c : ℝ) :
    HasDerivAt (deriv fun r : ℝ => (x + r • v) ⬝ᵥ M *ᵥ (x + r • v) + c)
      (2 * (v ⬝ᵥ M *ᵥ v)) 0 := by
  have h (r : ℝ) : (x + r • v) ⬝ᵥ M *ᵥ (x + r • v) + c =
      (x ⬝ᵥ M *ᵥ x + c) + (x ⬝ᵥ M *ᵥ v + v ⬝ᵥ M *ᵥ x) * r + (v ⬝ᵥ M *ᵥ v) * r ^ 2 := by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  simp only [h]
  generalize x ⬝ᵥ M *ᵥ x + c = c₀
  generalize x ⬝ᵥ M *ᵥ v + v ⬝ᵥ M *ᵥ x = c₁
  generalize v ⬝ᵥ M *ᵥ v = c₂
  have h₁ : deriv (fun r : ℝ => c₀ + c₁ * r + c₂ * r ^ 2) = fun r => c₁ + c₂ * (2 * r) := by
    funext r
    refine HasDerivAt.deriv ?_
    simpa using (((hasDerivAt_id r).const_mul c₁).const_add c₀).fun_add
      ((hasDerivAt_pow 2 r).const_mul c₂)
  rw [h₁]
  simpa [mul_comm] using (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul c₂).const_add c₁

variable [DecidableEq m] {G γ} {P : ℝ → Matrix n n ℝ}

/-- **Certainty equivalence.** Let `P` solve the Riccati equation of the game without noise, and let
`c` be the integral of the cost of the noise until the end: it is continuous, its derivative is the
negative cost rate of the noise, and it ends at zero. Then the feedback rules of the game without
noise solve the equation of Isaacs with noise, and the value is `xᵀ P(t) x + c(t)`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax Design Problems*
(2nd ed.), §4.7.2, Theorems 4.17 and 4.18. For a single controller, see also Fleming & Soner,
*Controlled Markov Processes and Viscosity Solutions* (2nd ed., 2006), ch. IV. -/
theorem IsRiccatiSolution.solvesIsaacs_toStochasticDifferentialGame (h : G.IsRiccatiSolution γ P)
    (hγ : γ ≠ 0) (hR : ∀ t ∈ Ioo 0 G.horizon, (G.R t).PosDef) {σ : ℝ → ι → n → ℝ} {c : ℝ → ℝ}
    (hcc : ContinuousOn c (Icc 0 G.horizon))
    (hc : ∀ t ∈ Ioo 0 G.horizon, HasDerivAt c (-∑ i, σ t i ⬝ᵥ P t *ᵥ σ t i) t)
    (hcT : c G.horizon = 0) :
    (G.toStochasticDifferentialGame γ σ).SolvesIsaacs (fun z => quadraticValue P z + c z.1)
      (G.controller P) (G.disturbance γ P) := by
  have hdet := h.solvesIsaacs hγ hR
  have hn (t : ℝ) (x : n → ℝ) (i : ι) :
      HasDerivAt (deriv fun r : ℝ => quadraticValue P (t, x + r • σ t i) + c t)
        (2 * (σ t i ⬝ᵥ P t *ᵥ σ t i)) 0 := hasDerivAt_deriv_quadratic (P t) x (σ t i) (c t)
  have hrate {t : ℝ} (ht : t ∈ Ioo 0 G.horizon) (x : n → ℝ) (a : (m → ℝ) × (k → ℝ)) :
      (G.toStochasticDifferentialGame γ σ).costRate (fun z => quadraticValue P z + c z.1) t x a =
        (G.toDifferentialGame γ).costRate (quadraticValue P) t x a := by
    have hq := (hdet.differentiableAt t ht x).hasFDerivAt.add
      ((hc t ht).comp_hasFDerivAt (t, x) (f := Prod.fst) hasFDerivAt_fst)
    have hq' : fderiv ℝ (fun z : ℝ × (n → ℝ) => quadraticValue P z + c z.1) (t, x) = _ := hq.fderiv
    have hn' (i : ι) : iteratedDeriv 2 (fun r : ℝ => quadraticValue P (t, x + r • σ t i) + c t) 0 =
        2 * (σ t i ⬝ᵥ P t *ᵥ σ t i) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, (hn t x i).deriv]
    rw [StochasticDifferentialGame.costRate_eq_add, DifferentialGame.costRate,
      DifferentialGame.costRate, hq']
    simp only [toStochasticDifferentialGame, hn', ← Finset.mul_sum]
    simp
    ring
  refine ⟨⟨⟨hdet.continuousOn.add (hcc.comp continuousOn_fst fun _ hz => hz.1), fun t ht x =>
    (hdet.differentiableAt t ht x).add (((hc t ht).differentiableAt).comp (t, x) (f := Prod.fst)
      differentiableAt_fst)⟩, fun t _ x _ i => (hn t x i).differentiableAt⟩,
    fun y => ?_, fun t ht x u w => ?_, fun t ht x => ?_⟩
  · change quadraticValue P (G.horizon, y) + c G.horizon = _
    rw [hcT, add_zero]
    exact hdet.terminal y
  · exact (hrate ht x _).trans_le ((hdet.isSaddlePoint t ht x u w).trans_eq (hrate ht x _).symm)
  · exact (hrate ht x _).trans (hdet.cost_eq_zero t ht x)

end

end GameTheoryLib.ZeroSumDifferentialLQGame
