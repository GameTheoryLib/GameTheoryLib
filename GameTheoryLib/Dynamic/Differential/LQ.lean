module

public import GameTheoryLib.Dynamic.Differential.Isaacs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import GameTheoryLib.MathlibExtras.QuadraticOptimization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-quadratic differential games

The state follows linear dynamics with a control and a disturbance. The controller minimizes a
quadratic cost, less the energy of the disturbance with the weight `γ²`. If the Riccati differential
equation has a symmetric solution on the whole horizon, then linear feedback rules are a feedback
saddle, and the value is quadratic in the state. Starting at the origin, the controller then keeps
the energy of the output at or below `γ²` times the energy of the disturbance.
-/

namespace GameTheoryLib

@[expose] public section

open Matrix Set MathlibExtras

/-- Linear dynamics and quadratic weights in continuous time. All coefficients may depend on time.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax Design Problems*
(2nd ed.), §4.2.2. -/
structure ZeroSumDifferentialLQGame (n m k : Type*) where
  /-- The time at which the game ends. -/
  horizon : ℝ
  /-- The effect of the state on its velocity. -/
  A : ℝ → Matrix n n ℝ
  /-- The effect of the control. -/
  B : ℝ → Matrix n m ℝ
  /-- The effect of the disturbance. -/
  D : ℝ → Matrix n k ℝ
  /-- The weights of the state. -/
  Q : ℝ → Matrix n n ℝ
  /-- The weights of the control. -/
  R : ℝ → Matrix m m ℝ
  /-- The weights of the final state. -/
  finalQ : Matrix n n ℝ

namespace ZeroSumDifferentialLQGame

variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]
  (G : ZeroSumDifferentialLQGame n m k) (γ : ℝ)

/-- The zero-sum differential game in which the energy of the disturbance has the weight `γ²`. -/
def toDifferentialGame : DifferentialGame (n → ℝ) ((m → ℝ) × (k → ℝ)) ℝ where
  horizon := G.horizon
  dynamics t x a := G.A t *ᵥ x + G.B t *ᵥ a.1 + G.D t *ᵥ a.2
  runningCost t x a := x ⬝ᵥ G.Q t *ᵥ x + a.1 ⬝ᵥ G.R t *ᵥ a.1 - γ ^ 2 * (a.2 ⬝ᵥ a.2)
  terminalCost x := x ⬝ᵥ G.finalQ *ᵥ x

variable [DecidableEq m]

/-- The matrix `P` solves the Riccati differential equation of the game. Its entries are continuous
until the end, and symmetry is part of the definition.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax Design Problems*
(2nd ed.), §4.2.2, Theorem 4.2. The book has the factor `1 / 2` in the cost and in the value, with
the same Riccati equation and rules. -/
structure IsRiccatiSolution (P : ℝ → Matrix n n ℝ) : Prop where
  /-- The solution is continuous on the whole horizon. -/
  continuousOn : ∀ i j, ContinuousOn (fun t => P t i j) (Icc 0 G.horizon)
  /-- The differential equation holds at interior times. -/
  hasDerivAt : ∀ t ∈ Ioo 0 G.horizon, ∀ i j, HasDerivAt (fun t => P t i j)
    (-((G.A t)ᵀ * P t + P t * G.A t + G.Q t - P t * (G.B t * (G.R t)⁻¹ * (G.B t)ᵀ -
      (γ ^ 2)⁻¹ • (G.D t * (G.D t)ᵀ)) * P t) i j) t
  /-- The final value is the weight of the final state. -/
  final : P G.horizon = G.finalQ
  /-- The solution is symmetric. -/
  isSymm : ∀ t ∈ Ioo 0 G.horizon, (P t).IsSymm

/-- The feedback rule of the controller. -/
noncomputable def controller (P : ℝ → Matrix n n ℝ) (t : ℝ) (x : n → ℝ) : m → ℝ :=
  -((G.R t)⁻¹ *ᵥ (G.B t)ᵀ *ᵥ P t *ᵥ x)

/-- The feedback rule of the disturbance. -/
noncomputable def disturbance (P : ℝ → Matrix n n ℝ) (t : ℝ) (x : n → ℝ) : k → ℝ :=
  (γ ^ 2)⁻¹ • (G.D t)ᵀ *ᵥ P t *ᵥ x

/-- The quadratic function of the state with the matrix `P t` at time `t`. -/
def quadraticValue (P : ℝ → Matrix n n ℝ) (z : ℝ × (n → ℝ)) : ℝ := z.2 ⬝ᵥ P z.1 *ᵥ z.2

omit [Fintype m] [Fintype k] [DecidableEq m] in
private theorem differentiableAt_quadraticValue {P : ℝ → Matrix n n ℝ} {t : ℝ}
    (h : ∀ i j, DifferentiableAt ℝ (fun t => P t i j) t) (x : n → ℝ) :
    DifferentiableAt ℝ (quadraticValue P) (t, x) := by
  have h' (i j : n) : DifferentiableAt ℝ (fun z : ℝ × (n → ℝ) => P z.1 i j) (t, x) :=
    DifferentiableAt.comp (g := fun t => P t i j) (f := Prod.fst) (t, x) (h i j)
      differentiableAt_fst
  have hx (i : n) : DifferentiableAt ℝ (fun z : ℝ × (n → ℝ) => z.2 i) (t, x) := by fun_prop
  exact DifferentiableAt.fun_sum fun i _ => (hx i).mul
    (DifferentiableAt.fun_sum fun j _ => (h' i j).mul (hx j))

private theorem fderiv_quadraticValue {P : ℝ → Matrix n n ℝ} {P' : Matrix n n ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => P t i j) (P' i j) t) (hsymm : (P t).IsSymm) (x v : n → ℝ) :
    fderiv ℝ (quadraticValue P) (t, x) (1, v) =
      x ⬝ᵥ P' *ᵥ x + 2 * ((P t *ᵥ x) ⬝ᵥ v) := by
  have hline : HasDerivAt (fun r : ℝ => (r, x + (r - t) • v)) (1, v) t := by
    refine (hasDerivAt_id t).prodMk (hasDerivAt_pi.mpr fun i => ?_)
    simpa using (((hasDerivAt_id t).sub_const t).mul_const (v i)).const_add (x i)
  have h₁ : HasDerivAt (fun r : ℝ => quadraticValue P (r, x + (r - t) • v))
      (fderiv ℝ (quadraticValue P) (t, x) (1, v)) t := by
    have := differentiableAt_quadraticValue (fun i j => (h i j).differentiableAt) x
    refine HasFDerivAt.comp_hasDerivAt (l := quadraticValue P)
      (l' := fderiv ℝ (quadraticValue P) (t, x)) t (f := fun r : ℝ => (r, x + (r - t) • v)) ?_ hline
    simpa using this.hasFDerivAt
  have hcoord (i : n) : HasDerivAt (fun r : ℝ => (x + (r - t) • v) i) (v i) t :=
    hasDerivAt_pi.mp hline.snd i
  have h₂ : HasDerivAt (fun r : ℝ => quadraticValue P (r, x + (r - t) • v))
      (∑ i, (v i * ∑ j, P t i j * x j + x i * ∑ j, (P' i j * x j + P t i j * v j))) t := by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hcoord i).fun_mul
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h i j).fun_mul (hcoord j))
    simp only [sub_self, zero_smul, add_zero] at this
    exact this
  rw [h₁.unique h₂]
  have e₁ : v ⬝ᵥ P t *ᵥ x = (P t *ᵥ x) ⬝ᵥ v := dotProduct_comm _ _
  have e₂ : x ⬝ᵥ P t *ᵥ v = (P t *ᵥ x) ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq]
  calc _ = v ⬝ᵥ P t *ᵥ x + (x ⬝ᵥ P' *ᵥ x + x ⬝ᵥ P t *ᵥ v) := by
        simp only [dotProduct, mulVec, Finset.sum_add_distrib, mul_add]
    _ = _ := by rw [e₁, e₂]; ring

variable {G γ} {P : ℝ → Matrix n n ℝ}

/-- With a solution of the Riccati equation, the cost rate is a difference of two squares. It only
depends on how far the actions are from the feedback rules.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax Design Problems*
(2nd ed.), §4.2.2, Theorem 4.2. The book has the factor `1 / 2` in the cost and in the value, with
the same Riccati equation and rules. -/
theorem IsRiccatiSolution.costRate_eq (h : G.IsRiccatiSolution γ P) (hγ : γ ≠ 0)
    (hR : ∀ t ∈ Ioo 0 G.horizon, (G.R t).PosDef) {t : ℝ} (ht : t ∈ Ioo 0 G.horizon)
    (x : n → ℝ) (u : m → ℝ) (w : k → ℝ) :
    (G.toDifferentialGame γ).costRate (quadraticValue P) t x (u, w) =
      (u - G.controller P t x) ⬝ᵥ G.R t *ᵥ (u - G.controller P t x) -
        γ ^ 2 * ((w - G.disturbance γ P t x) ⬝ᵥ (w - G.disturbance γ P t x)) := by
  have hP := h.isSymm t ht
  have hRs : (G.R t).IsSymm := (hR t ht).isHermitian
  let S := G.B t * (G.R t)⁻¹ * (G.B t)ᵀ - (γ ^ 2)⁻¹ • (G.D t * (G.D t)ᵀ)
  rw [DifferentialGame.costRate, fderiv_quadraticValue
    (P' := -((G.A t)ᵀ * P t + P t * G.A t + G.Q t - P t * S * P t)) (h.hasDerivAt t ht) hP]
  set y := P t *ᵥ x with hy
  -- Name the three quadratic terms of the Riccati equation.
  have hdrift : x ⬝ᵥ ((G.A t)ᵀ * P t) *ᵥ x = y ⬝ᵥ G.A t *ᵥ x := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hdrift' : x ⬝ᵥ (P t * G.A t) *ᵥ x = y ⬝ᵥ G.A t *ᵥ x := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hP.eq]
  have hquad (S : Matrix n n ℝ) : x ⬝ᵥ (P t * S * P t) *ᵥ x = y ⬝ᵥ S *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hP.eq]
  have hcontrol : y ⬝ᵥ (G.B t * (G.R t)⁻¹ * (G.B t)ᵀ) *ᵥ y =
      ((G.B t)ᵀ *ᵥ y) ⬝ᵥ (G.R t)⁻¹ *ᵥ (G.B t)ᵀ *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hdist : y ⬝ᵥ (G.D t * (G.D t)ᵀ) *ᵥ y = ((G.D t)ᵀ *ᵥ y) ⬝ᵥ ((G.D t)ᵀ *ᵥ y) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hBu : y ⬝ᵥ G.B t *ᵥ u = u ⬝ᵥ (G.B t)ᵀ *ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hDw : y ⬝ᵥ G.D t *ᵥ w = w ⬝ᵥ (G.D t)ᵀ *ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  -- Complete the two squares.
  have hu := complete_square hRs (hR t ht).isUnit ((G.B t)ᵀ *ᵥ y) 0 u
  have hγ' : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hw : γ ^ 2 * ((w - (γ ^ 2)⁻¹ • (G.D t)ᵀ *ᵥ y) ⬝ᵥ (w - (γ ^ 2)⁻¹ • (G.D t)ᵀ *ᵥ y)) =
      γ ^ 2 * (w ⬝ᵥ w) - 2 * (w ⬝ᵥ (G.D t)ᵀ *ᵥ y) +
        (γ ^ 2)⁻¹ * (((G.D t)ᵀ *ᵥ y) ⬝ᵥ ((G.D t)ᵀ *ᵥ y)) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm ((G.D t)ᵀ *ᵥ y) w]
    field_simp
    ring
  rw [controller, disturbance, ← hy, hw, sub_neg_eq_add]
  simp only [S, toDifferentialGame, neg_mulVec, add_mulVec, sub_mulVec, dotProduct_neg,
    dotProduct_add, dotProduct_sub, hdrift, hdrift', hquad, hcontrol, smul_mulVec,
    dotProduct_smul, smul_eq_mul, hdist, hBu, hDw]
  rw [dotProduct_comm _ u] at hu
  linarith

/-- **Linear-quadratic differential games.** A symmetric solution of the Riccati equation on the
whole horizon gives linear feedback rules that solve the equation of Isaacs, and the value is
quadratic.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax Design Problems*
(2nd ed.), §4.2.2, Theorem 4.2. The book has the factor `1 / 2` in the cost and in the value, with
the same Riccati equation and rules. -/
theorem IsRiccatiSolution.solvesIsaacs (h : G.IsRiccatiSolution γ P) (hγ : γ ≠ 0)
    (hR : ∀ t ∈ Ioo 0 G.horizon, (G.R t).PosDef) :
    (G.toDifferentialGame γ).SolvesIsaacs (quadraticValue P) (G.controller P)
      (G.disturbance γ P) where
  continuousOn := by
    have h' (i j : n) : ContinuousOn (fun z : ℝ × (n → ℝ) => P z.1 i j)
        (Icc 0 G.horizon ×ˢ univ) :=
      (h.continuousOn i j).comp continuousOn_fst fun _ hz => hz.1
    have hx (i : n) : Continuous fun z : ℝ × (n → ℝ) => z.2 i :=
      (continuous_apply i).comp continuous_snd
    exact continuousOn_finsetSum _ fun i _ => (hx i).continuousOn.mul
      (continuousOn_finsetSum _ fun j _ => (h' i j).mul (hx j).continuousOn)
  differentiableAt t ht x :=
    differentiableAt_quadraticValue (fun i j => (h.hasDerivAt t ht i j).differentiableAt) x
  terminal y := by
    change y ⬝ᵥ P G.horizon *ᵥ y = _
    rw [h.final]
    rfl
  isSaddlePoint t ht x u w := by
    change DifferentialGame.costRate _ _ _ _ (_, _) ≤ DifferentialGame.costRate _ _ _ _ (_, _)
    rw [h.costRate_eq hγ hR ht, h.costRate_eq hγ hR ht]
    have hu : 0 ≤ (u - G.controller P t x) ⬝ᵥ G.R t *ᵥ (u - G.controller P t x) := by
      simpa using (hR t ht).posSemidef.dotProduct_mulVec_nonneg (u - G.controller P t x)
    have hw : 0 ≤ γ ^ 2 * ((w - G.disturbance γ P t x) ⬝ᵥ (w - G.disturbance γ P t x)) :=
      mul_nonneg (sq_nonneg γ) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    simp only [sub_self, mulVec_zero, dotProduct_zero, mul_zero]
    linarith
  cost_eq_zero t ht x := by
    change DifferentialGame.costRate _ _ _ _ (_, _) = 0
    rw [h.costRate_eq hγ hR ht]
    simp

/-- From any initial state, the energy of the output, with the weight of the final state, is at most
`γ²` times the energy of the disturbance plus the value of the initial state.

The path needs a right derivative at each interior time. So this covers disturbances that may jump,
but not every square-integrable disturbance.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax Design Problems*
(2nd ed.), §4.5.2. -/
theorem IsRiccatiSolution.energy_add_terminal_le (h : G.IsRiccatiSolution γ P) (hγ : γ ≠ 0)
    (hR : ∀ t ∈ Ioo 0 G.horizon, (G.R t).PosDef) (hT : 0 ≤ G.horizon)
    {x : ℝ → n → ℝ} {w : ℝ → k → ℝ}
    (hx : (G.toDifferentialGame γ).IsPlay 0 x fun t => (G.controller P t (x t), w t))
    (hw : IntervalIntegrable (fun t => w t ⬝ᵥ w t) MeasureTheory.volume 0 G.horizon) :
    (∫ t in (0)..G.horizon, (x t ⬝ᵥ G.Q t *ᵥ x t +
        G.controller P t (x t) ⬝ᵥ G.R t *ᵥ G.controller P t (x t))) +
      x G.horizon ⬝ᵥ G.finalQ *ᵥ x G.horizon ≤
        γ ^ 2 * (∫ t in (0)..G.horizon, w t ⬝ᵥ w t) + x 0 ⬝ᵥ P 0 *ᵥ x 0 := by
  have hcost := (h.solvesIsaacs hγ hR).cost_le (left_mem_Icc.mpr hT) hx
  have hsum := intervalIntegral.integral_add hx.integrable (hw.const_mul (γ ^ 2))
  rw [intervalIntegral.integral_const_mul] at hsum
  simp only [toDifferentialGame, sub_add_cancel] at hsum
  simp only [DifferentialGame.cost, toDifferentialGame, quadraticValue] at hcost
  rw [hsum]
  linarith

/-- **Disturbance attenuation.** From the origin, the controller keeps the energy of the output,
with the weight of the final state, at or below `γ²` times the energy of the disturbance. The scope
is the same as in `energy_add_terminal_le`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax Design Problems*
(2nd ed.), §4.3.1, Theorem 4.5. -/
theorem IsRiccatiSolution.hinf_bound (h : G.IsRiccatiSolution γ P) (hγ : γ ≠ 0)
    (hR : ∀ t ∈ Ioo 0 G.horizon, (G.R t).PosDef) (hT : 0 ≤ G.horizon)
    {x : ℝ → n → ℝ} {w : ℝ → k → ℝ}
    (hx : (G.toDifferentialGame γ).IsPlay 0 x fun t => (G.controller P t (x t), w t))
    (hx₀ : x 0 = 0)
    (hw : IntervalIntegrable (fun t => w t ⬝ᵥ w t) MeasureTheory.volume 0 G.horizon) :
    (∫ t in (0)..G.horizon, (x t ⬝ᵥ G.Q t *ᵥ x t +
        G.controller P t (x t) ⬝ᵥ G.R t *ᵥ G.controller P t (x t))) +
      x G.horizon ⬝ᵥ G.finalQ *ᵥ x G.horizon ≤ γ ^ 2 * ∫ t in (0)..G.horizon, w t ⬝ᵥ w t := by
  simpa [hx₀] using h.energy_add_terminal_le hγ hR hT hx hw

end ZeroSumDifferentialLQGame

end

end GameTheoryLib
