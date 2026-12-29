module

public import GameTheoryLib.MathlibExtras.BudgetSet
public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Games with controlled laws and backward equations

In the weak formulation of a stochastic differential game, the paths are fixed and the actions
choose the law of the paths. The costs can depend on the whole path, so there is no value function
of time and state in general. The value is a process `Y` that solves a backward equation
`dY = -H dt + Z dB`, where `Y` is the terminal cost at the end.

By the theorem of Girsanov, the actions `u` and `w` add a drift to `B`. So under the law of `u` and
`w`, the process `Y` has the drift `driftGain t ω u w - H t ω`, where the gain is the product of `Z`
and the drift. The structure `SolvesBackward` contains this property for the means. It is a
hypothesis here: Mathlib has no stochastic integral yet, so the existence of `Y` and `Z` and the
theorem of Girsanov are not proved. The file `MathlibExtras/ChangeOfMeasure` has the part about
martingales.

The main theorem says that a saddle point of the static games with the cost
`runningCost + driftGain` is a saddle point of the whole game, if the static games have the value
`H`.

Reference: Hamadène & Lepeltier, *Zero-sum stochastic differential games and backward equations*,
Systems & Control Letters 24 (1995), pp. 259–263.
-/

namespace GameTheoryLib

@[expose] public section

open MathlibExtras Matrix MeasureTheory Set

/-- A zero-sum game in which the actions of both players choose the law of the outcome `ω`. The
actions can depend on time and on the outcome. The costs can depend on the whole outcome. -/
structure ControlledLawGame (Ω U W : Type*) [MeasurableSpace Ω] where
  /-- The time at which the game ends. -/
  horizon : ℝ
  /-- The law of the outcome under the actions of both players. -/
  law : (ℝ → Ω → U) → (ℝ → Ω → W) → Measure Ω
  /-- The cost per unit of time. -/
  runningCost : ℝ → Ω → U → W → ℝ
  /-- The cost at the end. -/
  terminalCost : Ω → ℝ

namespace ControlledLawGame

variable {Ω U W : Type*} [MeasurableSpace Ω] (G : ControlledLawGame Ω U W)

/-- The mean of the total cost. The first player minimizes it and the second player maximizes it. -/
noncomputable def expectedCost (u : ℝ → Ω → U) (w : ℝ → Ω → W) : ℝ :=
  ∫ ω, ((∫ t in 0..G.horizon, G.runningCost t ω (u t ω) (w t ω)) + G.terminalCost ω) ∂G.law u w

/-- The static game at time `t` and outcome `ω`: the running cost plus the gain from the drift. -/
def staticGame (driftGain : ℝ → Ω → U → W → ℝ) (t : ℝ) (ω : Ω) : ZeroSumGame U W ℝ where
  cost u w := G.runningCost t ω u w + driftGain t ω u w

/-- The backward equation for one pair of actions, in the form for means. The value starts at `y₀`
and ends at the terminal cost. Under the law of the actions, its drift is `driftGain - H`. The other
conditions say that all means in the cost exist. -/
structure SolvesBackward (driftGain : ℝ → Ω → U → W → ℝ) (H : ℝ → Ω → ℝ) (y₀ : ℝ)
    (u : ℝ → Ω → U) (w : ℝ → Ω → W) : Prop where
  /-- On almost every path, the running cost has an integral. -/
  ae_runningCost : ∀ᵐ ω ∂G.law u w,
    IntervalIntegrable (fun t => G.runningCost t ω (u t ω) (w t ω)) volume 0 G.horizon
  /-- The total running cost has a mean. -/
  integrable_runningCost :
    Integrable (fun ω => ∫ t in 0..G.horizon, G.runningCost t ω (u t ω) (w t ω)) (G.law u w)
  /-- The terminal cost has a mean. -/
  integrable_terminalCost : Integrable G.terminalCost (G.law u w)
  /-- On almost every path, the drift of the value has an integral. -/
  ae_drift : ∀ᵐ ω ∂G.law u w,
    IntervalIntegrable (fun t => driftGain t ω (u t ω) (w t ω) - H t ω) volume 0 G.horizon
  /-- The total drift has a mean. -/
  integrable_drift : Integrable
    (fun ω => ∫ t in 0..G.horizon, (driftGain t ω (u t ω) (w t ω) - H t ω)) (G.law u w)
  /-- The mean at the end is the start plus the mean of the total drift. -/
  integral_terminalCost : ∫ ω, G.terminalCost ω ∂G.law u w =
    y₀ + ∫ ω, (∫ t in 0..G.horizon, (driftGain t ω (u t ω) (w t ω) - H t ω)) ∂G.law u w

variable {G} {driftGain : ℝ → Ω → U → W → ℝ} {H : ℝ → Ω → ℝ} {y₀ : ℝ} {u : ℝ → Ω → U}
  {w : ℝ → Ω → W}

/-- The mean cost is the start value plus the mean of the difference between the static cost and
`H`. -/
theorem SolvesBackward.expectedCost_eq (h : G.SolvesBackward driftGain H y₀ u w) :
    G.expectedCost u w = y₀ + ∫ ω, (∫ t in 0..G.horizon,
      ((G.staticGame driftGain t ω).cost (u t ω) (w t ω) - H t ω)) ∂G.law u w := by
  rw [expectedCost, integral_add h.integrable_runningCost h.integrable_terminalCost,
    h.integral_terminalCost, add_left_comm,
    ← integral_add h.integrable_runningCost h.integrable_drift]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h.ae_runningCost, h.ae_drift] with ω h₁ h₂
  rw [← intervalIntegral.integral_add h₁ h₂]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [staticGame]
  ring

/-- If the static cost is never more than `H`, then the mean cost is at most the start value. -/
theorem SolvesBackward.expectedCost_le (h : G.SolvesBackward driftGain H y₀ u w)
    (hT : 0 ≤ G.horizon) (hH : ∀ t ∈ Icc 0 G.horizon, ∀ ω,
      (G.staticGame driftGain t ω).cost (u t ω) (w t ω) ≤ H t ω) :
    G.expectedCost u w ≤ y₀ := by
  rw [h.expectedCost_eq]
  have : ∫ ω, (∫ t in 0..G.horizon,
      ((G.staticGame driftGain t ω).cost (u t ω) (w t ω) - H t ω)) ∂G.law u w ≤ 0 := by
    refine integral_nonpos fun ω => ?_
    rw [Pi.zero_apply, ← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hT fun t ht => by linarith [hH t ht ω]
  linarith

/-- If the static cost is never less than `H`, then the mean cost is at least the start value. -/
theorem SolvesBackward.le_expectedCost (h : G.SolvesBackward driftGain H y₀ u w)
    (hT : 0 ≤ G.horizon) (hH : ∀ t ∈ Icc 0 G.horizon, ∀ ω,
      H t ω ≤ (G.staticGame driftGain t ω).cost (u t ω) (w t ω)) :
    y₀ ≤ G.expectedCost u w := by
  rw [h.expectedCost_eq]
  have : 0 ≤ ∫ ω, (∫ t in 0..G.horizon,
      ((G.staticGame driftGain t ω).cost (u t ω) (w t ω) - H t ω)) ∂G.law u w :=
    integral_nonneg fun ω => intervalIntegral.integral_nonneg hT fun t ht => by
      linarith [hH t ht ω]
  linarith

/-- If the static cost is `H`, then the mean cost is the start value. So the start value is the
value of the game if the static games have the value `H`. -/
theorem SolvesBackward.expectedCost_eq_start (h : G.SolvesBackward driftGain H y₀ u w)
    (hT : 0 ≤ G.horizon) (hH : ∀ t ∈ Icc 0 G.horizon, ∀ ω,
      (G.staticGame driftGain t ω).cost (u t ω) (w t ω) = H t ω) :
    G.expectedCost u w = y₀ :=
  le_antisymm (h.expectedCost_le hT fun t ht ω => (hH t ht ω).le)
    (h.le_expectedCost hT fun t ht ω => (hH t ht ω).ge)

/-- **Saddle points from backward equations.** Assume that `p` and `q` are a saddle point of the
static game with the value `H` at every time and outcome. Then `p` keeps the mean cost at most at
`y₀` against `w`, and `q` keeps it at least at `y₀` against `u`. The mean cost of `p` and `q` is
`y₀` by `SolvesBackward.expectedCost_eq_start`.

Reference: Hamadène & Lepeltier, *Zero-sum stochastic differential games and backward equations*,
Systems & Control Letters 24 (1995), pp. 259–263. -/
theorem saddle_of_solvesBackward (hT : 0 ≤ G.horizon) {p : ℝ → Ω → U} {q : ℝ → Ω → W}
    (hsaddle : ∀ t ∈ Icc 0 G.horizon, ∀ ω,
      (G.staticGame driftGain t ω).IsSaddlePoint (p t ω) (q t ω))
    (hH : ∀ t ∈ Icc 0 G.horizon, ∀ ω,
      (G.staticGame driftGain t ω).cost (p t ω) (q t ω) = H t ω)
    (hpw : G.SolvesBackward driftGain H y₀ p w) (huq : G.SolvesBackward driftGain H y₀ u q) :
    G.expectedCost p w ≤ y₀ ∧ y₀ ≤ G.expectedCost u q :=
  ⟨hpw.expectedCost_le hT fun t ht ω =>
      (hsaddle t ht ω (p t ω) (w t ω)).trans_eq (hH t ht ω),
    huq.le_expectedCost hT fun t ht ω =>
      (hH t ht ω).symm.trans_le (hsaddle t ht ω (u t ω) (q t ω))⟩

section Blotto

variable {ι : Type*} [Fintype ι] {α β : ℝ}

/-- The static game of a Blotto game in continuous time with different budgets. The maximizer has
the budget `α` and the minimizer has the budget `β`, and `Z t ω` contains the gains from more
resources on each battlefield. Both players put everything on a battlefield with the largest gain,
if it is positive.

Reference: Hazzami, thesis (2026), §2.5. -/
theorem isSaddlePoint_blotto (G : ControlledLawGame Ω (budgetSet ι β) (budgetSet ι α))
    (hG : ∀ t ω b a, G.runningCost t ω b a = 0) (Z : ℝ → Ω → ι → ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (t : ℝ) (ω : Ω) :
    (G.staticGame (fun t ω b a => ((a : ι → ℝ) - (b : ι → ℝ)) ⬝ᵥ Z t ω) t ω).IsSaddlePoint
        ⟨focus β (Z t ω), focus_mem_budgetSet hβ _⟩ ⟨focus α (Z t ω), focus_mem_budgetSet hα _⟩ ∧
      (G.staticGame (fun t ω b a => ((a : ι → ℝ) - (b : ι → ℝ)) ⬝ᵥ Z t ω) t ω).cost
        ⟨focus β (Z t ω), focus_mem_budgetSet hβ _⟩ ⟨focus α (Z t ω), focus_mem_budgetSet hα _⟩ =
          (α - β) * max 0 (⨆ i, Z t ω i) := by
  refine ⟨fun b a => ?_, ?_⟩
  · have h₁ := dotProduct_le_focus a.2 (Z t ω)
    have h₂ := dotProduct_le_focus b.2 (Z t ω)
    simp only [staticGame, hG, sub_dotProduct, zero_add]
    linarith
  · simp only [staticGame, hG, sub_dotProduct, zero_add, focus_dotProduct]
    ring

end Blotto

end ControlledLawGame

end

end GameTheoryLib
