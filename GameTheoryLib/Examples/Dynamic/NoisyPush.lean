module

public import GameTheoryLib.Dynamic.Differential.Stochastic.Brownian
public import GameTheoryLib.Dynamic.Differential.Stochastic.Verification

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pushing a noisy point

Two players push a point on a line for one unit of time, and a Brownian motion moves it as well. The
first player wants a small mean of the final position, and the second wants a large one. Effort is
costly, and it costs the second player twice as much. Both players push with constant strength, and
the noise does not change the value `x - (1 - t) / 8`.
-/

namespace GameTheoryLib.Examples.NoisyPush

public section

open MeasureTheory ProbabilityTheory Set StochasticDifferentialGame
open scoped NNReal

/-- The drift is the sum of the two efforts, and the volatility is `σ`. -/
@[expose] noncomputable def game (σ : ℝ) : StochasticDifferentialGame ℝ (ℝ × ℝ) ℝ Unit where
  horizon := 1
  dynamics _ _ a := a.1 + a.2
  runningCost _ _ a := a.1 ^ 2 - 2 * a.2 ^ 2
  terminalCost x := x
  diffusion _ _ _ _ := σ

/-- The value of the game at each time and position. -/
@[expose] noncomputable def value (z : ℝ × ℝ) : ℝ := z.2 - (1 - z.1) / 8

private noncomputable def slope : ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ + (1 / 8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ

private theorem fderiv_value (z : ℝ × ℝ) : fderiv ℝ value z = slope := by
  have h : HasFDerivAt (fun z => slope z - 1 / 8) slope z := slope.hasFDerivAt.sub_const _
  refine HasFDerivAt.fderiv (h.congr_of_eventuallyEq (.of_forall fun w => ?_))
  simp only [value, slope]
  simp
  ring

private theorem contDiff_value : ContDiff ℝ 2 value := by
  unfold value
  fun_prop

variable (σ : ℝ)

/-- The first player pushes with strength one half, and the second with one quarter. -/
theorem solvesIsaacs : (game σ).SolvesIsaacs value (fun _ _ => -(1 / 2)) fun _ _ => 1 / 4 := by
  have hrate (t x u w : ℝ) : (game σ).costRate value t x (u, w) =
      (u + 1 / 2) ^ 2 - 2 * (w - 1 / 4) ^ 2 := by
    rw [costRate, generator_eq_driftGenerator (c := u + w) (σ := σ) contDiff_value rfl rfl,
      MathlibExtras.driftGenerator]
    simp only [fderiv_value, fderiv_fun_const, slope, game]
    simp
    ring
  refine ⟨.of_contDiff _ contDiff_value, fun y => ?_, fun t _ x u w => ?_, fun t _ x => ?_⟩
  · simp [value, game]
  · change (game σ).costRate value t x (_, w) ≤ (game σ).costRate value t x (u, _)
    rw [hrate, hrate]
    simp only [neg_add_cancel, sub_self]
    nlinarith [sq_nonneg (u + 1 / 2), sq_nonneg (w - 1 / 4)]
  · change (game σ).costRate value t x (_, _) = 0
    rw [hrate]
    simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- For constant efforts `u` and `w`, a Brownian motion with drift `u + w` is a play. -/
theorem isPlay (hB : IsPreBrownianReal B P) (hcont : ∀ ω, Continuous (B · ω))
    (hmeas : ∀ t, Measurable (B t)) (x₀ u w : ℝ) :
    (game σ).IsPlay P value 0 (fun t ω => x₀ + (u + w) * t + σ * B t.toNNReal ω)
      fun _ _ => (u, w) := by
  refine isPlay_brownian (C := max ‖slope‖ |u ^ 2 - 2 * w ^ 2|) (k := 0) hB hcont hmeas
    contDiff_value (fun z => ?_) (fun z => ?_) zero_le_one (fun y => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl) (cost := fun _ => u ^ 2 - 2 * w ^ 2) (fun _ _ => rfl)
    continuous_const (fun z => ?_) x₀
  · simp [fderiv_value]
  · simp only [fderiv_value, fderiv_fun_const]
    simp
  · simp [value, game]
  · simp

/-- If both players play well, then the mean cost from `x₀` is `x₀ - 1 / 8`, whatever the noise. -/
theorem expectedCost_eq (hB : IsPreBrownianReal B P) (hcont : ∀ ω, Continuous (B · ω))
    (hmeas : ∀ t, Measurable (B t)) (x₀ : ℝ) :
    (game σ).expectedCost P 0 (fun t ω => x₀ + (-(1 / 2) + 1 / 4) * t + σ * B t.toNNReal ω)
      (fun _ _ => (-(1 / 2), 1 / 4)) = x₀ - 1 / 8 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine ((solvesIsaacs σ).expectedCost_eq ⟨le_rfl, zero_le_one⟩
    (isPlay σ hB hcont hmeas x₀ _ _)).trans ?_
  have h₀ : ∀ᵐ ω ∂P, value (0, x₀ + (-(1 / 2) + 1 / 4) * 0 + σ * B (0 : ℝ).toNNReal ω) =
      x₀ - 1 / 8 := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    rw [Real.toNNReal_zero, hω, value]
    ring
  rw [integral_congr_ae h₀]
  simp

end

end GameTheoryLib.Examples.NoisyPush
