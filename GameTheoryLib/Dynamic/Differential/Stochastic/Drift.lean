module

public import GameTheoryLib.Dynamic.Differential.Stochastic.Backward
public import GameTheoryLib.Dynamic.Differential.Stochastic.Contract
public import GameTheoryLib.Dynamic.Differential.Stochastic.Defs
public import GameTheoryLib.Dynamic.Differential.Stochastic.Integral

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Games in which the actions choose the drift

The theorems about stochastic games in this folder have hypotheses about means: `IsPlay` contains
the formula of Dynkin, and the two structures `SolvesBackward` contain a backward equation. This
file proves these hypotheses for each `StochasticIntegral`. So a construction of the stochastic
integral gives all of them at once.

* `driftGame`: the game in which the actions choose the drift of the noise.
* `solvesBackward_driftGame`: a backward equation on almost every path gives the equation for means.
* `saddle_of_backwardEquation`: the theorem of Hamadène and Lepeltier for a stochastic integral.
* `Contract.solvesExponentialBackward_of_integral`: the backward equation for a contract.
* `StochasticDifferentialGame.isPlay_of_ito`: the formula of Itô gives the formula of Dynkin.

The existence of a solution of the backward equation is still an assumption.

Reference: Hamadène & Lepeltier, *Zero-sum stochastic differential games and backward equations*,
Systems & Control Letters 24 (1995), pp. 259–263.
-/

namespace GameTheoryLib

@[expose] public section

open MathlibExtras Matrix MeasureTheory Set

variable {Ω U W ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {T : ℝ}

namespace ControlledLawGame

/-- The zero-sum game in which the actions `u` and `w` give the noise the drift `b t ω u w`. -/
noncomputable def driftGame (I : StochasticIntegral P T ι) (b : ℝ → Ω → U → W → ι → ℝ)
    (f : ℝ → Ω → U → W → ℝ) (g : Ω → ℝ) : ControlledLawGame Ω U W where
  horizon := T
  law u w := I.law fun t ω => b t ω (u t ω) (w t ω)
  runningCost := f
  terminalCost := g

variable {I : StochasticIntegral P T ι} {b : ℝ → Ω → U → W → ι → ℝ} {f : ℝ → Ω → U → W → ℝ}
  {g : Ω → ℝ} {H : ℝ → Ω → ℝ} {y₀ : ℝ} {z : ℝ → Ω → ι → ℝ} {u : ℝ → Ω → U} {w : ℝ → Ω → W}

/-- The conditions on a pair of actions under which its mean cost is defined. -/
structure IsAdmissible (I : StochasticIntegral P T ι) (b : ℝ → Ω → U → W → ι → ℝ)
    (f : ℝ → Ω → U → W → ℝ) (u : ℝ → Ω → U) (w : ℝ → Ω → W) : Prop where
  /-- The drift is an integrand. -/
  drift_mem : (fun t ω => b t ω (u t ω) (w t ω)) ∈ I.integrands
  /-- On almost every path, the running cost has an integral. -/
  ae_runningCost : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => f t ω (u t ω) (w t ω)) volume 0 T
  /-- The total running cost has a mean. -/
  integrable_runningCost : Integrable (fun ω => ∫ t in 0..T, f t ω (u t ω) (w t ω))
    (I.law fun t ω => b t ω (u t ω) (w t ω))

/-- A solution of the backward equation: the terminal cost is `y₀ - ∫ H dt + ∫ z dB`, on almost
every path. The other conditions say that the integral of `H` is defined and bounded. -/
structure BackwardEquation (I : StochasticIntegral P T ι) (g : Ω → ℝ) (H : ℝ → Ω → ℝ) (y₀ : ℝ)
    (z : ℝ → Ω → ι → ℝ) : Prop where
  /-- The process `z` is an integrand. -/
  mem_integrands : z ∈ I.integrands
  /-- On almost every path, `H` has an integral. -/
  ae_intervalIntegrable : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => H t ω) volume 0 T
  /-- The integral of `H` is measurable. -/
  aemeasurable : AEMeasurable (fun ω => ∫ t in 0..T, H t ω) P
  /-- The integral of `H` is bounded. -/
  exists_abs_le : ∃ C, ∀ᵐ ω ∂P, |∫ t in 0..T, H t ω| ≤ C
  /-- The equation. -/
  terminal_eq : ∀ᵐ ω ∂P, g ω = y₀ - (∫ t in 0..T, H t ω) + I.integral z ω

/-- A backward equation on almost every path gives the backward equation for means, for all
admissible actions. This is where the theorem of Girsanov is used. -/
theorem solvesBackward_driftGame (h : BackwardEquation I g H y₀ z) (ha : IsAdmissible I b f u w) :
    (driftGame I b f g).SolvesBackward (fun t ω u w => z t ω ⬝ᵥ b t ω u w) H y₀ u w := by
  set θ : ℝ → Ω → ι → ℝ := fun t ω => b t ω (u t ω) (w t ω) with hθ
  have hac := I.law_absolutelyContinuous θ
  have := I.isProbabilityMeasure_law ha.drift_mem
  obtain ⟨C, hC⟩ := h.exists_abs_le
  have hH : Integrable (fun ω => ∫ t in 0..T, H t ω) (I.law θ) :=
    .of_bound (h.aemeasurable.mono_ac hac).aestronglyMeasurable C (hac.ae_le hC)
  obtain ⟨hz, hzθ⟩ := I.integral_law h.mem_integrands ha.drift_mem
  have hb := I.integrable_bracket_law ha.drift_mem h.mem_integrands ha.drift_mem
  have hdrift : (fun ω => ∫ t in 0..T, (z t ω ⬝ᵥ θ t ω - H t ω)) =ᵐ[I.law θ]
      fun ω => StochasticIntegral.bracket T z θ ω - ∫ t in 0..T, H t ω := hac.ae_le <| by
    filter_upwards [I.ae_intervalIntegrable h.mem_integrands ha.drift_mem,
      h.ae_intervalIntegrable] with ω h₁ h₂
    exact intervalIntegral.integral_sub h₁ h₂
  have hg : ∀ᵐ ω ∂I.law θ, g ω = y₀ - (∫ t in 0..T, H t ω) + I.integral z ω :=
    hac.ae_le h.terminal_eq
  have hyH : Integrable (fun ω => y₀ - ∫ t in 0..T, H t ω) (I.law θ) :=
    (integrable_const y₀).sub hH
  exact
    { ae_runningCost := hac.ae_le ha.ae_runningCost
      integrable_runningCost := ha.integrable_runningCost
      integrable_terminalCost := (hyH.add hz).congr (hg.mono fun _ h => h.symm)
      ae_drift := hac.ae_le <| by
        filter_upwards [I.ae_intervalIntegrable h.mem_integrands ha.drift_mem,
          h.ae_intervalIntegrable] with ω h₁ h₂
        exact h₁.sub h₂
      integrable_drift := (hb.sub hH).congr hdrift.symm
      integral_terminalCost := by
        change ∫ ω, g ω ∂I.law θ = y₀ + ∫ ω, (∫ t in 0..T, (z t ω ⬝ᵥ θ t ω - H t ω)) ∂I.law θ
        rw [integral_congr_ae hg, integral_congr_ae hdrift,
          integral_add hyH hz, integral_sub (integrable_const y₀) hH,
          integral_sub hb hH, hzθ]
        simp
        ring }

/-- If the static cost of `u` and `w` is `H`, then their mean cost is the start value `y₀`. For a
saddle point of the static games with the value `H`, this is the value of the whole game. -/
theorem expectedCost_eq_of_backwardEquation (h : BackwardEquation I g H y₀ z)
    (hH : ∀ t ∈ Icc 0 T, ∀ ω, f t ω (u t ω) (w t ω) + z t ω ⬝ᵥ b t ω (u t ω) (w t ω) = H t ω)
    (ha : IsAdmissible I b f u w) : (driftGame I b f g).expectedCost u w = y₀ :=
  (solvesBackward_driftGame h ha).expectedCost_eq_start I.horizon_nonneg hH

/-- **Saddle points from backward equations, for a stochastic integral.** Let `z` solve the backward
equation with the value `H` of the static games. If `p` and `q` are a saddle point of the static
game at every time and outcome, then they are a saddle point of the whole game among the admissible
actions. By `expectedCost_eq_of_backwardEquation`, the value is `y₀`.

Reference: Hamadène & Lepeltier (1995). -/
theorem saddle_of_backwardEquation (h : BackwardEquation I g H y₀ z) {p : ℝ → Ω → U}
    {q : ℝ → Ω → W}
    (hsaddle : ∀ t ∈ Icc 0 T, ∀ ω, ((driftGame I b f g).staticGame
      (fun t ω u w => z t ω ⬝ᵥ b t ω u w) t ω).IsSaddlePoint (p t ω) (q t ω))
    (hH : ∀ t ∈ Icc 0 T, ∀ ω, f t ω (p t ω) (q t ω) + z t ω ⬝ᵥ b t ω (p t ω) (q t ω) = H t ω)
    (hpw : IsAdmissible I b f p w) (huq : IsAdmissible I b f u q) :
    (driftGame I b f g).expectedCost p w ≤ y₀ ∧ y₀ ≤ (driftGame I b f g).expectedCost u q :=
  saddle_of_solvesBackward I.horizon_nonneg hsaddle hH (solvesBackward_driftGame h hpw)
    (solvesBackward_driftGame h huq)

end ControlledLawGame

/-- **The backward equation for a contract.** Under the law of the drift `θ`, let the reward be
`y + D + ∫ z dB' + γ / 2 * ∫ |z|² dt`, where `B'` is the noise without its drift. Then the last two
terms are worth nothing for the exponential utility.

Reference: Hazzami, thesis (2026), Proposition 3.3.6, for `z` of bounded energy. -/
theorem Contract.solvesExponentialBackward_of_integral (I : StochasticIntegral P T ι) {γ y C : ℝ}
    {S D : Ω → ℝ} {z θ : ℝ → Ω → ι → ℝ} (hγ : 0 ≤ γ) (hz : z ∈ I.integrands)
    (hθ : θ ∈ I.integrands) (hD : AEMeasurable D P) (hC : ∀ᵐ ω ∂P, -C ≤ D ω)
    (hS : ∀ᵐ ω ∂P, S ω =
      y + D ω + (I.integral z ω - StochasticIntegral.bracket T z θ ω +
        γ / 2 * StochasticIntegral.bracket T z z ω)) :
    Contract.SolvesExponentialBackward (I.law θ) γ y S D := by
  set J := I.shift θ hθ
  have hac := I.law_absolutelyContinuous θ
  have hγz : (-γ) • z ∈ J.integrands := I.integrands.smul_mem (-γ) hz
  let M : Ω → ℝ := fun ω => J.integral z ω + γ / 2 * StochasticIntegral.bracket T z z ω
  have hM : (fun ω => Real.exp (-γ * M ω)) =ᵐ[I.law θ] J.density ((-γ) • z) := by
    filter_upwards [J.integral_smul (-γ) z hz] with ω h
    rw [StochasticIntegral.density, h, StochasticIntegral.bracket_smul_smul]
    congr 1
    ring
  have hSM : ∀ᵐ ω ∂I.law θ, S ω = y + D ω + M ω := hac.ae_le hS
  have hMi : Integrable (fun ω => Real.exp (-γ * M ω)) (I.law θ) :=
    (J.integrable_density hγz).congr hM.symm
  refine ⟨?_, M, (integral_congr_ae hM).trans (J.integral_exp _ hγz), hSM⟩
  have hSmeas : AEMeasurable S (I.law θ) := by
    refine AEMeasurable.congr (f := fun ω => y + D ω + M ω) ?_ (hSM.mono fun ω h => h.symm)
    exact ((hD.mono_ac hac).const_add y).add
      ((J.aemeasurable_integral z hz).add ((J.aemeasurable_bracket z hz).const_mul _))
  refine (hMi.const_mul (Real.exp (-γ * (y - C)))).mono'
    (hSmeas.const_mul (-γ)).exp.aestronglyMeasurable ?_
  filter_upwards [hSM, hac.ae_le hC] with ω h₁ h₂
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp, h₁]
  nlinarith

namespace StochasticDifferentialGame

variable {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {G : StochasticDifferentialGame X A ℝ ι} {V : ℝ × X → ℝ} {x : ℝ → Ω → X} {a : ℝ → Ω → A}

/-- **The formula of Itô gives the formula of Dynkin.** The integrand `z` contains the derivatives
of `V` in the directions of the noise. Under the law of a drift `θ`, the statement holds for the
integral `I.shift θ`. -/
theorem isPlay_of_ito (I : StochasticIntegral P G.horizon ι) {z : ℝ → Ω → ι → ℝ}
    (hz : z ∈ I.integrands)
    (hf : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => G.runningCost t (x t ω) (a t ω))
      volume 0 G.horizon)
    (hfi : Integrable (fun ω => ∫ t in 0..G.horizon, G.runningCost t (x t ω) (a t ω)) P)
    (hg : Integrable (fun ω => G.terminalCost (x G.horizon ω)) P)
    (hG : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => G.generator V t (x t ω) (a t ω))
      volume 0 G.horizon)
    (hGi : Integrable (fun ω => ∫ t in 0..G.horizon, G.generator V t (x t ω) (a t ω)) P)
    (h₀ : Integrable (fun ω => V (0, x 0 ω)) P)
    (hito : ∀ᵐ ω ∂P, V (G.horizon, x G.horizon ω) = V (0, x 0 ω) +
      (∫ t in 0..G.horizon, G.generator V t (x t ω) (a t ω)) + I.integral z ω) :
    G.IsPlay P V 0 x a where
  ae_runningCost := hf
  integrable_runningCost := hfi
  integrable_terminalCost := hg
  ae_generator := hG
  integrable_generator := hGi
  integrable_final := ((h₀.add hGi).add (I.integrable_integral hz)).congr
    (hito.mono fun _ h => h.symm)
  dynkin := by
    have h : Integrable (fun ω => V (0, x 0 ω) +
      ∫ t in 0..G.horizon, G.generator V t (x t ω) (a t ω)) P := h₀.add hGi
    rw [integral_congr_ae hito, integral_add h (I.integrable_integral hz),
      I.integral_eq_zero hz, add_zero, integral_add h₀ hGi]

end StochasticDifferentialGame

end

end GameTheoryLib
