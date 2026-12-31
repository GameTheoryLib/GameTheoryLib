module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Topology.Metrizable.Basic

import GameTheoryLib.MathlibExtras.GibbsVariational
import GameTheoryLib.MathlibExtras.ProbabilityMeasureFixedPoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Population games with a continuum of actions and an entropy cost

A large population chooses actions in a measurable space `X`. Its state is the probability measure
of the actions, and the payoff of an action depends on the state. Moving away from a reference
measure `ρ` costs `η` times the Kullback–Leibler divergence. In an equilibrium, the state maximizes
the average payoff minus this cost.

* For bounded payoffs, the only best reply to `μ` is the Gibbs measure, with a density proportional
  to `exp (payoff μ x / η)`.
* An equilibrium exists on a compact metrizable space if payoffs are bounded, and continuous in the
  state at all states `μ` with `ρ ≪ μ`, for `ρ`-almost every action.

The payoff does not have to be continuous in the action. The restriction to states with `ρ ≪ μ`
matters for payoffs that depend on ranks, see `GameTheoryLib.Population.RankReward`.
-/

namespace GameTheoryLib

@[expose] public section

open Filter InformationTheory MathlibExtras MeasureTheory
open scoped Topology

/-- A game in a large population with the actions `X`. The state of the population is a probability
measure on the actions, and it determines the payoff of every action. -/
structure ContinuumPopulationGame (X : Type*) [MeasurableSpace X] where
  /-- The payoff of an action in a state of the population. -/
  payoff : ProbabilityMeasure X → X → ℝ

namespace ContinuumPopulationGame

variable {X : Type*} [MeasurableSpace X]

/-- A state is an equilibrium for the reference measure `ρ` and the entropy cost `η` if it maximizes
the average payoff minus `η` times the Kullback–Leibler divergence from `ρ`. Only measures with a
finite divergence are allowed. -/
def IsEntropicEquilibrium (G : ContinuumPopulationGame X) (ρ : Measure X) (η : ℝ)
    (μ : ProbabilityMeasure X) : Prop :=
  klDiv (μ : Measure X) ρ ≠ ⊤ ∧ ∀ ν : ProbabilityMeasure X, klDiv (ν : Measure X) ρ ≠ ⊤ →
    ∫ x, G.payoff μ x ∂(ν : Measure X) - η * (klDiv (ν : Measure X) ρ).toReal ≤
      ∫ x, G.payoff μ x ∂(μ : Measure X) - η * (klDiv (μ : Measure X) ρ).toReal

variable {G : ContinuumPopulationGame X} {ρ : Measure X} [IsProbabilityMeasure ρ] {η : ℝ}
  {μ : ProbabilityMeasure X}

/-- For bounded payoffs, a state is an equilibrium if and only if it is the Gibbs measure of its own
payoffs. -/
theorem isEntropicEquilibrium_iff (hη : 0 < η) (hm : Measurable (G.payoff μ))
    (hb : ∃ C, ∀ x, |G.payoff μ x| ≤ C) :
    G.IsEntropicEquilibrium ρ η μ ↔ (μ : Measure X) = ρ.tilted fun x => G.payoff μ x / η := by
  obtain ⟨C, hC⟩ := hb
  set f : X → ℝ := fun x => G.payoff μ x / η with hf
  have hfm : Measurable f := hm.div_const η
  have hfC (x : X) : |f x| ≤ C / η := by
    rw [hf, abs_div, abs_of_pos hη]
    exact div_le_div_of_nonneg_right (hC x) hη.le
  have hint (ν : Measure X) [IsFiniteMeasure ν] : Integrable f ν :=
    .of_bound hfm.aestronglyMeasurable _ (.of_forall hfC)
  have hexp : Integrable (fun x => Real.exp (f x)) ρ :=
    .of_bound hfm.exp.aestronglyMeasurable (Real.exp (C / η)) (.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hfC x)))
  have hprob := isProbabilityMeasure_tilted hexp
  -- Divide the objective by `η`.
  have hobj (ν : Measure X) : ∫ x, G.payoff μ x ∂ν - η * (klDiv ν ρ).toReal =
      η * (∫ x, f x ∂ν - (klDiv ν ρ).toReal) := by
    rw [mul_sub, ← integral_const_mul]
    simp only [hf, mul_div_cancel₀ _ hη.ne']
  simp only [IsEntropicEquilibrium, hobj, mul_le_mul_iff_right₀ hη]
  refine ⟨fun ⟨hfin, h⟩ => ?_, fun h => ?_⟩
  · refine eq_tilted_of_le hfin (hint _) hexp ?_
    rw [← integral_tilted_sub_toReal_klDiv (hint _) hexp]
    exact h ⟨_, hprob⟩ (klDiv_tilted_ne_top (hint _) hexp)
  · rw [h]
    refine ⟨klDiv_tilted_ne_top (hint _) hexp, fun ν hν => ?_⟩
    rw [integral_tilted_sub_toReal_klDiv (hint _) hexp]
    exact integral_sub_toReal_klDiv_le hν (hint _) hexp

section Existence

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X]

/-- The mixture of two probability measures. -/
private noncomputable def mix (ρ : Measure X) [IsProbabilityMeasure ρ] (c : ℝ) (h₀ : 0 ≤ c)
    (h₁ : c ≤ 1) (ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal c • ρ + ENNReal.ofReal (1 - c) • (ν : Measure X), ⟨by
    simp [← ENNReal.ofReal_add h₀ (sub_nonneg.mpr h₁)]⟩⟩

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] in
private theorem continuous_mix {c : ℝ} (h₀ : 0 ≤ c) (h₁ : c ≤ 1) :
    Continuous (mix ρ c h₀ h₁) := by
  refine continuous_iff_continuousAt.mpr fun ν =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ => ?_
  have h (ν : ProbabilityMeasure X) : ∫ x, φ x ∂(mix ρ c h₀ h₁ ν : Measure X) =
      c * ∫ x, φ x ∂ρ + (1 - c) * ∫ x, φ x ∂(ν : Measure X) := by
    simp only [mix, ProbabilityMeasure.coe_mk]
    rw [integral_add_measure ((φ.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((φ.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal h₀, ENNReal.toReal_ofReal (sub_nonneg.mpr h₁)]
    simp only [smul_eq_mul]
  simp only [h]
  exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id φ).const_mul _
    ).const_add _

/-- An equilibrium with an entropy cost exists if payoffs are bounded and measurable, and the payoff
of `ρ`-almost every action is continuous in the state at every state `μ` with `ρ ≪ μ`.

The best reply to every state has a density of at least `2 * c` for some `c > 0`. Write a state as a
mixture of `ρ` with the weight `c` and of another state `ν`. The proof applies the
Schauder–Tychonoff theorem to the map between the states `ν`.

If the payoffs are continuous at all states, this is Theorem 4.5.6 of Hazzami's thesis (2026). -/
theorem exists_isEntropicEquilibrium (hη : 0 < η) (hm : ∀ μ, Measurable (G.payoff μ))
    (hb : ∃ C, ∀ μ x, |G.payoff μ x| ≤ C)
    (hc : ∀ μ : ProbabilityMeasure X, ρ ≪ μ → ∀ᵐ x ∂ρ, ContinuousAt (fun μ => G.payoff μ x) μ) :
    ∃ μ, G.IsEntropicEquilibrium ρ η μ := by
  obtain ⟨C, hC⟩ := hb
  have : Nonempty X := ρ.nonempty_of_neZero
  let f (μ : ProbabilityMeasure X) (x : X) : ℝ := G.payoff μ x / η
  let K := C / η
  have hfm (μ) : Measurable (f μ) := (hm μ).div_const η
  have hfK (μ x) : |f μ x| ≤ K := by
    simp only [f, abs_div, abs_of_pos hη]
    exact div_le_div_of_nonneg_right (hC μ x) hη.le
  have hK : 0 ≤ K := (abs_nonneg _).trans (hfK ⟨ρ, inferInstance⟩ (Classical.arbitrary X))
  have hup (μ x) : Real.exp (f μ x) ≤ Real.exp K :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hfK μ x))
  have hlow (μ x) : Real.exp (-K) ≤ Real.exp (f μ x) :=
    Real.exp_le_exp.mpr (neg_le_of_abs_le (hfK μ x))
  have hexp (μ) : Integrable (fun x => Real.exp (f μ x)) ρ :=
    .of_bound (hfm μ).exp.aestronglyMeasurable (Real.exp K) (.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact hup μ x)
  let Z (μ) : ℝ := ∫ x, Real.exp (f μ x) ∂ρ
  have hZ (μ) : 0 < Z μ := integral_exp_pos (hexp μ)
  have hZle (μ) : Z μ ≤ Real.exp K :=
    (integral_mono (hexp μ) (integrable_const _) (hup μ)).trans_eq (by simp)
  have hZge (μ) : Real.exp (-K) ≤ Z μ :=
    (integral_mono (integrable_const _) (hexp μ) (hlow μ)).trans_eq' (by simp)
  let g (μ) (x : X) : ℝ := Real.exp (f μ x) / Z μ
  let c : ℝ := Real.exp (-K) / Real.exp K / 2
  have hc₀ : 0 < c := by positivity
  have hratio : Real.exp (-K) / Real.exp K ≤ 1 :=
    div_le_one_of_le₀ (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos K).le
  have hc₁ : c < 1 := by
    simp only [c]
    linarith
  have h1c : 0 < 1 - c := sub_pos.mpr hc₁
  have hcg (μ x) : c ≤ g μ x := by
    have h : Real.exp (-K) / Real.exp K ≤ g μ x :=
      div_le_div₀ (Real.exp_pos _).le (hlow μ x) (hZ μ) (hZle μ)
    have h' : 0 < Real.exp (-K) / Real.exp K := by positivity
    simp only [c]
    linarith
  have hgle (μ x) : g μ x ≤ Real.exp K / Real.exp (-K) :=
    div_le_div₀ (Real.exp_pos _).le (hup μ x) (Real.exp_pos _) (hZge μ)
  have hgm (μ) : Measurable (g μ) := (hfm μ).exp.div_const _
  have hgint (μ) : Integrable (g μ) ρ := (hexp μ).div_const _
  have hg1 (μ) : ∫ x, g μ x ∂ρ = 1 := by
    simp only [g, integral_div]
    exact div_self (hZ μ).ne'
  -- The density of the other state in the mixture.
  let d (μ) (x : X) : ℝ := (g μ x - c) / (1 - c)
  have hd₀ (μ x) : 0 ≤ d μ x := div_nonneg (sub_nonneg.mpr (hcg μ x)) h1c.le
  have hdm (μ) : Measurable (d μ) := ((hgm μ).sub_const c).div_const _
  have hdint (μ) : Integrable (d μ) ρ := ((hgint μ).sub (integrable_const c)).div_const _
  have hd1 (μ) : ∫ x, d μ x ∂ρ = 1 := by
    simp only [d, integral_div]
    rw [integral_sub (hgint μ) (integrable_const c), hg1]
    simp [div_self h1c.ne']
  let Φ := mix ρ c hc₀.le hc₁.le
  let S (ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
    ⟨ρ.withDensity fun x => ENNReal.ofReal (d (Φ ν) x), ⟨by
      rw [withDensity_apply _ .univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hdint _) (.of_forall (hd₀ _)), hd1,
        ENNReal.ofReal_one]⟩⟩
  have hS (ν : ProbabilityMeasure X) (φ : X → ℝ) :
      ∫ x, φ x ∂(S ν : Measure X) = ∫ x, d (Φ ν) x * φ x ∂ρ := by
    simp only [S, ProbabilityMeasure.coe_mk]
    rw [integral_withDensity_eq_integral_toReal_smul (hdm _).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hd₀ _ _), smul_eq_mul]
  have hac (ν : ProbabilityMeasure X) : ρ ≪ (Φ ν : Measure X) := by
    refine .mk fun s _ hs => ?_
    simp only [Φ, mix, ProbabilityMeasure.coe_mk, add_apply, smul_apply,
      smul_eq_mul, add_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero, not_le.mpr hc₀,
      false_or] at hs
    exact hs.1
  have hΦ : Continuous Φ := continuous_mix hc₀.le hc₁.le
  have hcont : Continuous S := by
    refine continuous_iff_continuousAt.mpr fun ν =>
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ => ?_
    have hae : ∀ᵐ x ∂ρ, Tendsto (fun ν => Real.exp (f (Φ ν) x)) (𝓝 ν)
        (𝓝 (Real.exp (f (Φ ν) x))) := by
      filter_upwards [hc _ (hac ν)] with x hx
      exact (Real.continuous_exp.tendsto _).comp ((hx.tendsto.comp hΦ.continuousAt).div_const η)
    have hZt : Tendsto (fun ν => Z (Φ ν)) (𝓝 ν) (𝓝 (Z (Φ ν))) :=
      tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp K)
        (.of_forall fun ν => (hfm _).exp.aestronglyMeasurable)
        (.of_forall fun ν => .of_forall fun x => by
          rw [Real.norm_eq_abs, Real.abs_exp]
          exact hup _ x) (integrable_const _) hae
    simp only [hS]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.exp K / Real.exp (-K) / (1 - c) * ‖φ‖)
      (.of_forall fun ν => ((hdm _).mul φ.continuous.measurable).aestronglyMeasurable)
      (.of_forall fun ν => .of_forall fun x => ?_) (integrable_const _) ?_
    · rw [norm_mul, Real.norm_of_nonneg (hd₀ _ x)]
      refine mul_le_mul ?_ (φ.norm_coe_le_norm x) (norm_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_right ((sub_le_self _ hc₀.le).trans (hgle _ x)) h1c.le
    · filter_upwards [hae] with x hx
      exact (((hx.div hZt (hZ _).ne').sub_const c).div_const _).mul_const _
  obtain ⟨ν, hν⟩ := exists_fixedPoint_probabilityMeasure hcont
  refine ⟨Φ ν, (isEntropicEquilibrium_iff hη (hm _) ⟨C, hC _⟩).mpr ?_⟩
  have hν' : (ν : Measure X) = ρ.withDensity fun x => ENNReal.ofReal (d (Φ ν) x) :=
    congrArg ProbabilityMeasure.toMeasure hν.symm
  change ENNReal.ofReal c • ρ + ENNReal.ofReal (1 - c) • (ν : Measure X) =
    ρ.withDensity fun x => ENNReal.ofReal (g (Φ ν) x)
  rw [hν', ← withDensity_const, ← withDensity_smul _ (hdm _).ennreal_ofReal,
    ← withDensity_add_left measurable_const]
  congr 1 with x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d]
  rw [← ENNReal.ofReal_mul h1c.le, ← ENNReal.ofReal_add hc₀.le
    (mul_nonneg h1c.le (hd₀ _ x)), mul_div_cancel₀ _ h1c.ne', add_sub_cancel]

end Existence

end ContinuumPopulationGame

end

end GameTheoryLib
