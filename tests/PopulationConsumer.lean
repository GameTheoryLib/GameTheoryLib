import GameTheoryLib.Population
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Convexity GameTheoryLib GameTheoryLib.PopulationGame Filter
open scoped Topology

variable {A : Type*} {x p : StdSimplex ℝ A}

section Entropic

open MeasureTheory

-- If payoffs ignore the state, then the Gibbs measure is an equilibrium, also if they jump.
example {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ] {f : X → ℝ}
    (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C) {μ : ProbabilityMeasure X}
    (hμ : (μ : Measure X) = ρ.tilted fun x => f x / 2) :
    (ContinuumPopulationGame.mk fun _ => f).IsEntropicEquilibrium ρ 2 μ :=
  (ContinuumPopulationGame.isEntropicEquilibrium_iff two_pos hf hb).mpr hμ

-- Members of a population who want to be far from the mean action have an equilibrium.
example {ρ : Measure (Set.Icc (0 : ℝ) 1)} [IsProbabilityMeasure ρ] :
    ∃ μ, (ContinuumPopulationGame.mk fun μ (x : Set.Icc (0 : ℝ) 1) => |(x : ℝ) - ∫ y, (y : ℝ)
      ∂(μ : Measure (Set.Icc (0 : ℝ) 1))|).IsEntropicEquilibrium ρ 1 μ := by
  have hmem (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
      ∫ y, (y : ℝ) ∂(μ : Measure (Set.Icc (0 : ℝ) 1)) ∈ Set.Icc (0 : ℝ) 1 := by
    have hint : Integrable (fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ)) (μ : Measure _) :=
      .of_bound (C := 1) (by fun_prop) (.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg y.2.1]; exact y.2.2)
    refine ⟨integral_nonneg fun y => y.2.1, ?_⟩
    simpa using integral_mono hint (integrable_const 1) fun y => y.2.2
  refine ContinuumPopulationGame.exists_isEntropicEquilibrium one_pos
    (fun μ => by fun_prop) ⟨1, fun μ x => ?_⟩ fun μ _ => .of_forall fun x => ?_
  · rw [abs_abs, abs_le]
    constructor <;> linarith [x.2.1, x.2.2, (hmem μ).1, (hmem μ).2]
  · exact (continuous_const.sub (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact
        ⟨fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ), continuous_subtype_val⟩))).abs.continuousAt

end Entropic

section Equilibrium

-- If all actions always earn the same, then every state is a Nash equilibrium.
example (c : StdSimplex ℝ A → ℝ) : IsNashEquilibrium ⟨fun x _ => c x⟩ x :=
  isNashEquilibrium_iff_forall_mem_support.mpr fun _ _ _ => le_rfl

-- In random matching, a Nash equilibrium of the population gives one in mixed strategies.
example {u : A → A → ℝ} (h : (matching u).IsNashEquilibrium x) :
    ∃ μ, (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.mixedExtension.IsNashEquilibrium μ :=
  ⟨_, isNashEquilibrium_matching_iff.mp h⟩

-- Every symmetric game with two players and finitely many actions has a symmetric equilibrium in mixed
-- strategies.
example [Finite A] [Nonempty A] (u : A → A → ℝ) : ∃ x : MixedStrategy A,
    (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.mixedExtension.IsNashEquilibrium
      (fun | .row => x | .col => x) := by
  obtain ⟨x, hx⟩ := (matching u).exists_isNashEquilibrium (continuous_payoff_matching u)
  exact ⟨x, isNashEquilibrium_matching_iff.mp hx⟩

end Equilibrium

section RankReward

open MeasureTheory

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] {ρ : Measure X} [IsProbabilityMeasure ρ]
  {c : ι → X → ℝ} {v α : ι → ℝ}

-- A distribution is an equilibrium if and only if it is a Gibbs measure for some thresholds.
example (hc : ∀ i, Measurable (c i)) (hρ : ∀ i t, ρ {x | c i x = t} = 0)
    (hα : ∀ i, α i ∈ Set.Ioo 0 1) (μ : ProbabilityMeasure X) :
    (ContinuumPopulationGame.rankReward c v α).IsEntropicEquilibrium ρ 1 μ ↔
      ∃ q, (∀ i, (μ : Measure X).real {x | c i x ≤ q i} = α i) ∧ (μ : Measure X) =
        ρ.tilted fun x => ContinuumPopulationGame.thresholdReward c v q x / 1 :=
  ⟨ContinuumPopulationGame.IsEntropicEquilibrium.exists_threshold one_pos hc hρ hα, fun ⟨_, hq, hμ⟩ =>
    ContinuumPopulationGame.isEntropicEquilibrium_rankReward one_pos hc hρ hμ hq⟩

end RankReward

section Stability

variable {u : A → A → ℝ}

-- A state that is the only best reply to itself is evolutionarily stable in random matching.
example [Finite A]
    (h : ∀ y, y ≠ x → (matching u).groupPayoff y x < (matching u).groupPayoff x x) :
    (matching u).IsEvolutionarilyStable x := by
  refine isEvolutionarilyStable_matching_iff.mpr (resistsMutants_matching_iff.mpr
    ⟨fun y => ?_, fun y hy heq => absurd heq (h y hy).ne⟩)
  by_cases hy : y = x
  · rw [hy]
  · exact (h y hy).le

-- A strictly contractive game has at most one Nash equilibrium.
example {G : PopulationGame A} (h : G.IsStrictlyContractive) (hx : G.IsNashEquilibrium x)
    (hp : G.IsNashEquilibrium p) : p = x :=
  (h.isGloballyEvolutionarilyStable hx).eq_of_isNashEquilibrium hp

-- A symmetric zero-sum game has a symmetric equilibrium in mixed strategies.
example [Fintype A] [Nonempty A] (hu : ∀ a b, u a b = -u b a) :
    ∃ x, (matching u).IsNashEquilibrium x := by
  have h (x y : StdSimplex ℝ A) :
      (matching u).groupPayoff x y = -(matching u).groupPayoff y x := by
    simp only [groupPayoff_eq_sum, matching, MathlibExtras.iConvexComb_eq_univ_sum,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hu b a]
    ring
  refine IsContractive.exists_isNashEquilibrium (fun x y => ?_) (continuous_payoff_matching u)
  linarith [h x x, h y y, h x y]

end Stability

section Replicator

variable [Fintype A] {G : PopulationGame A} {K : ℝ}

-- A path that starts at a Nash equilibrium stays there.
example (hK : G.IsLipschitz K) (hp : G.IsNashEquilibrium p) {x : ℝ → StdSimplex ℝ A}
    (hx : G.IsReplicatorSolution x) (h₀ : x 0 = p) {t : ℝ} (ht : 0 ≤ t) : x t = p :=
  hx.eqOn hK hp.isReplicatorSolution h₀ ht

-- In random matching, let a stable state use every action. A path leads there from every state that
-- uses every action.
example {u : A → A → ℝ} (hK : ∀ a b, |u a b| ≤ K) (h : (matching u).ResistsMutants p)
    (hp : ∀ a, 0 < p.weights a) (y : StdSimplex ℝ A) (hy : ∀ a, 0 < y.weights a) :
    ∃ x, (matching u).IsReplicatorSolution x ∧ x 0 = y ∧ Tendsto x atTop (𝓝 p) := by
  obtain ⟨x, hx, rfl⟩ := (isLipschitz_matching hK).exists_isReplicatorSolution y
  exact ⟨x, hx, rfl, (h.isGloballyEvolutionarilyStable hp).tendsto (continuous_payoff_matching u)
    hx fun a _ => hy a⟩

-- A strictly dominated action becomes rare.
example (hG : ∀ a, Continuous fun x => G.payoff x a) {x : ℝ → StdSimplex ℝ A}
    (hx : G.IsReplicatorSolution x) {a b : A} (hab : ∀ y, G.payoff y a < G.payoff y b)
    (hb : 0 < (x 0).weights b) : ∀ᶠ t in atTop, (x t).weights a < 1 / 100 := by
  refine (hx.tendsto_weights_zero (q := .single b) hG (fun c hc => ?_)
    fun y => ?_).eventually_lt_const
    (by norm_num)
  · by_cases hcb : b = c
    · exact hcb ▸ hb
    · simp [hcb] at hc
  · rw [groupPayoff_single]
    exact hab y

-- If `a` is the only best reply to itself, then paths that start close to it converge to it.
example (hK : G.IsLipschitz K) {a : A}
    (h : ∀ b, b ≠ a → G.payoff (.single a) b < G.payoff (.single a) a) :
    ∀ᶠ y in 𝓝 (.single a), ∀ x, G.IsReplicatorSolution x → x 0 = y →
      Tendsto x atTop (𝓝 (.single a)) :=
  (isEvolutionarilyStable_single hK.continuous_payoff h).eventually_tendsto hK.continuous_payoff

end Replicator
