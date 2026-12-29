import GameTheoryLib.Dynamic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

open GameTheoryLib DynamicGame Invariance

section Differential

open DifferentialGame Matrix Set

variable {X U W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (G : DifferentialGame X (U × W) ℝ) {V V' : ℝ × X → ℝ} {p p' : ℝ → X → U} {q q' : ℝ → X → W}

-- Two solutions of the equation of Isaacs agree where the rules of one can meet those of the other.
example (h : G.SolvesIsaacs V p q) (h' : G.SolvesIsaacs V' p' q') {s : ℝ}
    (hs : s ∈ Icc 0 G.horizon) {x : ℝ → X} (hx : G.IsPlay s x fun t => (p t (x t), q' t (x t))) :
    V' (s, x s) ≤ V (s, x s) :=
  (h'.le_cost hs hx).trans (h.cost_le hs hx)

-- The value of a linear-quadratic game at the origin is zero.
example {n m k : Type*} [Fintype n] [Fintype m] [Fintype k] [DecidableEq m]
    (G : ZeroSumDifferentialLQGame n m k) {γ : ℝ} {P : ℝ → Matrix n n ℝ} (h : G.IsRiccatiSolution γ P)
    (hγ : γ ≠ 0) (hR : ∀ t ∈ Ioo 0 G.horizon, (G.R t).PosDef) (hT : 0 ≤ G.horizon)
    {x : ℝ → n → ℝ} (hx₀ : x 0 = 0) (hx : (G.toDifferentialGame γ).IsPlay 0 x fun t =>
      (G.controller P t (x t), G.disturbance γ P t (x t))) :
    (G.toDifferentialGame γ).cost 0 x
      (fun t => (G.controller P t (x t), G.disturbance γ P t (x t))) = 0 := by
  rw [(h.solvesIsaacs hγ hR).cost_eq ⟨le_rfl, hT⟩ hx]
  simp [ZeroSumDifferentialLQGame.quadraticValue, hx₀]

-- From the origin, a disturbance without energy leaves no output.
example {n m k : Type*} [Fintype n] [Fintype m] [Fintype k] [DecidableEq m]
    (G : ZeroSumDifferentialLQGame n m k) {γ : ℝ} {P : ℝ → Matrix n n ℝ} (h : G.IsRiccatiSolution γ P)
    (hγ : γ ≠ 0) (hR : ∀ t ∈ Ioo 0 G.horizon, (G.R t).PosDef) (hT : 0 ≤ G.horizon)
    {x : ℝ → n → ℝ} (hx₀ : x 0 = 0)
    (hx : (G.toDifferentialGame γ).IsPlay 0 x fun t => (G.controller P t (x t), 0)) :
    (∫ t in (0)..G.horizon, (x t ⬝ᵥ G.Q t *ᵥ x t +
      G.controller P t (x t) ⬝ᵥ G.R t *ᵥ G.controller P t (x t))) +
        x G.horizon ⬝ᵥ G.finalQ *ᵥ x G.horizon ≤ 0 := by
  simpa using h.hinf_bound hγ hR hT hx hx₀ (by simp)

-- Two players share the work of moving a point to the origin. Both push with strength
-- `x / (4 - 3 * t)`, and each one's cost from time `t` is `x ^ 2 / (4 - 3 * t)`.
noncomputable def sharedPush : DifferentialGame ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) where
  horizon := 1
  dynamics _ _ a := a 0 + a 1
  runningCost _ _ a i := a i ^ 2
  terminalCost x _ := x ^ 2

example : sharedPush.IsFeedbackNash (A := fun _ => ℝ) fun t x _ => -(x / (4 - 3 * t)) := by
  have hne {t : ℝ} (ht : t ≤ 1) : 4 - 3 * t ≠ 0 := by linarith
  have hV {t : ℝ} (ht : t < 1) (x v : ℝ) :
      DifferentiableAt ℝ (fun z : ℝ × ℝ => z.2 ^ 2 / (4 - 3 * z.1)) (t, x) ∧
        fderiv ℝ (fun z : ℝ × ℝ => z.2 ^ 2 / (4 - 3 * z.1)) (t, x) (1, v) =
          3 * x ^ 2 / (4 - 3 * t) ^ 2 + 2 * x * v / (4 - 3 * t) := by
    have h₁ : HasFDerivAt (fun z : ℝ × ℝ => z.2 ^ 2)
        ((2 * x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x) := by
      refine (hasFDerivAt_snd.pow 2).congr_fderiv ?_
      ext <;> simp
    have h₂ : HasFDerivAt (fun z : ℝ × ℝ => (4 - 3 * z.1)⁻¹)
        ((3 / (4 - 3 * t) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, x) := by
      have h : HasDerivAt (fun r : ℝ => (4 - 3 * r)⁻¹) (3 / (4 - 3 * t) ^ 2) t := by
        simpa using (((hasDerivAt_id t).const_mul 3).const_sub 4).fun_inv (hne ht.le)
      exact h.comp_hasFDerivAt (t, x) (f := Prod.fst) hasFDerivAt_fst
    have h := h₁.fun_mul h₂
    simp only [← div_eq_mul_inv] at h
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.fderiv]
    have := hne ht.le
    simp
    field_simp
  -- The cost rate is a square plus a multiple of the other player's distance from the rule.
  have hrate (i : Fin 2) {t : ℝ} (ht : t < 1) (x : ℝ) (a : Fin 2 → ℝ) :
      (sharedPush.playerGame i).costRate (fun z => z.2 ^ 2 / (4 - 3 * z.1)) t x a =
        a i ^ 2 + (3 * x ^ 2 / (4 - 3 * t) ^ 2 + 2 * x * (a 0 + a 1) / (4 - 3 * t)) := by
    rw [costRate, (hV ht x _).2]
    rfl
  refine isFeedbackNash_of_stageNash (V := fun _ z => z.2 ^ 2 / (4 - 3 * z.1))
    (fun i => ⟨?_, fun t ht x => (hV ht.2 x 0).1⟩) (fun i y => ?_) (fun i t ht y => ?_)
    fun t ht y i (d : ℝ) => ?_
  · exact ContinuousOn.div (f := fun z : ℝ × ℝ => z.2 ^ 2) (g := fun z => 4 - 3 * z.1)
      (by fun_prop) (by fun_prop) fun z hz => hne hz.1.2
  · norm_num [sharedPush]
  · have := hne (show t < 1 from ht.2).le
    rw [hrate i ht.2]
    field_simp
    ring
  · change (sharedPush.playerGame i).costRate (fun z => z.2 ^ 2 / (4 - 3 * z.1)) t y
      (fun _ => -(y / (4 - 3 * t))) ≤ (sharedPush.playerGame i).costRate (fun z => z.2 ^ 2 / (4 - 3 * z.1)) t y
      (Function.update (fun _ => -(y / (4 - 3 * t))) i d)
    rw [hrate i ht.2, hrate i ht.2]
    have := hne (show t < 1 from ht.2).le
    have key : 0 ≤ (d + y / (4 - 3 * t)) ^ 2 := sq_nonneg _
    rw [← sub_nonneg]
    convert key using 1
    fin_cases i <;> simp <;> field_simp <;> ring

end Differential

section StochasticDifferential

open MeasureTheory StochasticDifferentialGame

variable {X U W ι Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
  [MeasurableSpace Ω] {P : Measure Ω} (G : StochasticDifferentialGame X (U × W) ℝ ι)
  {V : ℝ × X → ℝ} {p : ℝ → X → U} {q : ℝ → X → W}

-- From the same random start, a disturbance that deviates does not raise the mean cost.
example (h : G.SolvesIsaacs V p q) (hT : 0 ≤ G.horizon) {x y : ℝ → Ω → X} {w : ℝ → Ω → W}
    (hxy : x 0 = y 0) (hx : G.IsPlay P V 0 x fun t ω => (p t (x t ω), w t ω))
    (hy : G.IsPlay P V 0 y fun t ω => (p t (y t ω), q t (y t ω))) :
    G.expectedCost P 0 x (fun t ω => (p t (x t ω), w t ω)) ≤
      G.expectedCost P 0 y fun t ω => (p t (y t ω), q t (y t ω)) := by
  have h₀ : (0 : ℝ) ∈ Set.Icc 0 G.horizon := ⟨le_rfl, hT⟩
  rw [h.expectedCost_eq h₀ hy, ← hxy]
  exact h.expectedCost_le h₀ hx

-- A controller who deviates does not lower the mean cost.
example (h : G.SolvesIsaacs V p q) (hT : 0 ≤ G.horizon) {x y : ℝ → Ω → X} {u : ℝ → Ω → U}
    (hxy : x 0 = y 0) (hx : G.IsPlay P V 0 x fun t ω => (u t ω, q t (x t ω)))
    (hy : G.IsPlay P V 0 y fun t ω => (p t (y t ω), q t (y t ω))) :
    G.expectedCost P 0 y (fun t ω => (p t (y t ω), q t (y t ω))) ≤
      G.expectedCost P 0 x fun t ω => (u t ω, q t (x t ω)) := by
  have h₀ : (0 : ℝ) ∈ Set.Icc 0 G.horizon := ⟨le_rfl, hT⟩
  rw [h.expectedCost_eq h₀ hy, ← hxy]
  exact h.le_expectedCost h₀ hx

-- A solution is continuous until the end, so it cannot jump to the terminal cost.
example (h : G.SolvesIsaacs V p q) (y : X) :
    ContinuousOn (fun t => V (t, y)) (Set.Icc 0 G.horizon) :=
  h.continuousOn.comp (by fun_prop) fun _ ht => ⟨ht, Set.mem_univ _⟩

-- With many players, a player who deviates pays at least the mean cost of their rule.
example {N : Type*} [DecidableEq N] {A : N → Type*}
    (G : StochasticDifferentialGame X (∀ i, A i) (N → ℝ) ι) {V : N → ℝ × X → ℝ}
    {p : ℝ → X → ∀ i, A i} {i : N} (hT : ∀ y, V i (G.horizon, y) = G.terminalCost y i)
    (h₀ : ∀ t ∈ Set.Ioo 0 G.horizon, ∀ y, (G.playerGame i).costRate (V i) t y (p t y) = 0)
    (hp : ∀ t ∈ Set.Ioo 0 G.horizon, ∀ y, (G.stageGame V t y).IsNashEquilibrium (p t y))
    (hG : 0 ≤ G.horizon) {x y : ℝ → Ω → X} (hxy : x 0 = y 0) {d : ℝ → Ω → A i}
    (hx : (G.playerGame i).IsPlay P (V i) 0 x
      fun t ω => Function.update (p t (x t ω)) i (d t ω))
    (hy : (G.playerGame i).IsPlay P (V i) 0 y fun t ω => p t (y t ω)) :
    (G.playerGame i).expectedCost P 0 y (fun t ω => p t (y t ω)) ≤
      (G.playerGame i).expectedCost P 0 x
        fun t ω => Function.update (p t (x t ω)) i (d t ω) := by
  have hs : (0 : ℝ) ∈ Set.Icc 0 G.horizon := ⟨le_rfl, hG⟩
  rw [expectedCost_eq_of_costRate_eq_zero hT h₀ hs hy, ← hxy]
  exact le_expectedCost_of_stageNash hT h₀ hp hs hx

-- Without control, the noisy path is a play for the square of the state.
example {B : NNReal → Ω → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (B · ω)) (hmeas : ∀ t, Measurable (B t)) (σ x₀ : ℝ) :
    let G : StochasticDifferentialGame ℝ Unit ℝ Unit :=
      ⟨⟨1, fun _ _ _ => 0, fun _ _ _ => 0, fun x => x ^ 2⟩, fun _ _ _ _ => σ⟩
    G.IsPlay P (fun z => z.2 ^ 2) 0 (fun t ω => x₀ + 0 * t + σ * B t.toNNReal ω) fun _ _ => () := by
  have h₁ (z : ℝ × ℝ) : HasFDerivAt (fun z : ℝ × ℝ => z.2 ^ 2)
      ((2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    refine (hasFDerivAt_snd.pow 2).congr_fderiv ?_
    ext <;> simp
  refine isPlay_brownian (C := 2) (k := 1) hB hcont hmeas (by fun_prop) (fun z => ?_) (fun z => ?_)
    zero_le_one (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (cost := fun _ => 0)
    (fun _ _ => rfl) continuous_const (fun z => ?_) x₀
  · have hz : |z.2| ≤ ‖z‖ := norm_snd_le z
    rw [(h₁ z).fderiv, norm_smul, norm_mul, pow_one]
    have := (ContinuousLinearMap.snd ℝ ℝ ℝ).opNorm_le_bound zero_le_one
      fun z => by simpa using norm_snd_le z
    calc ‖(2 : ℝ)‖ * ‖z.2‖ * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ ‖(2 : ℝ)‖ * ‖z.2‖ * 1 := by gcongr
      _ ≤ 2 * (1 + ‖z‖) := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
        linarith
  · have h₂ : (fun w : ℝ × ℝ => fderiv ℝ (fun z : ℝ × ℝ => z.2 ^ 2) w (0, 1)) =
        fun w => 2 * w.2 := by
      funext w
      simp [(h₁ w).fderiv]
    have h₃ : HasFDerivAt (fun w : ℝ × ℝ => 2 * w.2) ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      hasFDerivAt_snd.const_mul 2
    rw [h₂, h₃.fderiv]
    simp
  · simp
    positivity

end StochasticDifferential

section StochasticIntegral

open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {P : Measure Ω} {T : ℝ}
  (I : StochasticIntegral P T ι) {z θ : ℝ → Ω → ι → ℝ}

-- Two changes of drift are one change of drift.
example (hz : z ∈ I.integrands) (hθ : θ ∈ I.integrands) :
    ∫ ω, (I.shift θ hθ).density z ω ∂I.law θ = ∫ ω, I.density (z + θ) ω ∂P :=
  ((I.shift θ hθ).integral_exp z hz).trans (I.integral_exp _ (I.integrands.add_mem hz hθ)).symm

-- The mean of a sum of integrals is zero.
example (hz : z ∈ I.integrands) (hθ : θ ∈ I.integrands) : ∫ ω, I.integral (z - θ) ω ∂P = 0 :=
  I.integral_eq_zero (I.integrands.sub_mem hz hθ)

-- If the drift is orthogonal to the integrand, it does not change the mean of the integral.
example (hz : z ∈ I.integrands) (hθ : θ ∈ I.integrands)
    (h : ∀ t ω, dotProduct (z t ω) (θ t ω) = 0) : ∫ ω, I.integral z ω ∂I.law θ = 0 := by
  simp [(I.integral_law hz hθ).2, StochasticIntegral.bracket, h]

end StochasticIntegral

section ContinuousBlotto

open BlottoDiffusion

-- A player who gets the same payoff for every result has the same value at all times.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {T t : ℝ} (ht : t < T) (c : ℝ)
    (y : ι → ℝ) : gradient (winValue T fun _ => c) t y = 0 := by
  funext i
  simp [gradient_winValue ht]

-- For different budgets, the rules are still a saddle point of the static games, also at time zero.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {T α β : ℝ} (hT : 0 < T) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ψ : Finset ι → ℝ) (x : (ι → ℝ) × (ι → ℝ)) :
    ((BlottoDiffusion.game T α β (winPayoff ψ)).isaacsGame (value (winValue T ψ)) 0 x).IsSaddlePoint
      (rule hβ (winValue T ψ) 0 x) (rule hα (winValue T ψ) 0 x) :=
  isSaddlePoint hα hβ (differentiableAt_winValue hT ψ _)

open MeasureTheory in
-- The mean payoff under the rules is the explicit value.
example {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω} {T α : ℝ}
    (hT : 0 ≤ T) (hα : 0 ≤ α) (ψ : Finset ι → ℝ) {x : ℝ → Ω → (ι → ℝ) × (ι → ℝ)}
    (hx : (BlottoDiffusion.game T α α (winPayoff ψ)).IsPlay P (value (winValue T ψ)) 0 x fun t ω =>
      (rule hα (winValue T ψ) t (x t ω), rule hα (winValue T ψ) t (x t ω))) :
    (BlottoDiffusion.game T α α (winPayoff ψ)).expectedCost P 0 x (fun t ω =>
      (rule hα (winValue T ψ) t (x t ω), rule hα (winValue T ψ) t (x t ω))) =
        ∫ ω, winValue T ψ (0, (x 0 ω).1 - (x 0 ω).2) ∂P :=
  expectedCost_eq hα (solvesHeat_winValue T ψ) (winValue_self T ψ) ⟨le_rfl, hT⟩ hx

open Filter Topology in
-- A player who leads everywhere close to the end gets the payoff for all battlefields.
example {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ℝ) (ψ : Finset ι → ℝ) :
    Tendsto (fun t => winValue T ψ (t, fun _ => 1)) (𝓝[<] T) (𝓝 (ψ Finset.univ)) := by
  simpa [winPayoff] using tendsto_winValue T ψ (y := fun _ => 1) fun _ => one_ne_zero

open MeasureTheory in
-- With a larger budget, the maximizer gets at least the start value of the backward equation.
example {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] {α β y₀ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (G : ControlledLawGame Ω (MathlibExtras.budgetSet ι β) (MathlibExtras.budgetSet ι α))
    (hG : ∀ t ω b a, G.runningCost t ω b a = 0) (hT : 0 ≤ G.horizon) (Z : ℝ → Ω → ι → ℝ)
    (b : ℝ → Ω → MathlibExtras.budgetSet ι β)
    (h : G.SolvesBackward (fun t ω b a => ((a : ι → ℝ) - (b : ι → ℝ)) ⬝ᵥ Z t ω)
      (fun t ω => (α - β) * max 0 (⨆ i, Z t ω i)) y₀ b
      fun t ω => ⟨MathlibExtras.focus α (Z t ω), MathlibExtras.focus_mem_budgetSet hα _⟩) :
    y₀ ≤ G.expectedCost b
      fun t ω => ⟨MathlibExtras.focus α (Z t ω), MathlibExtras.focus_mem_budgetSet hα _⟩ :=
  h.le_expectedCost hT fun t _ ω =>
    have hs := G.isSaddlePoint_blotto hG Z hα hβ t ω
    hs.2.symm.trans_le (hs.1 (b t ω) ⟨_, MathlibExtras.focus_mem_budgetSet hα _⟩)

open MeasureTheory in
-- With equal budgets, the start value of a martingale is the value of the game.
example {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] {α y₀ : ℝ} (hα : 0 ≤ α)
    (G : ControlledLawGame Ω (MathlibExtras.budgetSet ι α) (MathlibExtras.budgetSet ι α))
    (hG : ∀ t ω b a, G.runningCost t ω b a = 0) (hT : 0 ≤ G.horizon) (Z : ℝ → Ω → ι → ℝ)
    (h : ∀ b a, G.SolvesBackward (fun t ω b a => ((a : ι → ℝ) - (b : ι → ℝ)) ⬝ᵥ Z t ω)
      (fun _ _ => 0) y₀ b a) (b a : ℝ → Ω → MathlibExtras.budgetSet ι α) :
    G.expectedCost (fun t ω => ⟨_, MathlibExtras.focus_mem_budgetSet hα (Z t ω)⟩) a ≤ y₀ ∧
      y₀ ≤ G.expectedCost b fun t ω => ⟨_, MathlibExtras.focus_mem_budgetSet hα (Z t ω)⟩ :=
  ControlledLawGame.saddle_of_solvesBackward hT
    (fun t _ ω => (G.isSaddlePoint_blotto hG Z hα hα t ω).1)
    (fun t _ ω => (G.isSaddlePoint_blotto hG Z hα hα t ω).2.trans (by simp)) (h _ a) (h b _)

end ContinuousBlotto

section Contracts

open Contract MeasureTheory

-- A sure payment is its own certainty equivalent.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (γ y : ℝ) :
    exponentialUtility P γ (fun _ => y) = -Real.exp (-γ * y) :=
  SolvesExponentialBackward.exponentialUtility_eq (D := 0)
    ⟨integrable_const _, fun _ => 0, by simp, by simp⟩ (by simp)

-- An agent whose contract does not react to the resources gains nothing from any effort.
example {ι : Type*} [Fintype ι] {γ α : ℝ} {a : ι → ℝ} (ha : a ∈ MathlibExtras.budgetSet ι α)
    (b : ι → ℝ) : agentRate γ α 0 a b ≤ α := by
  refine (agentRate_le_focus ha 0 b).trans ?_
  rw [agentRate_focus]
  rcases isEmpty_or_nonempty ι <;> simp

-- A sure loss lowers the utility.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {γ y d : ℝ}
    (hγ : 0 ≤ γ) (hd : d ≤ 0) : exponentialUtility P γ (fun _ => y + d) ≤ -Real.exp (-γ * y) :=
  SolvesExponentialBackward.exponentialUtility_le (D := fun _ => d)
    ⟨integrable_const _, fun _ => 0, by simp, by simp⟩ hγ (.of_forall fun _ => hd)

-- A lower bound for the rate of the principal, against every hacker with the budget `β`.
example {ι : Type*} [Fintype ι] {α β γ : ℝ} (c : ℝ → ℝ) (p z : ι → ℝ) {b : ι → ℝ}
    (hb : b ∈ MathlibExtras.budgetSet ι β) :
    MathlibExtras.focus α (z - 1) ⬝ᵥ (p - 1) + α - β * max 0 (⨆ i, (p i - z i)) -
      γ / 2 * (z ⬝ᵥ z) - c α ≤ principalRate γ c p α z b :=
  (principalRate_focus c p z).symm.trans_le (principalRate_focus_le c p z hb)

-- If the contract of the agent ignores the resources, then the agent keeps the budget, and no use of
-- the budget is worth more than the start of the backward equation.
example {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {γ β y₁ y₂ : ℝ}
    (G : ControlledLawGame Ω (MathlibExtras.budgetSet ι β) (ι → ℝ)) (hT : 0 ≤ G.horizon)
    (hG : ∀ t ω b a, G.runningCost t ω b a = 0) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) {α : ℝ → Ω → ℝ}
    {ξ : Ω → ℝ} {z' : ℝ → Ω → ι → ℝ} {a : ℝ → Ω → ι → ℝ}
    (ha : ∀ t ω, a t ω ∈ MathlibExtras.budgetSet ι (α t ω))
    (hagent : ∀ (q : ℝ → Ω → MathlibExtras.budgetSet ι β) (a' : ℝ → Ω → ι → ℝ), SolvesExponentialBackward (G.law q a') γ y₁ (reward G.horizon α ξ a')
      fun ω => ∫ t in 0..G.horizon, (agentRate γ (α t ω) (0 : ι → ℝ) (a' t ω) (q t ω) -
        agentRate γ (α t ω) (0 : ι → ℝ) (MathlibExtras.focus (α t ω) (0 - 1)) (q t ω)))
    (hhacker : ∀ (q : ℝ → Ω → MathlibExtras.budgetSet ι β) p b', G.SolvesBackward (fun t ω b a => (a - (b : ι → ℝ)) ⬝ᵥ z' t ω)
      (fun t ω => (p t ω - (q t ω : ι → ℝ)) ⬝ᵥ z' t ω) y₂ b' p) :
    ∃ q, exponentialUtility (G.law q a) γ (reward G.horizon α ξ a) ≤ -Real.exp (-γ * y₁) :=
  ⟨fun t ω => ⟨_, MathlibExtras.focus_mem_budgetSet hβ (z' t ω)⟩,
    (agent_hacker_equilibrium G hT hG hγ hβ (z := 0) (b := fun _ _ => ⟨0,
      MathlibExtras.zero_mem_budgetSet hβ⟩) ha rfl rfl (fun a' _ => hagent _ a')
        fun b' _ => hhacker _ _ b').1.trans_eq
      (agent_hacker_values G hT hG (z := 0) (hagent _ _) (hhacker _ _ _)).1⟩

end Contracts

section Drift

open ControlledLawGame MathlibExtras MeasureTheory

-- If nothing is paid during the game and the terminal cost is a stochastic integral with a drift that
-- the players cannot change, then all admissible actions have the mean cost zero.
example {Ω U W ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {T : ℝ}
    (I : StochasticIntegral P T ι) {z : ℝ → Ω → ι → ℝ} (hz : z ∈ I.integrands)
    (u : ℝ → Ω → U) (w : ℝ → Ω → W) :
    (driftGame I (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (I.integral z)).expectedCost u w = 0 := by
  have h : BackwardEquation I (I.integral z) (fun _ _ => 0) 0 z :=
    ⟨hz, by simp, by simp, ⟨0, by simp⟩, by simp⟩
  have h' := solvesBackward_driftGame (b := fun _ _ (_ : U) (_ : W) => 0) (f := fun _ _ _ _ => 0)
    (u := u) (w := w) h ⟨I.integrands.zero_mem, by simp, by simp⟩
  simpa [staticGame, driftGame] using h'.expectedCost_eq

-- The value of the static games may depend on time.
example {Ω U W ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {T : ℝ}
    (I : StochasticIntegral P T ι) {b : ℝ → Ω → U → W → ι → ℝ} {f : ℝ → Ω → U → W → ℝ} {g : Ω → ℝ}
    {H : ℝ → ℝ} {y₀ : ℝ} {z : ℝ → Ω → ι → ℝ} (h : BackwardEquation I g (fun t _ => H t) y₀ z)
    {p : ℝ → Ω → U} {q : ℝ → Ω → W}
    (hsaddle : ∀ t ω, ((driftGame I b f g).staticGame
      (fun t ω u w => dotProduct (z t ω) (b t ω u w)) t ω).IsSaddlePoint (p t ω) (q t ω))
    (hH : ∀ t ω, f t ω (p t ω) (q t ω) + dotProduct (z t ω) (b t ω (p t ω) (q t ω)) = H t)
    (hpq : IsAdmissible I b f p q) {w : ℝ → Ω → W} (hpw : IsAdmissible I b f p w) :
    (driftGame I b f g).expectedCost p w ≤ (driftGame I b f g).expectedCost p q :=
  (saddle_of_backwardEquation h (fun t _ => hsaddle t) (fun t _ => hH t) hpw hpq).1.trans_eq
    (expectedCost_eq_of_backwardEquation h (fun t _ => hH t) hpq).symm

-- A reward that is a sure amount plus a stochastic integral, with the premium for its risk. Without
-- a drift, it is worth the sure amount for the exponential utility.
example {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {T γ y : ℝ}
    (I : StochasticIntegral P T ι) {z : ℝ → Ω → ι → ℝ} (hγ : 0 ≤ γ) (hz : z ∈ I.integrands) :
    Contract.SolvesExponentialBackward (I.law 0) γ y
      (fun ω => y + (I.integral z ω + γ / 2 * StochasticIntegral.bracket T z z ω)) 0 :=
  Contract.solvesExponentialBackward_of_integral I (C := 0) hγ hz I.integrands.zero_mem
    aemeasurable_const (by simp) (by simp [StochasticIntegral.bracket])

-- If the value function does not depend on time or state, the formula of Itô has no noise.
example {Ω X A ι : Type*} [MeasurableSpace Ω] [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {P : Measure Ω} [IsFiniteMeasure P]
    {G : StochasticDifferentialGame X A ℝ ι} (hf : G.runningCost = 0) (hg : G.terminalCost = 0)
    (I : StochasticIntegral P G.horizon ι) (x : ℝ → Ω → X) (a : ℝ → Ω → A)
    (hI : I.integral 0 =ᵐ[P] 0) : G.IsPlay P (fun _ => 1) 0 x a := by
  have hG (t : ℝ) (x : X) (a : A) : G.generator (fun _ => 1) t x a = 0 := by
    simp [StochasticDifferentialGame.generator, iteratedDeriv_const]
  exact StochasticDifferentialGame.isPlay_of_ito I I.integrands.zero_mem (by simp [hf])
    (by simp [hf]) (by simp [hg]) (by simp [hG]) (by simp [hG]) (by simp)
    (hI.mono fun ω h => by simp [hG, h])

end Drift

section FutureSelves

open Convexity FutureSelvesGame

variable {X A : Type*} [Finite A] [Nonempty A]

-- Under exponential discounting, some policy is best for all selves at once.
example (T : ℕ) (P : ℕ → X → A → StdSimplex ℝ X) (c : ℕ → X → A → ℝ) (g : X → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) : ∃ p, ∀ t q x, (quasiHyperbolic T P c g 1 δ).selfCost t p x ≤
      (quasiHyperbolic T P c g 1 δ).selfCost t q x := by
  obtain ⟨p, hp⟩ := (quasiHyperbolic T P c g 1 δ).exists_isEquilibrium
  exact ⟨p, hp.selfCost_le (isTimeConsistent_quasiHyperbolic_one T P c g δ hδ)⟩

-- A person who acts only once has no conflict with later selves, whatever the discounting.
example (P : ℕ → X → A → StdSimplex ℝ X) (c : ℕ → X → A → ℝ) (g : X → ℝ) (β δ : ℝ) :
    (quasiHyperbolic 1 P c g β δ).IsTimeConsistent :=
  ⟨0, fun t ht => absurd ht (by simp [quasiHyperbolic])⟩

-- With two decision times and no final cost, the selves agree although `β` is not one.
example (P : ℕ → X → A → StdSimplex ℝ X) (c : ℕ → X → A → ℝ) :
    (quasiHyperbolic 2 P c 0 (1 / 2) 1).IsTimeConsistent := by
  refine ⟨fun _ => 1 / 2, fun t ht => ⟨by norm_num, fun s hs hs' x a => ?_, fun x => ?_⟩⟩
  · obtain rfl : t = 0 := by simpa [quasiHyperbolic] using ht
    obtain rfl : s = 1 := by
      have : s < 2 := hs'
      omega
    simp [quasiHyperbolic]
  · simp [quasiHyperbolic]

-- At the end, the last state counts fully.
example (P : ℕ → X → A → StdSimplex ℝ X) (c : ℕ → X → A → ℝ) (g : X → ℝ) (β δ : ℝ) (T : ℕ)
    (p : ℕ → X → A) (x : X) : (quasiHyperbolic T P c g β δ).selfCost T p x = g x := by
  simp [selfCost, costFrom, quasiHyperbolic]

-- Equilibria are Nash equilibria of the game between all selves in all states.
example [DecidableEq X] (G : FutureSelvesGame X A) :
    ∃ p : ℕ × X → A, G.agentGame.IsNashEquilibrium p := by
  obtain ⟨p, hp⟩ := G.exists_isEquilibrium
  exact ⟨_, isEquilibrium_iff_isNashEquilibrium.mp hp⟩

-- Infinitely many actions are possible if every self has a best one.
example {A : Type*} [Nonempty A] {G : FutureSelvesGame X A}
    (h : ∀ t < G.horizon, ∀ p x, ∃ a, ∀ b, G.actionCost t p x a ≤ G.actionCost t p x b) :
    ∃ p, G.IsEquilibrium p :=
  exists_isEquilibrium_of_exists_min h

end FutureSelves

section Trajectories

variable {T : ℕ} {X A C : Type*} (G : DynamicGame T X A C) (x₀ : X)
  (play : JointRule T X A)

example : (G.trajectory x₀ play 0).state = x₀ := by simp

example {t : ℕ} {h₁ h₂ : History X A t}
    (hp : h₁.past = h₂.past) (hx : h₁.state = h₂.state) : h₁ = h₂ := by
  ext1 <;> assumption

example (t : Fin T) :
    let h := G.trajectory x₀ play t.castSucc
    (G.trajectory x₀ play t.succ).state = G.transition t h.state (play t h) := by
  rw [trajectory_succ]

-- A completed history stores the action chosen on the corresponding prefix.
example (t : Fin T) :
    ((G.trajectory x₀ play (Fin.last T)).past t).2 =
      play t (G.trajectory x₀ play t.castSucc) :=
  congrArg Prod.snd (G.trajectory_past x₀ play (Fin.last T) t)

-- Backward evaluation takes the very same step as the forward trajectory.
example [Add C] (t : Fin T) :
    let h := G.trajectory x₀ play t.castSucc
    G.costToGo play t.castSucc h =
      G.stageCost t h.state (play t h) + G.costToGo play t.succ (G.trajectory x₀ play t.succ) :=
  G.costToGo_castSucc play t (G.trajectory x₀ play t.castSucc)

example [Add C] (G : DynamicGame 0 X A C) (play : JointRule 0 X A) :
    G.costToGo play 0 ⟨Fin.elim0, x₀⟩ = G.terminalCost x₀ :=
  G.costToGo_last play ⟨Fin.elim0, x₀⟩

variable [AddCommMonoid C]

example (G : DynamicGame 0 X A C) (play : JointRule 0 X A) :
    G.totalCost x₀ play = G.terminalCost x₀ := by simp

-- With one decision the stage cost uses the old state and the terminal cost the new one.
example (G : DynamicGame 1 X A C) (play : JointRule 1 X A) :
    let a := play 0 ⟨Fin.elim0, x₀⟩
    G.totalCost x₀ play = G.stageCost 0 x₀ a + G.terminalCost (G.transition 0 x₀ a) := by
  rw [totalCost_eq_sum, Fin.sum_univ_one]
  rfl

end Trajectories

section Observations

variable {T : ℕ} {X U W C : Type*} {Y Z V : Fin T → Type*}
  (G : DynamicGame T X (U × W) C) (x₀ : X)
  {fine : Observation X (U × W) Y} {coarse : Observation X (U × W) Z}
  (r : Refinement fine coarse) (p : Policy Z U)

example (t : Fin T) (h : History X (U × W) t) :
    r.lift p t (fine t h) = p t (coarse t h) :=
  r.lift_observe p t h

-- Even an adversary who sees the current action responds identically.
example (q : Fin T → X × U → W) :
    jointAction fine (controllerFirst stateFeedback) (r.lift p) q =
      jointAction coarse (controllerFirst stateFeedback) p q :=
  r.jointAction_lift _ p q

example (q : (t : Fin T) → History X (U × W) t → W) (s : Fin (T + 1)) :
    G.trajectory x₀ (jointAction fine (simultaneous fullHistory) (r.lift p) q) s =
      G.trajectory x₀ (jointAction coarse (simultaneous fullHistory) p q) s :=
  congrFun (r.trajectory_lift G x₀ _ p q) s

variable [AddCommMonoid C] (J : AdversaryObservation X U W V)

example (q : Policy V W) :
    G.totalCost x₀ (jointAction fine J (r.lift p) q) =
      G.totalCost x₀ (jointAction coarse J p q) :=
  r.totalCost_lift G x₀ J p q

-- Compare all four information structures with one fixed adversary.
example [LE C] (sensor : (t : Fin T) → X → Y t) {c : C}
    (h : G.CanGuarantee x₀ openLoop J c) : G.CanGuarantee x₀ fullHistory J c := by
  have ho := (refinesOpenLoop (outputFeedback sensor)).canGuarantee h
  have hs := (stateRefinesOutput sensor).canGuarantee ho
  exact (historyRefines stateFeedback).canGuarantee hs

example [LE C] (sensor : (t : Fin T) → X → Y t) {c : C}
    (h : G.CanGuarantee x₀ (outputFeedback sensor) J c) :
    G.CanGuarantee x₀ fullHistory J c :=
  ((historyRefines stateFeedback).trans (stateRefinesOutput sensor)).canGuarantee h

end Observations

section PolicyValues

variable {T : ℕ} {X U W C : Type*} [AddCommMonoid C]
  [Finite X] [Finite U] [Finite W] [Nonempty U] [Nonempty W]
  (G : DynamicGame T X (U × W) C) (x₀ : X)

example [LinearOrder C] :
    G.CanGuarantee x₀ stateFeedback (controllerFirst stateFeedback)
      (G.policyGame x₀ stateFeedback (controllerFirst stateFeedback)).upperValue :=
  (G.upperValue_le_iff_canGuarantee x₀ _ _).mp le_rfl

-- Finiteness of history-dependent policies follows from the underlying spaces.
example [Lattice C] :
    (G.policyGame x₀ fullHistory (simultaneous stateFeedback)).upperValue ≤
      (G.policyGame x₀ stateFeedback (simultaneous stateFeedback)).upperValue :=
  (historyRefines stateFeedback).upperValue_le G x₀ (simultaneous stateFeedback)

end PolicyValues

section FeedbackVerification

variable {T : ℕ} {X U W C : Type*}
  (G : DynamicGame T X (U × W) C) (V : Fin (T + 1) → X → C)
  (p : Fin T → X → U)

-- For controller-first play the disturbance may use the observed row.
example [Add C] [Preorder C] [AddLeftMono C] (q : Fin T → X × U → W)
    (hT : V (Fin.last T) = G.terminalCost)
    (hp : ∀ t x w, (G.continuationGame t x (V t.succ)).cost (p t x) w ≤ V t.castSucc x)
    (hq : ∀ (t : Fin T) x u,
      V t.castSucc x ≤ (G.continuationGame t x (V t.succ)).cost u (q t (x, u)))
    (s : Fin (T + 1)) (h : History X (U × W) s)
    (p' : (t : Fin T) → History X (U × W) t → U)
    (q' : (t : Fin T) → History X (U × W) t × U → W) :
    G.costToGo (jointAction stateFeedback (controllerFirst fullHistory) p q') s h ≤
      G.costToGo (jointAction fullHistory (controllerFirst stateFeedback) p' q) s h :=
  (G.costToGo_le_of_control p (V := V) (fun x => (congrFun hT x).ge) hp
    (controllerFirst fullHistory) q' s h).trans
      (G.le_costToGo_of_response q (V := V) (fun x => (congrFun hT x).le) hq fullHistory p' s h)

-- Simultaneous stage saddles certify a feedback saddle after every history.
example {X : Type*} (G : DynamicGame T X (ℝ × ℝ) ℝ) (V : Fin (T + 1) → X → ℝ)
    (p q : Fin T → X → ℝ) (hT : V (Fin.last T) = G.terminalCost)
    (hs : ∀ t x, (G.continuationGame t x (V t.succ)).IsSaddlePoint (p t x) (q t x))
    (hv : ∀ t x, (G.continuationGame t x (V t.succ)).cost (p t x) (q t x) = V t.castSucc x) :
    G.IsFeedbackSaddle p q :=
  G.isFeedbackSaddle_of_stageSaddle hT hs hv

-- Simultaneous saddles need no finite action spaces or bounds on costs.
example {X : Type*} (G : DynamicGame T X (ℝ × ℝ) ℝ) (V : Fin (T + 1) → X → ℝ)
    (p q : Fin T → X → ℝ) (hT : V (Fin.last T) = G.terminalCost)
    (hs : ∀ t x, (G.continuationGame t x (V t.succ)).IsSaddlePoint (p t x) (q t x))
    (hv : ∀ t x, (G.continuationGame t x (V t.succ)).cost (p t x) (q t x) = V t.castSucc x)
    (x₀ : X) :
    let H := G.policyGame x₀ stateFeedback (simultaneous stateFeedback)
    H.IsSaddlePoint p q ∧ H.cost p q = V 0 x₀ := by
  refine ⟨G.isSaddlePoint_of_stageSaddle hT hs hv x₀, ?_⟩
  have bounds := G.costToGo_bounds_of_stageSaddle hT hs hv
    (fun t h => p t h.state) (fun t h => q t h.state) 0 ⟨Fin.elim0, x₀⟩
  rw [costToGo_zero, costToGo_zero] at bounds
  exact le_antisymm bounds.1 bounds.2

end FeedbackVerification

section MinimaxFeedback

variable {T : ℕ} {X U W C : Type*} [Finite U] [Nonempty U] [Finite W] [Nonempty W]
  (G : DynamicGame T X (U × W) C) (x₀ : X)

example [Add C] [Lattice C] (G : DynamicGame 1 X (U × W) C) :
    G.minimaxValue 0 x₀ = (G.continuationGame 0 x₀ (G.minimaxValue (Fin.last 1))).upperValue := by
  rw [minimaxValue_last, minimaxValue_one]

-- At every step the proposed value lies below any bound on a fixed row.
example [Add C] [LinearOrder C] (t : Fin T) (u : U) {c : C}
    (h : ∀ w, G.stageCost t x₀ (u, w) + G.minimaxValue t.succ (G.transition t x₀ (u, w)) ≤ c) :
    G.minimaxValue t.castSucc x₀ ≤ c := by
  rw [minimaxValue_castSucc, ZeroSumGame.upperValue_le_iff]
  exact ⟨u, h⟩

-- The two constructed policies attain the value from every history.
example [Add C] [LinearOrder C] [AddLeftMono C] (s : Fin (T + 1)) (h : History X (U × W) s) :
    G.costToGo (jointAction stateFeedback (controllerFirst stateFeedback)
      G.minimaxControl G.worstResponse) s h = G.minimaxValue s h.state :=
  le_antisymm (G.costToGo_minimaxControl_le (controllerFirst stateFeedback) G.worstResponse s h)
    (G.minimaxValue_le_costToGo_worstResponse stateFeedback G.minimaxControl s h)

-- Finite states let us compare with the normal form from 3A.
example [Finite X] [AddCommMonoid C] [LinearOrder C] [AddLeftMono C] :
    (G.policyGame x₀ stateFeedback (controllerFirst stateFeedback)).upperValue =
      G.minimaxValue 0 x₀ := by
  have bounds (c : C) :
      (G.policyGame x₀ stateFeedback (controllerFirst stateFeedback)).upperValue ≤ c ↔
        G.minimaxValue 0 x₀ ≤ c :=
    (G.upperValue_le_iff_canGuarantee x₀ _ _).trans (G.canGuarantee_iff_minimaxValue_le x₀)
  exact le_antisymm ((bounds _).mpr le_rfl) ((bounds _).mp le_rfl)

end MinimaxFeedback

section FeedbackNash

variable {T : ℕ} {N X C : Type*} {A : N → Type*} [DecidableEq N]
  (G : DynamicGame T X (∀ i, A i) (N → C))
  (p : Fin T → X → ∀ i, A i) (V : Fin (T + 1) → X → N → C)

-- A deviation can use more information than the proposed state rules.
example (i : N) (d : (t : Fin T) → History X (∀ j, A j) t → A i)
    (t : Fin T) (h : History X (∀ j, A j) t) :
    profileRule fullHistory (Function.update
      (fun j (u : Fin T) (k : History X (∀ j, A j) u) => p u k.state j) i d) t h =
      Function.update (p t h.state) i (d t h) := by
  rw [profileRule_update]
  rfl

-- At time zero the verified vector is the sum along the forward trajectory.
example [AddCommMonoid C] (hT : V (Fin.last T) = G.terminalCost)
    (hv : ∀ t x, G.stageCost t x (p t x) + V t.succ (G.transition t x (p t x)) = V t.castSucc x)
    (x₀ : X) :
    G.totalCost x₀ (fun t h => p t h.state) = V 0 x₀ := by
  rw [← costToGo_zero]
  exact G.costToGo_eq_of_feedback hT hv 0 ⟨Fin.elim0, x₀⟩

variable [Add C] [Preorder C] [AddLeftMono C]

-- With no moves, every rule is Nash regardless of the terminal cost.
example (G : DynamicGame 0 X (∀ i, A i) (N → C)) (p : Fin 0 → X → ∀ i, A i) :
    G.IsFeedbackNash p :=
  G.isFeedbackNash_of_stageNash (V := fun _ => G.terminalCost) rfl
    (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)

variable (hT : V (Fin.last T) = G.terminalCost)
  (hv : ∀ t x, G.stageCost t x (p t x) + V t.succ (G.transition t x (p t x)) = V t.castSucc x)

include hT hv

-- Compare actual costs, with no total order or finite action spaces.
example (hs : ∀ t x, (G.stageGame t x (V t.succ)).IsNashEquilibrium (p t x))
    (s : Fin (T + 1)) (h : History X (∀ j, A j) s)
    (i : N) (d : (t : Fin T) → History X (∀ j, A j) t → A i) :
    G.costToGo (fun t k => p t k.state) s h i ≤
      G.costToGo (fun t k => Function.update (p t k.state) i (d t k)) s h i := by
  rw [G.costToGo_eq_of_feedback hT hv]
  exact G.le_costToGo_of_stageNash hT hs hv i d s h

-- Stage inequalities in cost order suffice for the strategic game of all history policies.
example (hs : ∀ (t : Fin T) x i (a : A i),
      let b := Function.update (p t x) i a
      V t.castSucc x i ≤ G.stageCost t x b i + V t.succ (G.transition t x b) i)
    (s : Fin (T + 1)) (h : History X (∀ i, A i) s) :
    (G.subgame fullHistory s h).IsNashEquilibrium (fun i t k => p t k.state i) := by
  refine G.isFeedbackNash_of_stageNash (p := p) hT ?_ hv s h
  intro t x i a
  have hi := hs t x i a
  rw [← hv t x] at hi
  exact hi

end FeedbackNash

section Safety

variable {T k : ℕ} {X U W C : Type*} (f : X → U → W → X) (S D : Set X) (x : X)

-- One control works for every disturbance, even on infinite action spaces.
example : x ∈ safetySet f S 1 ↔ x ∈ S ∧ ∃ u, ∀ w, f x u w ∈ S := by
  rw [safetySet_succ, safetySet_zero]
  rfl

-- A control that buys a longer safe continuation also buys a shorter one.
example {m n : ℕ} (hmn : m ≤ n) :
    controlledPre f (safetySet f S n) ⊆ controlledPre f (safetySet f S m) :=
  controlledPre_mono f (safetySet_antitone f S hmn)

-- For a finite state type the cardinality of the whole space is also a valid bound.
example [Finite X] :
    IsGreatest {K | K ⊆ S ∧ IsControlledInvariant f K} (safetySet f S (Nat.card X)) := by
  obtain ⟨n, hn, h⟩ := safetySet_stabilizes f S S.toFinite
  rw [h _ (hn.trans (Set.ncard_le_card S)), ← h _ hn]
  exact isGreatest_safetySet f S S.toFinite

-- Overlapping regions and unused messages are allowed.
example (hk : 0 < k) (u : Fin k → U) (hc : S ⊆ ⋃ j, safeRegion f S (u j)) :
    S ⊆ safetySet f S T :=
  ((canMaintainWith_iff_cover f S k hk).mpr ⟨u, hc⟩).isControlledInvariant.subset_safetySet
    Set.Subset.rfl T

variable [Nonempty U] [Nonempty W]

-- With no moves, both the safety constraint and the target must hold now.
example (G : DynamicGame 0 X (U × W) C) :
    G.CanReachSafely x S (fun _ => D) ↔ x ∈ S ∩ D :=
  G.canReachSafely_iff_of_recursion x (V := fun _ => S ∩ D) rfl (fun t => Fin.elim0 t)

-- A goal already reached needs no safe exit.
example (G : DynamicGame 1 X (U × W) C)
    (hf : ∀ t y u w, G.transition t y (u, w) = f y u w) (hD : D ⊆ S) :
    G.CanReachSafely x S (fun _ => D) ↔ x ∈ D ∨ (x ∈ S ∧ ∃ u, ∀ w, f x u w ∈ D) := by
  rw [← G.mem_reachSet_iff x hf hD, reachSet_succ, reachSet_zero]
  rfl

variable (G : DynamicGame T X (U × W) C)
  (hf : ∀ t y u w, G.transition t y (u, w) = f y u w)

include hf

-- The same target can be reached with a later deadline.
example {n : ℕ} (hD : D ⊆ S) (hn : n ≤ T) (hx : x ∈ reachSet f S D n) :
    G.CanReachSafely x S (fun _ => D) :=
  (G.mem_reachSet_iff x hf hD).mp (reachSet_monotone f S D hn hx)

-- A memoryless code guarantees safety through the terminal time against a
-- response that can inspect the complete history and the current control.
example (hc : CanMaintainWith f S k) (hx : x ∈ S) :
    G.CanStaySafe x S :=
  (G.mem_safetySet_iff x hf).mp (hc.isControlledInvariant.subset_safetySet Set.Subset.rfl T hx)

-- Use the very same code at every time, independently of what the disturbance observes.
example {Y : Fin T → Type*} (hc : CanMaintainWith f S k) (hx : x ∈ S)
    (J : AdversaryObservation X U W Y) :
    ∃ (encode : X → Fin k) (decode : Fin k → U), ∀ (q : Policy Y W) (s : Fin (T + 1)),
      (G.trajectory x (jointAction (outputFeedback (fun _ => encode)) J
        (fun _ => decode) q) s).state ∈ S := by
  obtain ⟨encode, decode, h⟩ := hc
  refine ⟨encode, decode, G.trajectory_mem_of_invariant_code encode decode ?_ hx J⟩
  intro t y hy w
  rw [hf]
  exact h y hy w

end Safety

section ZeroSumLQ

open Matrix ZeroSumLQGame

variable {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
  [DecidableEq n] [DecidableEq m] [DecidableEq p]
  {G : ZeroSumLQGame T n m p} {γ : ℝ} (h : G.WellPosed γ)

-- A zero-stage system has no curvature tests or gains to evaluate.
example (H : ZeroSumLQGame 0 n m p) : H.riccati γ 0 = H.Q 0 :=
  H.riccati_last γ

example (t : Fin T) (P : Matrix n n ℝ) (hP : P.IsSymm) (x : n → ℝ) :
    (G.toDynamicGame γ).continuationGame t x (fun y => y ⬝ᵥ P *ᵥ y) =
      ((G.stageGame γ t P).atState x).toZeroSumGame :=
  G.continuationGame_eq γ t hP x

example (x : n → ℝ) (play : JointRule T (n → ℝ) ((m → ℝ) × (p → ℝ))) :
    let k := (G.toDynamicGame γ).trajectory x play (Fin.last T)
    (G.toDynamicGame γ).totalCost x play =
      G.outputEnergy k - γ ^ 2 * disturbanceEnergy k + G.costToGo γ (Fin.last T) k.state := by
  rw [G.costToGo_last]
  exact G.totalCost_eq γ x play

include h

-- Test the matrix API independently of the feedback verifier.
example (t : Fin T) (P : Matrix n n ℝ) (hP : P.PosSemidef)
    (hS : (G.curvature γ t P).PosDef) :
    IsUnit (G.lambda γ t P) :=
  isUnit_lambda h.level.ne' (h.control t) hP hS

example (t : Fin T) (P : Matrix n n ℝ) (hP : P.PosSemidef)
    (hS : (G.curvature γ t P).PosDef) :
    (G.stageGame γ t P).valueMatrix =
      G.Q t.castSucc + (G.A t)ᵀ * P * (G.lambda γ t P)⁻¹ * G.A t :=
  ZeroSumLQGame.valueMatrix_eq h.level.ne' (h.control t) hP hS

example (t : Fin T) :
    (G.stageGame γ t (G.riccati γ t.succ)).rowQuad.PosDef :=
  rowQuad_posDef (h.control t) (h.posSemidef_riccati _)

example (t : Fin T) :
    (G.stageGame γ t (G.riccati γ t.succ)).valueMatrix =
      G.Q t.castSucc + (G.A t)ᵀ * G.riccati γ t.succ *
        (G.lambda γ t (G.riccati γ t.succ))⁻¹ * G.A t := by
  rw [← h.riccati_eq_valueMatrix, riccati_castSucc]

example (s : Fin (T + 1)) : (G.riccati γ s).IsSymm :=
  (h.posSemidef_riccati s).isHermitian.isSymm

example (t : Fin T) : IsUnit (G.lambda γ t (G.riccati γ t.succ)) :=
  h.lambda_isUnit t

example (t : Fin T) :
    G.controlGain γ t = -((G.R t)⁻¹ * (G.B t)ᵀ * G.riccati γ t.succ *
      (G.lambda γ t (G.riccati γ t.succ))⁻¹ * G.A t) :=
  h.controlGain_eq t

example (t : Fin T) :
    G.disturbanceGain γ t = (γ ^ 2)⁻¹ • ((G.D t)ᵀ * G.riccati γ t.succ *
      (G.lambda γ t (G.riccati γ t.succ))⁻¹ * G.A t) :=
  h.disturbanceGain_eq t

example (t : Fin T) (x : n → ℝ) (u : m → ℝ) (w : p → ℝ)
    (hs : ((G.toDynamicGame γ).continuationGame t x (G.costToGo γ t.succ)).IsSaddlePoint u w) :
    u = G.controller γ t x ∧ w = G.disturbance γ t x :=
  (h.isSaddlePoint_continuation_iff t x u w).mp hs

example (t : Fin T) (x : n → ℝ) (w : p → ℝ) :
    ((G.toDynamicGame γ).continuationGame t x (G.costToGo γ t.succ)).cost
      (G.controller γ t x) w ≤ G.costToGo γ t.castSucc x :=
  (h.stageSaddle t x (G.controller γ t x) w).trans_eq (h.stageCost_eq t x)

example : (G.toDynamicGame γ).IsFeedbackSaddle (G.controller γ) (G.disturbance γ) :=
  h.isFeedbackSaddle

example (x : n → ℝ) :
    ((G.toDynamicGame γ).policyGame x stateFeedback (simultaneous stateFeedback)).IsSaddlePoint
      (G.controller γ) (G.disturbance γ) :=
  h.isSaddlePoint x

-- Compute the full-horizon saddle cost via the empty history.
example (x : n → ℝ) :
    ((G.toDynamicGame γ).policyGame x stateFeedback (simultaneous stateFeedback)).cost
      (G.controller γ) (G.disturbance γ) = x ⬝ᵥ G.riccati γ 0 *ᵥ x := by
  have he := h.costToGo_eq 0 ⟨Fin.elim0, x⟩
  rw [DynamicGame.costToGo_zero] at he
  exact he

-- The disturbance can use the full history and even the current control.
example (x : n → ℝ)
    (q : (t : Fin T) → History (n → ℝ) ((m → ℝ) × (p → ℝ)) t × (m → ℝ) → p → ℝ) :
    let play := jointAction stateFeedback (controllerFirst fullHistory) (G.controller γ) q
    let k := (G.toDynamicGame γ).trajectory x play (Fin.last T)
    G.outputEnergy k + (G.toDynamicGame γ).terminalCost k.state ≤
      γ ^ 2 * disturbanceEnergy k + x ⬝ᵥ G.riccati γ 0 *ᵥ x :=
  h.energy_add_terminal_le (controllerFirst fullHistory) q x

example (x : n → ℝ) (q : (t : Fin T) → History (n → ℝ) ((m → ℝ) × (p → ℝ)) t → p → ℝ) :
    let play := jointAction stateFeedback (simultaneous fullHistory) (G.controller γ) q
    let k := (G.toDynamicGame γ).trajectory x play (Fin.last T)
    G.outputEnergy k ≤ γ ^ 2 * disturbanceEnergy k + G.costToGo γ 0 x :=
  h.outputEnergy_le (simultaneous fullHistory) q x

-- Open-loop disturbances recover the usual bound for arbitrary input sequences.
example (w : Fin T → p → ℝ) :
    let play := jointAction stateFeedback (simultaneous openLoop) (G.controller γ) (fun t _ => w t)
    let k := (G.toDynamicGame γ).trajectory 0 play (Fin.last T)
    G.outputEnergy k ≤ γ ^ 2 * ∑ t, w t ⬝ᵥ w t := by
  have hb := h.hinf_bound (simultaneous openLoop) (fun t _ => w t)
  simp only [disturbanceEnergy, trajectory_past, jointAction] at hb
  exact hb

end ZeroSumLQ

section NashLQ

open Matrix NashLQGame

universe u

variable {T : ℕ} {n : Type*} {m p : Type u} [Fintype n] [Fintype m] [Fintype p]
  {G : NashLQGame T n m p}

-- This equivalence still works for singular best-response systems.
example (t : Fin T) (P : TwoPlayer → Matrix n n ℝ) (hP : ∀ i, (P i).IsSymm)
    (h₁ : (G.rowCurvature t P).PosSemidef) (h₂ : (G.colCurvature t P).PosSemidef)
    (x : n → ℝ) (a : Actions m p) :
    (G.toDynamicGame.stageGame t x (fun y i => y ⬝ᵥ P i *ᵥ y)).IsNashEquilibrium a ↔
      G.responseMatrix t P *ᵥ Sum.elim (a .row) (a .col) + G.stateLin t P *ᵥ x = 0 :=
  G.isNashEquilibrium_iff_stationarity t P hP h₁ h₂ x a

variable [DecidableEq m] [DecidableEq p]

example (H : NashLQGame 0 n m p) : H.riccati 0 = H.Q 0 := H.riccati_last

example (t : Fin T) (x : n → ℝ) :
    G.toDynamicGame.stageCost t x (G.feedback t x) +
      G.costToGo t.succ (G.closedLoop t (G.riccati t.succ) *ᵥ x) =
        fun i => x ⬝ᵥ G.riccatiStep t (G.riccati t.succ) i *ᵥ x := by
  rw [← G.transition_feedback, G.stageCost_eq, ← G.riccati_castSucc]
  rfl

-- Policy evaluation requires no definiteness hypotheses.
example (x : n → ℝ) (i : TwoPlayer) :
    G.toDynamicGame.totalCost x (fun t h => G.feedback t h.state) i =
      x ⬝ᵥ G.riccati 0 i *ᵥ x := by
  rw [← DynamicGame.costToGo_zero, G.costToGo_eq]
  rfl

variable (h : G.WellPosed)
include h

example (s : Fin (T + 1)) (i : TwoPlayer) : (G.riccati s i).IsSymm :=
  G.isSymm_riccati h.state h.rowWeight h.colWeight s i

example (t : Fin T) :
    G.responseMatrix t (G.riccati t.succ) * G.gain t (G.riccati t.succ) =
      G.stateLin t (G.riccati t.succ) :=
  G.responseMatrix_mul_gain t _ (h.joint t)

example (t : Fin T) (x : n → ℝ) :
    ∃! a, (G.toDynamicGame.stageGame t x (G.costToGo t.succ)).IsNashEquilibrium a :=
  ⟨G.feedback t x, h.stageNash t x, fun a ha => (h.isNashEquilibrium_stageGame_iff t x a).mp ha⟩

example : G.toDynamicGame.IsFeedbackNash G.feedback := h.isFeedbackNash

-- A row deviator can observe the entire history of both controls.
example (s : Fin (T + 1)) (k : History (n → ℝ) (Actions m p) s)
    (d : (t : Fin T) → History (n → ℝ) (Actions m p) t → m → ℝ) :
    G.costToGo s k.state .row ≤
      G.toDynamicGame.costToGo (fun t l => Function.update (G.feedback t l.state) .row (d t l))
        s k .row :=
  h.le_costToGo .row d s k

end NashLQ
