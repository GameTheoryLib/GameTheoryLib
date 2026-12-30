module

public import GameTheoryLib.Repeated.NoRegret.Inertia
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Regret matching in matching pennies

Player `true` gains one if the two actions are equal, and player `false` gains one if they differ.
There is one correlated equilibrium, in which all four profiles have probability `1 / 4`. So if both
players use regret matching with inertia, then almost surely the frequency of every profile
converges to `1 / 4`.
-/

namespace GameTheoryLib.Examples.PenniesMatching

@[expose] public section

open Convexity Filter MathlibExtras StrategicGame Topology

/-- Player `true` wants equal actions and player `false` wants different ones. -/
abbrev game : StrategicGame Bool ℝ where
  strategy _ := Bool
  payoff s i := if s false = s true then (if i then 1 else 0) else (if i then 0 else 1)

/-- Player `false` plays `a` and player `true` plays `b`. -/
def pair (a b : Bool) : game.Profile
  | false => a
  | true => b

private theorem eq_pair (s : game.Profile) : s = pair (s false) (s true) := by
  funext i
  cases i <;> rfl

private theorem iConvexComb_eq (μ : StdSimplex ℝ game.Profile) (f : game.Profile → ℝ) :
    μ.iConvexComb f = μ.weights (pair false false) * f (pair false false) +
      μ.weights (pair false true) * f (pair false true) +
      (μ.weights (pair true false) * f (pair true false) +
        μ.weights (pair true true) * f (pair true true)) := by
  rw [iConvexComb_eq_univ_sum]
  let e : Bool × Bool ≃ game.Profile :=
    ⟨fun c => pair c.1 c.2, fun s => (s false, s true), fun _ => rfl, fun s => (eq_pair s).symm⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change μ.weights (pair true true) * f (pair true true) +
    μ.weights (pair true false) * f (pair true false) +
    (μ.weights (pair false true) * f (pair false true) +
      μ.weights (pair false false) * f (pair false false)) = _
  ring

/-- The uniform law is the only correlated equilibrium. -/
theorem isCorrelatedEquilibrium_iff (μ : StdSimplex ℝ game.Profile) :
    game.IsCorrelatedEquilibrium μ ↔ ∀ s, μ.weights s = 1 / 4 := by
  have h₁ := iConvexComb_eq μ fun _ => 1
  rw [iConvexComb_const] at h₁
  have hd (a b c : Bool) : deviate (pair a b) false c = pair c b := by
    funext i
    cases i <;> rfl
  have hd' (a b c : Bool) : deviate (pair a b) true c = pair a c := by
    funext i
    cases i <;> rfl
  rw [StrategicGame.isCorrelatedEquilibrium_iff]
  constructor
  · intro h
    have h₂ := h false false true
    have h₃ := h false true false
    have h₄ := h true false true
    have h₅ := h true true false
    rw [iConvexComb_eq] at h₂ h₃ h₄ h₅
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hd, hd'] at h₂ h₃ h₄ h₅
    norm_num [pair] at h₂ h₃ h₄ h₅
    intro s
    rw [eq_pair s]
    cases s false <;> cases s true <;> linarith
  · intro h i a b
    rw [iConvexComb_eq]
    simp only [h, Set.indicator_apply, Set.mem_ofPred_eq]
    cases i <;> cases a <;> cases b <;> norm_num [pair, hd, hd']

/-- All gains are at most one. -/
theorem abs_gain_le (i : Bool) (s : game.Profile) (b : game.strategy i) :
    |game.gain i s b| ≤ 1 := by
  have h (s : game.Profile) : 0 ≤ game.payoff s i ∧ game.payoff s i ≤ 1 := by
    change 0 ≤ (if s false = s true then (if i then (1 : ℝ) else 0) else (if i then 0 else 1)) ∧
      (if s false = s true then (if i then (1 : ℝ) else 0) else (if i then 0 else 1)) ≤ 1
    split_ifs <;> norm_num
  rw [gain, abs_le]
  constructor <;> linarith [(h s).1, (h s).2, (h (deviate s i b)).1, (h (deviate s i b)).2]

/-- Both players can use regret matching with inertia. -/
theorem exists_isInertialMatching :
    ∃ σ : ∀ i, game.PlayStrategy i, ∀ i, game.IsInertialMatching i 2 (σ i) := by
  have h (i : Bool) : ∃ σ, game.IsInertialMatching i 2 σ := by
    have : Nonempty (game.strategy i) := ⟨true⟩
    refine StrategicGame.exists_isInertialMatching (abs_gain_le i) two_pos ?_
    change ((Fintype.card Bool : ℝ) - 1) * 1 ≤ 2
    norm_num
  choose σ hσ using h
  exact ⟨σ, hσ⟩

/-- If both players use regret matching with inertia, then, almost surely, the frequency of every
profile converges to `1 / 4`. -/
theorem ae_tendsto_weights {σ : ∀ i, game.PlayStrategy i}
    (h : ∀ i, game.IsInertialMatching i 2 (σ i)) : ∀ᵐ x ∂game.playLaw σ, ∀ s,
      Tendsto (fun n => (game.empiricalPlay x n).weights s) atTop (𝓝 (1 / 4)) := by
  have hset : game.correlatedWeights ⊆ {fun _ => 1 / 4} := by
    rintro w ⟨μ, hμ, hw⟩
    exact funext fun s => (hw s).symm.trans ((isCorrelatedEquilibrium_iff μ).mp hμ s)
  have hne : game.correlatedWeights.Nonempty := by
    have : Nonempty game.Profile := ⟨pair true true⟩
    refine ⟨_, .barycenter, (isCorrelatedEquilibrium_iff _).mpr fun s => ?_, fun _ => rfl⟩
    have : Fintype.card game.Profile = 4 := by
      change Fintype.card (Bool → Bool) = 4
      simp
    rw [StdSimplex.weights_barycenter_apply, this]
    norm_num
  have hset' : game.correlatedWeights = {fun _ => 1 / 4} :=
    hset.antisymm (Set.singleton_subset_iff.mpr (by
      obtain ⟨w, hw⟩ := hne
      exact Set.mem_singleton_iff.mp (hset hw) ▸ hw))
  filter_upwards [ae_tendsto_infDist_of_isInertialMatching (B := fun _ => 1) abs_gain_le
    (fun i => by
      change ((Fintype.card Bool : ℝ) - 1) * 1 < 2
      norm_num) h] with x hx s
  rw [hset'] at hx
  simp only [Metric.infDist_singleton] at hx
  exact (tendsto_pi_nhds.mp (tendsto_iff_dist_tendsto_zero.mpr hx)) s

end

end GameTheoryLib.Examples.PenniesMatching
