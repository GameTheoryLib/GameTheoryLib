module

public import GameTheoryLib.NormalForm.Correlated
public import GameTheoryLib.Repeated.NoRegret.Defs
public import GameTheoryLib.Repeated.NoRegret.RegretMatching
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.Existence
import Mathlib.Tactic.Linarith

/-!
# Play without switching regret leads to correlated equilibria

The empirical law of play counts how often each profile occurred. If no player has positive average
switching regret in the limit, then this law converges to the set of correlated equilibria. It need
not converge to one correlated equilibrium. If no player has positive average regret, the law
satisfies the inequalities of a coarse correlated equilibrium in the limit.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter Function MathlibExtras MeasureTheory NoRegret Trajectory
open scoped Topology

variable {N : Type*} [DecidableEq N] (G : StrategicGame N ℝ)

/-- The empirical law of the profiles in the first `n + 1` rounds. -/
@[expose]
noncomputable def empiricalPlay (x : ℕ → G.Profile) (n : ℕ) : StdSimplex ℝ G.Profile :=
  empirical n.succ_pos fun t => .single (x t)

omit [DecidableEq N] in
private theorem iConvexComb_empiricalPlay (x : ℕ → G.Profile) (n : ℕ) (f : G.Profile → ℝ) :
    (G.empiricalPlay x n).iConvexComb f = (∑ t ∈ Finset.range (n + 1), f (x t)) / (n + 1) := by
  rw [empiricalPlay, iConvexComb_empirical]
  simp

/-- If every average regret is at most `ε`, play is an `ε`-coarse correlated equilibrium. -/
theorem isApproxCCE_empiricalPlay_iff (x : ℕ → G.Profile) (n : ℕ) (ε : ℝ) :
    G.IsApproxCCE (G.empiricalPlay x n) ε ↔
      ∀ i b, OrthantDrift.total (G.gain i) (past (n + 1) x) b / (n + 1) ≤ ε := by
  refine forall_congr' fun i => forall_congr' fun b => ?_
  rw [iConvexComb_empiricalPlay, iConvexComb_empiricalPlay, ← sub_le_iff_le_add', ← sub_div,
    ← Finset.sum_sub_distrib, OrthantDrift.total_past]
  rfl

/-- If the positive average switching regrets of every player add up to at most `ε`, play is an
`ε`-correlated equilibrium. -/
theorem isApproxCE_empiricalPlay [∀ i, Fintype (G.strategy i)] (x : ℕ → G.Profile) (n : ℕ) {ε : ℝ}
    (h : ∀ i, ∑ c,
      (OrthantDrift.total (G.switchGain i) (past (n + 1) x) c)⁺ / ((n + 1 : ℕ) : ℝ) ≤ ε) :
    G.IsApproxCE (G.empiricalPlay x n) ε := by
  classical
  intro i f
  rw [iConvexComb_empiricalPlay, iConvexComb_empiricalPlay, ← sub_le_iff_le_add', ← sub_div,
    ← Finset.sum_sub_distrib]
  refine le_trans ?_ (h i)
  have h₁ (s : G.Profile) : G.payoff (deviate s i (f (s i))) i - G.payoff s i =
      ∑ a, G.switchGain i s (a, f a) := by
    rw [Finset.sum_eq_single (s i)]
    · simp [switchGain, gain]
    · intro a _ ha
      simp [switchGain, ha.symm]
    · simp
  simp only [h₁]
  rw [Finset.sum_comm, ← Finset.sum_div, Nat.cast_succ]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ∑ a, ∑ t ∈ Finset.range (n + 1), G.switchGain i (x t) (a, f a)
      ≤ ∑ a, (OrthantDrift.total (G.switchGain i) (past (n + 1) x) (a, f a))⁺ := by
        refine Finset.sum_le_sum fun a _ => (le_of_eq ?_).trans (le_posPart _)
        rw [OrthantDrift.total_past]
    _ ≤ _ := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_le_sum fun a _ => Finset.single_le_sum
          (f := fun b => (OrthantDrift.total (G.switchGain i) (past (n + 1) x) (a, b))⁺)
          (fun _ _ => posPart_nonneg _) (Finset.mem_univ _)

variable [∀ i, Finite (G.strategy i)] [Finite N]

/-- The correlated equilibria as vectors of probabilities. -/
@[expose]
def correlatedWeights : Set (G.Profile → ℝ) :=
  {w | ∃ μ : StdSimplex ℝ G.Profile, G.IsCorrelatedEquilibrium μ ∧ ∀ s, μ.weights s = w s}

/-- In a finite game, every law with small tolerance is close to a correlated equilibrium. -/
theorem exists_forall_infDist_lt [Fintype G.Profile] [∀ i, Nonempty (G.strategy i)] {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ μ : StdSimplex ℝ G.Profile, G.IsApproxCE μ δ →
      Metric.infDist (μ.weights : G.Profile → ℝ) G.correlatedWeights < ε := by
  by_contra! h
  choose μ hμ hd using fun k : ℕ => h (1 / (k + 1)) (by positivity)
  obtain ⟨_, ⟨ν, rfl⟩, φ, hφ, hlim⟩ := (isCompact_range
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ G.Profile).continuous).tendsto_subseq
      fun k => ⟨μ k, rfl⟩
  change Tendsto (fun k => ((μ (φ k)).weights : G.Profile → ℝ)) atTop (𝓝 ν.weights) at hlim
  have havg (f : G.Profile → ℝ) :
      Tendsto (fun k => (μ (φ k)).iConvexComb f) atTop (𝓝 (ν.iConvexComb f)) := by
    simp only [iConvexComb_eq_univ_sum]
    exact tendsto_finsetSum _ fun s _ => ((tendsto_pi_nhds.mp hlim) s).mul_const _
  have hν : G.IsCorrelatedEquilibrium ν := fun i f => by
    refine le_of_tendsto_of_tendsto (havg _) ((havg _).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
      (.of_forall fun k => hμ (φ k) i f)
  have hzero : Metric.infDist (ν.weights : G.Profile → ℝ) G.correlatedWeights = 0 :=
    Metric.infDist_zero_of_mem ⟨ν, hν, fun _ => rfl⟩
  have h₁ := ((Metric.continuous_infDist_pt G.correlatedWeights).tendsto _).comp hlim
  rw [hzero] at h₁
  exact hε.not_ge (ge_of_tendsto h₁ (.of_forall fun k => hd (φ k)))

/-- If the positive average switching regrets vanish, the empirical law of play converges to the set
of correlated equilibria. -/
theorem tendsto_infDist_correlatedWeights [Fintype G.Profile] [∀ i, Nonempty (G.strategy i)]
    {x : ℕ → G.Profile} (h : ∀ i c, Tendsto
      (fun n : ℕ => (OrthantDrift.total (G.switchGain i) (past n x) c)⁺ / n) atTop (𝓝 0)) :
    Tendsto (fun n => Metric.infDist ((G.empiricalPlay x n).weights : G.Profile → ℝ)
      G.correlatedWeights) atTop (𝓝 0) := by
  let (i : N) := Fintype.ofFinite (G.strategy i)
  refine Metric.tendsto_atTop.mpr fun ε hε => eventually_atTop.mp ?_
  obtain ⟨δ, hδ, hclose⟩ := G.exists_forall_infDist_lt hε
  have hsum (i : N) : ∀ᶠ n : ℕ in atTop, ∑ c,
      (OrthantDrift.total (G.switchGain i) (past (n + 1) x) c)⁺ / ((n + 1 : ℕ) : ℝ) ≤ δ := by
    have h₁ : Tendsto (fun n : ℕ => ∑ c,
        (OrthantDrift.total (G.switchGain i) (past n x) c)⁺ / (n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun c _ => h i c
    exact ((tendsto_add_atTop_iff_nat 1).mpr h₁).eventually_le_const hδ
  filter_upwards [eventually_all.mpr hsum] with n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
  exact hclose _ (G.isApproxCE_empiricalPlay x n hn)

/-- **Play without switching regret converges to the correlated equilibria.** Let every player
balance their switching regrets. Then, almost surely, the empirical law of play converges to the set
of correlated equilibria.

Reference: Hart & Mas-Colell, *A Simple Adaptive Procedure Leading to Correlated Equilibrium*
(2000), Section 3. -/
theorem ae_tendsto_infDist_of_isSwitchRegretMatching [Fintype N] [∀ i, Fintype (G.strategy i)]
    [∀ i, Nonempty (G.strategy i)] [∀ i, MeasurableSpace (G.strategy i)]
    [∀ i, MeasurableSingletonClass (G.strategy i)] {σ : ∀ i, G.PlayStrategy i}
    (h : ∀ i, G.IsSwitchRegretMatching i (σ i)) : ∀ᵐ x ∂G.playLaw σ,
      Tendsto (fun n => Metric.infDist ((G.empiricalPlay x n).weights : G.Profile → ℝ)
        G.correlatedWeights) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr fun i => (h i).ae_tendsto] with x hx
  exact G.tendsto_infDist_correlatedWeights hx

/-- If every player uses regret matching, then, almost surely, play is an `ε`-coarse correlated
equilibrium from some round on, for every `ε > 0`. -/
theorem ae_eventually_isApproxCCE_of_isRegretMatching [Fintype N] [∀ i, Fintype (G.strategy i)]
    [∀ i, MeasurableSpace (G.strategy i)] [∀ i, MeasurableSingletonClass (G.strategy i)]
    {σ : ∀ i, G.PlayStrategy i} (h : ∀ i, G.IsRegretMatching i (σ i)) :
    ∀ᵐ x ∂G.playLaw σ, ∀ ε > 0, ∀ᶠ n in atTop, G.IsApproxCCE (G.empiricalPlay x n) ε := by
  filter_upwards [ae_all_iff.mpr fun i => (h i).ae_tendsto] with x hx ε hε
  have h₁ (i : N) (b : G.strategy i) := (((tendsto_add_atTop_iff_nat 1).mpr
    (hx i b)).eventually_le_const hε)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h₁ i)] with n hn
  refine (G.isApproxCCE_empiricalPlay_iff x n ε).mpr fun i b => le_trans ?_ (hn i b)
  rw [Nat.cast_succ]
  exact div_le_div_of_nonneg_right (le_posPart _) (by positivity)

end

end GameTheoryLib.StrategicGame
