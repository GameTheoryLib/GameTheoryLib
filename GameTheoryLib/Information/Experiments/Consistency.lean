module

public import GameTheoryLib.Information.Experiments.Posterior
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Ring.Real

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.MathlibExtras.StdSimplexTopology
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Consistency of posterior beliefs under perturbations

An experiment and its posterior beliefs are consistent when they are a joint
limit of completely mixed experiments and their Bayes posteriors at a fixed prior.
On a finite signal alphabet the only extra restriction beyond Bayes' rule is that
even an unused signal cannot put weight on a state excluded by the prior.
-/

namespace GameTheoryLib.Experiment

public section

open Convexity Filter Topology MathlibExtras

variable {Ω S : Type*} {μ : StdSimplex ℝ Ω} {P : Experiment Ω S} {q : S → StdSimplex ℝ Ω}

/-- Every signal has positive probability in every row of the experiment.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Remark 7.42. -/
@[expose]
def IsCompletelyMixed (P : Experiment Ω S) : Prop :=
  ∀ ω s, 0 < (P ω).weights s

/-- A completely mixed row of a finitely supported experiment covers the alphabet. -/
theorem IsCompletelyMixed.finite [Nonempty Ω] (h : P.IsCompletelyMixed) : Finite S := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  exact Finite.of_surjective (fun s : (P ω).weights.support => s.val) fun s =>
    ⟨⟨s, Finsupp.mem_support_iff.mpr (h ω s).ne'⟩, rfl⟩

/-- Every signal of a completely mixed experiment is reached, even with null states. -/
theorem IsCompletelyMixed.mem_support (h : P.IsCompletelyMixed) (μ : StdSimplex ℝ Ω) (s : S) :
    s ∈ (μ.iConvexComb P).weights.support := by
  obtain ⟨ω, hω⟩ := μ.support_weights_nonempty
  exact mem_support_iConvexComb_iff.mpr ⟨ω, hω, Finsupp.mem_support_iff.mpr (h ω s).ne'⟩

/-- A single sequence of completely mixed experiments induces all the limiting
beliefs simultaneously, with the chance law held fixed.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 7.49,
specialized to the beliefs after one experiment. -/
@[expose]
def IsConsistentPosterior (μ : StdSimplex ℝ Ω) (P : Experiment Ω S)
    (q : S → StdSimplex ℝ Ω) : Prop :=
  ∃ (R : ℕ → Experiment Ω S) (b : ℕ → S → StdSimplex ℝ Ω),
    (∀ n, (R n).IsCompletelyMixed ∧ IsPosterior μ (R n) (b n)) ∧
    Tendsto R atTop (𝓝 P) ∧ Tendsto b atTop (𝓝 q)

/-- A completely mixed experiment and its posteriors are their own approximations.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Remark 7.50. -/
theorem IsPosterior.isConsistentPosterior (hq : IsPosterior μ P q) (h : P.IsCompletelyMixed) :
    IsConsistentPosterior μ P q :=
  ⟨fun _ => P, fun _ => q, fun _ => ⟨h, hq⟩, tendsto_const_nhds, tendsto_const_nhds⟩

variable {I : Type*} {l : Filter I} {R : I → Experiment Ω S} {b : I → S → StdSimplex ℝ Ω}

private theorem tendsto_weight {X Y : Type*} {f : I → Experiment X Y} {p : Experiment X Y}
    (h : Tendsto f l (𝓝 p)) (x : X) (y : Y) :
    Tendsto (fun i => (f i x).weights y) l (𝓝 ((p x).weights y)) :=
  ((StdSimplex.continuous_weights_apply ℝ y).tendsto _).comp (h.apply_nhds x)

/-- The Bayes equations pass to limits, with no restriction on the signal alphabet. -/
theorem isPosterior_of_tendsto [l.NeBot] (hb : ∀ i, IsPosterior μ (R i) (b i))
    (hR : Tendsto R l (𝓝 P)) (hlim : Tendsto b l (𝓝 q)) : IsPosterior μ P q := by
  obtain ⟨q₀, h₀⟩ := exists_isPosterior μ P
  refine h₀.congr (fun _ _ => rfl) fun s hs => ?_
  have hmass : Tendsto (fun i => (μ.iConvexComb (R i)).weights s) l
      (𝓝 ((μ.iConvexComb P).weights s)) := by
    simp only [weights_iConvexComb_apply, iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
    exact tendsto_finsetSum _ fun ω _ => (tendsto_weight hR ω s).const_mul _
  ext ω
  apply mul_left_cancel₀ (Finsupp.mem_support_iff.mp hs)
  rw [h₀.weights_mul_weights]
  exact tendsto_nhds_unique_of_eventuallyEq (hmass.mul (tendsto_weight hlim s ω))
    ((tendsto_weight hR ω s).const_mul _) (.of_forall fun i => (hb i).weights_mul_weights s ω)

/-- Consistent beliefs obey Bayes' rule on the path of play. -/
theorem IsConsistentPosterior.isPosterior (h : IsConsistentPosterior μ P q) :
    IsPosterior μ P q := by
  obtain ⟨_, _, hb, hR, hq⟩ := h
  exact isPosterior_of_tendsto (fun i => (hb i).2) hR hq

/-- An impossible state remains impossible even after a signal of probability zero. -/
theorem IsConsistentPosterior.support_subset (h : IsConsistentPosterior μ P q) (s : S) :
    (q s).weights.support ⊆ μ.weights.support := by
  obtain ⟨_, b, hb, _, hq⟩ := h
  intro ω hω
  by_contra hn
  refine Finsupp.mem_support_iff.mp hω (tendsto_nhds_unique_of_eventuallyEq
    (tendsto_weight hq s ω) tendsto_const_nhds (.of_forall fun n => ?_))
  exact Finsupp.notMem_support_iff.mp fun hw =>
    hn ((hb n).2.support_subset ((hb n).1.mem_support μ s) hw)

/-- Recover a posterior limit from the limits of the joint masses divided by
a common scale. This also applies when the signal probability tends to zero. -/
theorem tendsto_posterior_of_tendsto_scaled_joint {s : S} {ν : StdSimplex ℝ Ω}
    {t : I → ℝ} {a : ℝ} (ha : a ≠ 0) (hν : ν.weights.support ⊆ μ.weights.support)
    (hb : ∀ i, IsPosterior μ (R i) (b i))
    (hs : ∀ i, s ∈ (μ.iConvexComb (R i)).weights.support)
    (h : ∀ ω ∈ μ.weights.support,
      Tendsto (fun i => μ.weights ω * ((R i ω).weights s / t i)) l (𝓝 (a * ν.weights ω))) :
    Tendsto (fun i => b i s) l (𝓝 ν) := by
  let d (i : I) := (μ.iConvexComb (R i)).weights s / t i
  have htotal : ∑ ω ∈ μ.weights.support, ν.weights ω = 1 :=
    (Finsupp.sum_of_support_subset ν.weights hν (fun _ z => z) (fun _ _ => rfl)).symm.trans ν.total
  have hd : Tendsto d l (𝓝 a) := by
    have H := tendsto_finsetSum μ.weights.support h
    simpa only [d, weights_iConvexComb_apply, iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul,
      ← mul_div_assoc, ← Finset.sum_div, ← Finset.mul_sum, htotal, mul_one] using H
  refine tendsto_of_tendsto_weights_of_support_subset
    (fun i => (hb i).support_subset (hs i)) hν fun ω => ?_
  by_cases hω : ω ∈ μ.weights.support
  · have H := (h ω hω).div hd ha
    rw [mul_div_cancel_left₀ _ ha] at H
    refine H.congr' ((hd.eventually_ne ha).mono fun i hi => ?_)
    apply (div_eq_iff hi).mpr
    rw [mul_comm, div_mul_eq_mul_div, (hb i).weights_mul_weights, mul_div_assoc]
  · have hz (i : I) : (b i s).weights ω = 0 :=
      Finsupp.notMem_support_iff.mp fun h' => hω ((hb i).support_subset (hs i) h')
    simp only [hz, Finsupp.notMem_support_iff.mp (fun h' => hω (hν h'))]
    exact tendsto_const_nhds

variable [Finite S]

/-- Every experiment with finitely many signals is a limit of completely mixed ones. -/
theorem exists_tendsto_isCompletelyMixed (P : Experiment Ω S) :
    ∃ R : ℕ → Experiment Ω S, (∀ n, (R n).IsCompletelyMixed) ∧ Tendsto R atTop (𝓝 P) := by
  choose f hf _ using fun ω => exists_tendsto_pos_weights (P ω) (fun _ => 0)
    (fun _ => le_rfl) (fun n => by positivity) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ⟨fun n ω => (f ω n).val, fun n ω => (f ω n).property, tendsto_pi_nhds.mpr hf⟩

/-- Any Bayes beliefs supported by the prior, including those at unused signals,
are realized as limits. At an unused signal the first-order rate in row `ω`
is the desired posterior mass divided by the prior mass. -/
theorem IsPosterior.isConsistentPosterior_of_support_subset (hq : IsPosterior μ P q)
    (hs : ∀ s, (q s).weights.support ⊆ μ.weights.support) : IsConsistentPosterior μ P q := by
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hrate using fun ω => exists_tendsto_pos_weights (P ω)
    (fun s => (q s).weights ω / μ.weights ω)
    (fun s => div_nonneg ((q s).weights_nonneg ω) (μ.weights_nonneg ω)) ht ht₀
  let R (n : ℕ) : Experiment Ω S := fun ω => (f ω n).val
  have hmix (n : ℕ) : (R n).IsCompletelyMixed := fun ω => (f ω n).property
  have hlim : Tendsto R atTop (𝓝 P) := tendsto_pi_nhds.mpr hf
  choose b hb using fun n => exists_isPosterior μ (R n)
  refine ⟨R, b, fun n => ⟨hmix n, hb n⟩, hlim, tendsto_pi_nhds.mpr fun s => ?_⟩
  have hreach (n : ℕ) := (hmix n).mem_support μ s
  by_cases h : s ∈ (μ.iConvexComb P).weights.support
  · refine tendsto_posterior_of_tendsto_scaled_joint (t := fun _ => 1)
      (Finsupp.mem_support_iff.mp h) (hs s) hb hreach fun ω _ => ?_
    simpa only [div_one, hq.weights_mul_weights] using
      (tendsto_weight hlim ω s).const_mul (μ.weights ω)
  · refine tendsto_posterior_of_tendsto_scaled_joint (t := t) one_ne_zero
      (hs s) hb hreach fun ω hω => ?_
    have hz : (P ω).weights s = 0 := Finsupp.notMem_support_iff.mp fun h' =>
      h (mem_support_iConvexComb_iff.mpr ⟨ω, hω, h'⟩)
    simpa only [R, one_mul, mul_div_cancel₀ _ (Finsupp.mem_support_iff.mp hω)] using
      (hrate ω s hz).const_mul (μ.weights ω)

/-- **Consistency test for a fixed prior.** On a finite signal alphabet the
only extra condition beyond Bayes' rule is prior support at every signal. -/
theorem isConsistentPosterior_iff :
    IsConsistentPosterior μ P q ↔
      IsPosterior μ P q ∧ ∀ s, (q s).weights.support ⊆ μ.weights.support :=
  ⟨fun h => ⟨h.isPosterior, h.support_subset⟩,
    fun h => h.1.isConsistentPosterior_of_support_subset h.2⟩

/-- With a known state, consistency fixes the belief even at every unused signal. -/
theorem isConsistentPosterior_single_iff {ω : Ω} :
    IsConsistentPosterior (.single ω) P q ↔ q = fun _ => .single ω := by
  constructor
  · intro h
    funext s
    refine eq_single_iff_forall_mem_support.mpr fun x hx => ?_
    simpa using h.support_subset s hx
  · rintro rfl
    exact isConsistentPosterior_iff.mpr ⟨fun s f => by simp, fun _ => Finset.Subset.refl _⟩

end

end GameTheoryLib.Experiment
