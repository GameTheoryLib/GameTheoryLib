module

public import GameTheoryLib.Information.Experiments.Defs

import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Posterior beliefs

After the signal of an experiment, Bayes' rule turns the prior into a posterior belief about the
state. The posterior beliefs average to the prior. Conversely, every way to write the prior as an
average of finitely many beliefs comes from an experiment.
-/

namespace GameTheoryLib.Experiment

@[expose] public section

open Convexity MathlibExtras

variable {Ω S : Type*} {μ : StdSimplex ℝ Ω} {P : Experiment Ω S} {q : S → StdSimplex ℝ Ω}

/-- The belief `q s` follows from the prior `μ` and the signal `s` by Bayes' rule. If the signal has
probability zero, every belief is allowed.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Section I. -/
def IsPosterior (μ : StdSimplex ℝ Ω) (P : Experiment Ω S) (q : S → StdSimplex ℝ Ω) : Prop :=
  ∀ s (f : Ω → ℝ), (μ.iConvexComb P).weights s * (q s).iConvexComb f =
    μ.iConvexComb fun ω => (P ω).weights s * f ω

/-- There are posterior beliefs for every prior and every experiment. -/
theorem exists_isPosterior (μ : StdSimplex ℝ Ω) (P : Experiment Ω S) :
    ∃ q, IsPosterior μ P q := by
  choose q hq using fun s =>
    exists_mul_iConvexComb_eq μ (L := fun ω => (P ω).weights s) fun ω => (P ω).weights_nonneg s
  exact ⟨q, fun s f => by rw [weights_iConvexComb_apply, hq]⟩

/-- The two factorizations of the joint mass agree, including at null states and signals.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33(b),
equation (14.132), written without dividing by the prior mass. -/
theorem IsPosterior.weights_mul_weights (hq : IsPosterior μ P q) (s : S) (ω : Ω) :
    (μ.iConvexComb P).weights s * (q s).weights ω = μ.weights ω * (P ω).weights s := by
  classical
  have h := hq s fun x => if x = ω then 1 else 0
  rw [iConvexComb_ite, mul_one] at h
  rw [h, ← iConvexComb_ite]
  refine iConvexComb_congr fun x _ => ?_
  by_cases hx : x = ω <;> simp [hx]

/-- A state and a signal occur together precisely when the signal is reached and its
posterior gives positive probability to the state. -/
theorem IsPosterior.mem_support_iff (hq : IsPosterior μ P q) {s : S} {ω : Ω} :
    s ∈ (μ.iConvexComb P).weights.support ∧ ω ∈ (q s).weights.support ↔
      ω ∈ μ.weights.support ∧ s ∈ (P ω).weights.support := by
  simp only [Finsupp.mem_support_iff, ← mul_ne_zero_iff, hq.weights_mul_weights]

/-- Bayes' rule determines the posterior uniquely at every reached signal. -/
theorem IsPosterior.eq_of_mem_support (hq : IsPosterior μ P q) {q' : S → StdSimplex ℝ Ω}
    (hq' : IsPosterior μ P q') {s : S} (hs : s ∈ (μ.iConvexComb P).weights.support) :
    q s = q' s := by
  ext ω
  exact mul_left_cancel₀ (Finsupp.mem_support_iff.mp hs)
    ((hq.weights_mul_weights s ω).trans (hq'.weights_mul_weights s ω).symm)

/-- Changes to the channel at null states and to beliefs at unused signals preserve
Bayes' rule. -/
theorem IsPosterior.congr (hq : IsPosterior μ P q) {P' : Experiment Ω S}
    {q' : S → StdSimplex ℝ Ω} (hP : ∀ ω ∈ μ.weights.support, P' ω = P ω)
    (hbelief : ∀ s ∈ (μ.iConvexComb P).weights.support, q' s = q s) :
    IsPosterior μ P' q' := by
  have hlaw : μ.iConvexComb P' = μ.iConvexComb P :=
    iConvexComb_congr fun ω hω => hP ω (Finsupp.mem_support_iff.mpr hω)
  intro s f
  rw [hlaw]
  refine Eq.trans ?_ (Eq.trans (hq s f) ?_)
  · by_cases hs : s ∈ (μ.iConvexComb P).weights.support
    · rw [hbelief s hs]
    · rw [Finsupp.notMem_support_iff.mp hs, zero_mul, zero_mul]
  · exact iConvexComb_congr fun ω hω => by rw [hP ω (Finsupp.mem_support_iff.mpr hω)]

/-- Averages over the state and then the signal are sums over the signals that can occur. -/
theorem iConvexComb_iConvexComb_eq_sum (μ : StdSimplex ℝ Ω) (P : Experiment Ω S)
    (f : Ω → S → ℝ) : (μ.iConvexComb fun ω => (P ω).iConvexComb (f ω)) =
      ∑ s ∈ (μ.iConvexComb P).weights.support,
        μ.iConvexComb fun ω => (P ω).weights s * f ω s := by
  rw [← iConvexComb_finsetSum]
  refine iConvexComb_congr fun ω hω => ?_
  rw [iConvexComb_eq_sum]
  exact Finsupp.sum_of_support_subset _ (fun s hs =>
    mem_support_iConvexComb_iff.mpr ⟨ω, Finsupp.mem_support_iff.mpr hω, hs⟩)
    _ fun _ _ => zero_smul _ _

/-- To average over the state and then the signal, one can average over the signal and then the
posterior belief. -/
theorem IsPosterior.iConvexComb_iConvexComb (hq : IsPosterior μ P q) (f : Ω → S → ℝ) :
    ((μ.iConvexComb P).iConvexComb fun s => (q s).iConvexComb fun ω => f ω s) =
      μ.iConvexComb fun ω => (P ω).iConvexComb (f ω) := by
  rw [iConvexComb_iConvexComb_eq_sum μ P f, iConvexComb_eq_sum (μ.iConvexComb P)]
  exact Finset.sum_congr rfl fun s _ => hq s fun ω => f ω s

/-- The posterior beliefs average to the prior.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Section I. -/
theorem IsPosterior.iConvexComb_eq (hq : IsPosterior μ P q) :
    (μ.iConvexComb P).iConvexComb q = μ := by
  classical
  ext ω
  rw [weights_iConvexComb_apply]
  simpa only [iConvexComb_ite, mul_one, iConvexComb_const] using
    hq.iConvexComb_iConvexComb fun ω' _ => if ω' = ω then 1 else 0

/-- A reached posterior assigns mass only to states possible under the prior. -/
theorem IsPosterior.support_subset (hq : IsPosterior μ P q) {s : S}
    (hs : s ∈ (μ.iConvexComb P).weights.support) : (q s).weights.support ⊆ μ.weights.support := by
  rw [← hq.iConvexComb_eq]
  exact fun ω hω => mem_support_iConvexComb_iff.mpr ⟨s, hs, hω⟩

/-- Regard the posterior as a channel from signals to states. Its posterior under the signal
law recovers the original experiment, including admissible choices at null states. -/
theorem IsPosterior.reverse (hq : IsPosterior μ P q) :
    IsPosterior (μ.iConvexComb P) q P := by
  classical
  intro ω f
  rw [hq.iConvexComb_eq, ← iConvexComb_ite]
  have h := hq.iConvexComb_iConvexComb fun ω' s => if ω' = ω then f s else 0
  simp only [iConvexComb_ite] at h
  rw [h]
  refine iConvexComb_congr fun ω' _ => ?_
  by_cases hω : ω' = ω <;> simp [hω]

/-- Realize a splitting with the prescribed signal law and posterior at each label. Different
labels can name the same belief, and beliefs at labels of probability zero are unrestricted.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Proposition 1, splitting
construction with arbitrary labels and finitely supported laws. -/
theorem exists_isPosterior_of_iConvexComb_eq {τ : StdSimplex ℝ S} (h : τ.iConvexComb q = μ) :
    ∃ P : Experiment Ω S, μ.iConvexComb P = τ ∧ IsPosterior μ P q := by
  subst μ
  obtain ⟨P, hP⟩ := exists_isPosterior τ q
  exact ⟨P, hP.iConvexComb_eq, hP.reverse⟩

/-- Every way to write the prior as an average of beliefs comes from an experiment. Its signals are
the posterior beliefs, and `τ` is their law.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Proposition 1. -/
theorem exists_isPosterior_id (τ : StdSimplex ℝ (StdSimplex ℝ Ω)) :
    ∃ P : Experiment Ω (StdSimplex ℝ Ω),
      τ.sConvexComb.iConvexComb P = τ ∧ IsPosterior τ.sConvexComb P id :=
  exists_isPosterior_of_iConvexComb_eq (iConvexComb_id τ)

end

end GameTheoryLib.Experiment
