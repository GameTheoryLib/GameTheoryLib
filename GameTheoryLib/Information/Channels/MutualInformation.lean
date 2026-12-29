module

public import GameTheoryLib.Information.Experiments.Defs
public import GameTheoryLib.MathlibExtras.RelativeEntropy

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mutual information and channel capacity

A channel gives a distribution of the output for each input. If the input is random, then the mutual
information is the average relative entropy between this distribution and the overall distribution
of the output. It is concave in the law of the input and convex in the channel, so a sender who
chooses the input and an adversary who chooses the channel have a minimax theorem.

Logarithms are natural, so information is in nats.
-/

namespace GameTheoryLib.Experiment

public section

open Convexity MathlibExtras Real

variable {X Y : Type*} [Fintype Y]

/-- The mutual information in nats between the input of a channel, drawn from `p`, and its output.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §3.1. -/
@[expose] noncomputable def mutualInfo (W : Experiment X Y) (p : StdSimplex ℝ X) : ℝ :=
  p.iConvexComb fun x => relEntropy (W x) (p.iConvexComb W)

/-- The capacity in nats: the largest mutual information over all laws of the input.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §5.2. -/
@[expose] noncomputable def capacity (W : Experiment X Y) : ℝ := ⨆ p, W.mutualInfo p

variable (W : Experiment X Y) (p : StdSimplex ℝ X)

/-- Mutual information is not negative. -/
theorem mutualInfo_nonneg : 0 ≤ W.mutualInfo p := by
  rw [mutualInfo, iConvexComb_eq_sum]
  exact Finset.sum_nonneg fun x hx => mul_nonneg (p.weights_nonneg x)
    (relEntropy_nonneg fun _ => weights_iConvexComb_pos hx)

/-- If the output does not depend on the input, then the mutual information is zero. -/
theorem mutualInfo_const (r : StdSimplex ℝ Y) : mutualInfo (fun _ : X => r) p = 0 := by
  simp only [mutualInfo, iConvexComb_const, relEntropy_self]

/-- Mutual information is a difference of two entropies. -/
theorem mutualInfo_eq_sub : W.mutualInfo p =
    (p.iConvexComb fun x => ∑ y, (W x).weights y * log ((W x).weights y)) -
      ∑ y, (p.iConvexComb W).weights y * log ((p.iConvexComb W).weights y) := by
  have h : ∑ y, (p.iConvexComb W).weights y * log ((p.iConvexComb W).weights y) =
      p.iConvexComb fun x => ∑ y, (W x).weights y * log ((p.iConvexComb W).weights y) := by
    rw [iConvexComb_finsetSum]
    refine Finset.sum_congr rfl fun y _ => ?_
    nth_rw 1 [weights_iConvexComb_apply]
    simp only [mul_comm _ (log _), iConvexComb_const_mul]
  rw [h, ← iConvexComb_sub]
  refine iConvexComb_congr fun x hx => ?_
  replace hx := Finsupp.mem_support_iff.mpr hx
  rw [relEntropy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases ((W x).weights_nonneg y).eq_or_lt with hy | hy
  · simp [← hy]
  · rw [log_div hy.ne' (weights_iConvexComb_pos hx hy).ne', mul_sub]

/-- Compare the outputs with any fixed distribution `v`. The average relative entropy is the mutual
information plus the relative entropy of the output with respect to `v`. This is often called the
golden formula. -/
theorem iConvexComb_relEntropy_eq {v : StdSimplex ℝ Y}
    (hv : ∀ y, 0 < (p.iConvexComb W).weights y → 0 < v.weights y) :
    (p.iConvexComb fun x => relEntropy (W x) v) =
      W.mutualInfo p + relEntropy (p.iConvexComb W) v := by
  have h : relEntropy (p.iConvexComb W) v = p.iConvexComb fun x =>
      ∑ y, (W x).weights y * log ((p.iConvexComb W).weights y / v.weights y) := by
    rw [iConvexComb_finsetSum]
    refine Finset.sum_congr rfl fun y _ => ?_
    nth_rw 1 [weights_iConvexComb_apply]
    simp only [mul_comm _ (log _), iConvexComb_const_mul]
  rw [h, ← sub_eq_iff_eq_add, ← iConvexComb_sub]
  refine iConvexComb_congr fun x hx => ?_
  replace hx := Finsupp.mem_support_iff.mpr hx
  rw [relEntropy, relEntropy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases ((W x).weights_nonneg y).eq_or_lt with hy | hy
  · simp [← hy]
  · have hm := weights_iConvexComb_pos hx hy
    rw [log_div hy.ne' hm.ne', log_div hy.ne' (hv y hm).ne', log_div hm.ne' (hv y hm).ne']
    ring

/-- Among all distributions of the output, the true one is the closest to the channel on average. -/
theorem mutualInfo_le_iConvexComb_relEntropy {v : StdSimplex ℝ Y}
    (hv : ∀ y, 0 < (p.iConvexComb W).weights y → 0 < v.weights y) :
    W.mutualInfo p ≤ p.iConvexComb fun x => relEntropy (W x) v := by
  rw [iConvexComb_relEntropy_eq W p hv]
  exact le_add_of_nonneg_right (relEntropy_nonneg hv)

/-- Mutual information is concave in the law of the input.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 2.7.4. -/
theorem iConvexComb_mutualInfo_le {κ : Type*} (r : StdSimplex ℝ κ) (p : κ → StdSimplex ℝ X) :
    (r.iConvexComb fun k => W.mutualInfo (p k)) ≤ W.mutualInfo (r.iConvexComb p) := by
  rw [mutualInfo, ← iConvexComb_assoc]
  refine iConvexComb_mono fun k hk => mutualInfo_le_iConvexComb_relEntropy W (p k) fun y hy => ?_
  rw [← iConvexComb_assoc]
  exact weights_iConvexComb_pos (f := fun k => (p k).iConvexComb W) hk hy

/-- Mutual information is convex in the channel.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 2.7.4. -/
theorem mutualInfo_iConvexComb_le {κ : Type*} (r : StdSimplex ℝ κ) (W : κ → Experiment X Y)
    (p : StdSimplex ℝ X) :
    mutualInfo (fun x => r.iConvexComb fun k => W k x) p ≤
      r.iConvexComb fun k => (W k).mutualInfo p := by
  simp only [mutualInfo]
  rw [iConvexComb_comm r p]
  refine iConvexComb_mono fun x hx => ?_
  rw [iConvexComb_comm p r]
  exact relEntropy_iConvexComb_le r fun k _ _ => weights_iConvexComb_pos hx

/-- Mutual information is at most the logarithm of the number of outputs.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), §§2.6
and 7.3. -/
theorem mutualInfo_le_log_card : W.mutualInfo p ≤ log (Fintype.card Y) := by
  obtain ⟨x, hx⟩ := p.weights.support_nonempty_iff.mpr p.weights_ne_zero
  obtain ⟨y, hy⟩ := (W x).weights.support_nonempty_iff.mpr (W x).weights_ne_zero
  have : Nonempty Y := ⟨y⟩
  have hn : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hv (y : Y) : (StdSimplex.barycenter (K := ℝ) (M := Y)).weights y =
      (Fintype.card Y : ℝ)⁻¹ := StdSimplex.weights_barycenter_apply y
  refine (mutualInfo_le_iConvexComb_relEntropy W p (v := .barycenter) fun y _ =>
    (hv y).symm ▸ inv_pos.mpr hn).trans ?_
  refine (iConvexComb_mono (g := fun _ => log (Fintype.card Y)) fun x _ => ?_).trans_eq
    (iConvexComb_const p _)
  calc relEntropy (W x) .barycenter
      ≤ ∑ y, (W x).weights y * log (Fintype.card Y) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rcases ((W x).weights_nonneg y).eq_or_lt with h | h
        · simp [← h]
        · rw [hv, div_inv_eq_mul]
          exact mul_le_mul_of_nonneg_left (log_le_log (mul_pos h hn)
            (mul_le_of_le_one_left hn.le ((W x).weights_apply_le_one y))) h.le
    _ = log (Fintype.card Y) := by
        rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]

/-- The mutual informations of a channel are bounded. -/
theorem bddAbove_range_mutualInfo : BddAbove (Set.range W.mutualInfo) :=
  ⟨log (Fintype.card Y), Set.forall_mem_range.mpr W.mutualInfo_le_log_card⟩

/-- No law of the input gives more information than the capacity. -/
theorem mutualInfo_le_capacity : W.mutualInfo p ≤ W.capacity :=
  le_ciSup W.bddAbove_range_mutualInfo p

/-- The capacity is not negative. -/
theorem capacity_nonneg : 0 ≤ W.capacity := Real.iSup_nonneg W.mutualInfo_nonneg

/-- **Data processing.** Encode a random message `t` with the kernel `σ`, and send the result over
the channel `W`. The output says at most as much about `t` as about the input of the channel.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Theorem 2.8.1. -/
theorem mutualInfo_postprocess_le {T : Type*} (σ : Experiment T X) (r : StdSimplex ℝ T) :
    (σ.postprocess W).mutualInfo r ≤ W.mutualInfo (r.iConvexComb σ) := by
  have h : r.iConvexComb (σ.postprocess W) = (r.iConvexComb σ).iConvexComb W :=
    iConvexComb_assoc r σ W
  rw [mutualInfo, h]
  refine (iConvexComb_mono fun t ht => ?_).trans_eq (iConvexComb_assoc r σ fun x =>
    relEntropy (W x) ((r.iConvexComb σ).iConvexComb W))
  have := relEntropy_iConvexComb_le (σ t) (p := W)
    (x := fun _ => (r.iConvexComb σ).iConvexComb W) fun x hx _ => weights_iConvexComb_pos <|
      Finsupp.mem_support_iff.mpr (weights_iConvexComb_pos ht
        (((σ t).weights_nonneg x).lt_of_ne' (Finsupp.mem_support_iff.mp hx))).ne'
  rwa [iConvexComb_const] at this

section Finite

variable [Finite X]

/-- Mutual information is continuous in the law of the input and the channel together. -/
theorem continuous_mutualInfo {T : Type*} [TopologicalSpace T] {W : T → Experiment X Y}
    {p : T → StdSimplex ℝ X} (hW : ∀ x y, Continuous fun t => (W t x).weights y)
    (hp : ∀ x, Continuous fun t => (p t).weights x) :
    Continuous fun t => (W t).mutualInfo (p t) := by
  let := Fintype.ofFinite X
  simp only [mutualInfo_eq_sub, weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
  refine (continuous_finsetSum _ fun x _ => (hp x).mul (continuous_finsetSum _ fun y _ =>
    continuous_mul_log.comp (hW x y))).sub (continuous_finsetSum _ fun y _ =>
      continuous_mul_log.comp (continuous_finsetSum _ fun x _ => (hp x).mul (hW x y)))

/-- For a fixed channel, mutual information is continuous in the law of the input. -/
theorem continuous_mutualInfo_right : Continuous W.mutualInfo :=
  continuous_mutualInfo (fun _ _ => continuous_const) (StdSimplex.continuous_weights_apply ℝ)

/-- Some law of the input attains the capacity. -/
theorem exists_mutualInfo_eq_capacity [Nonempty X] : ∃ p, W.mutualInfo p = W.capacity := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    W.continuous_mutualInfo_right.continuousOn
  exact ⟨p, le_antisymm (W.mutualInfo_le_capacity p) (ciSup_le fun q => hp (Set.mem_univ q))⟩

end Finite

end

end GameTheoryLib.Experiment
