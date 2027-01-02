module

public import GameTheoryLib.Information.Communication.KernelCheapTalk
public import GameTheoryLib.Information.Communication.UniformPartition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import GameTheoryLib.MathlibExtras.IntervalSquaredLoss
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Interval.Set.Union

/-!
# Uniform quadratic cheap talk

We characterize equilibria with a deterministic interval encoder of positive
bin lengths. Every Markov receiver matching the midpoint rule's loss must
use that rule. Deviations range over all Markov kernels. The source law is
atomless, so boundary assignments do not affect risk.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open MathlibExtras MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Uniform probability on the unit interval as a law on the real line. -/
@[expose]
noncomputable def uniformPrior : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniformPrior :=
  ⟨by simp [uniformPrior, Real.volume_Ioc]⟩

namespace IntervalPartition

variable {n : ℕ} (P : IntervalPartition n) {b : ℝ}

/-- The half-open cell of a message. The lower endpoint goes to the previous bin. -/
@[expose]
def bin (i : Fin n) : Set ℝ := Ioc (P.cut i) (P.cut (i.val + 1))

/-- The bins exhaust the unit interval up to the null left endpoint. -/
theorem iUnion_bin : ⋃ i, P.bin i = Ioc 0 1 := by
  refine Subset.antisymm (iUnion_subset fun i => Ioc_subset_Ioc ?_ ?_) ?_
  · rw [← P.zero]
    exact P.strictMonoOn_cut.monotoneOn (Nat.zero_le n) i.isLt.le (Nat.zero_le _)
  · rw [← P.one]
    exact P.strictMonoOn_cut.monotoneOn i.isLt (mem_Iic.mpr le_rfl) i.isLt
  · intro x hx
    rw [← P.zero, ← P.one] at hx
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n P.cut hx)
    exact mem_iUnion.mpr ⟨⟨i, Finset.mem_range.mp hi⟩, h⟩

private theorem disjoint_of_lt {i j : Fin n} (h : i < j) : Disjoint (P.bin i) (P.bin j) :=
  Ioc_disjoint_Ioc_of_le (P.strictMonoOn_cut.monotoneOn
    (show i.val + 1 ∈ Iic n from i.isLt) (show j.val ∈ Iic n from j.isLt.le) h)

/-- Each realized source value belongs to at most one half-open bin. -/
theorem pairwiseDisjoint_bin : Pairwise (Function.onFun Disjoint P.bin) := by
  intro i j hij
  rcases hij.lt_or_gt with h | h
  · exact P.disjoint_of_lt h
  · exact (P.disjoint_of_lt h).symm

/-- Send the index of the containing bin, using the first message outside their union. -/
@[expose]
noncomputable def encode (x : ℝ) : Fin n := by
  classical
  exact if h : ∃ i, x ∈ P.bin i then h.choose else ⟨0, P.pos⟩

/-- The encoder is constant on each of its bins. -/
theorem encode_eq {x : ℝ} {i : Fin n} (hx : x ∈ P.bin i) : P.encode x = i := by
  have h : ∃ j, x ∈ P.bin j := ⟨i, hx⟩
  rw [encode, dite_eq_left h]
  exact Classical.byContradiction fun hne =>
    Set.disjoint_left.mp (P.pairwiseDisjoint_bin hne) h.choose_spec hx

/-- The encoder has measurable message fibers. -/
theorem measurable_encode : Measurable P.encode := by
  classical
  apply measurable_to_countable'
  intro i
  have h : P.encode ⁻¹' {i} = P.bin i ∪ ((⋃ j, P.bin j)ᶜ ∩ {x | (⟨0, P.pos⟩ : Fin n) = i}) := by
    ext x
    by_cases hx : ∃ j, x ∈ P.bin j
    · obtain ⟨j, hj⟩ := hx
      simp only [mem_preimage, mem_singleton_iff, P.encode_eq hj, mem_union, mem_inter_iff,
        mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq]
      exact ⟨fun h => Or.inl (h ▸ hj), fun h =>
        h.elim (fun hi => (P.encode_eq hj).symm.trans (P.encode_eq hi))
          (fun h => (h.1 j hj).elim)⟩
    · simp [encode, not_exists.mp hx]
  rw [h, iUnion_bin]
  refine measurableSet_Ioc.union (measurableSet_Ioc.compl.inter ?_)
  by_cases hi : (⟨0, P.pos⟩ : Fin n) = i <;> simp [hi]

/-- The policy kernel of a deterministic interval encoder. -/
@[expose]
noncomputable def encoder : Kernel ℝ (Fin n) :=
  Kernel.deterministic P.encode P.measurable_encode

instance : IsMarkovKernel P.encoder := by unfold encoder; infer_instance

/-- The deterministic response kernel for a vector of real actions. -/
@[expose]
noncomputable def decoder (g : Fin n → ℝ) : Kernel (Fin n) ℝ :=
  Kernel.deterministic g (measurable_of_countable g)

instance (g : Fin n → ℝ) : IsMarkovKernel (decoder g) := by unfold decoder; infer_instance

private theorem split_prior : uniformPrior = Measure.sum (fun i => volume.restrict (P.bin i)) := by
  rw [uniformPrior, ← P.iUnion_bin]
  exact Measure.restrict_iUnion P.pairwiseDisjoint_bin fun _ => measurableSet_Ioc

private theorem ae_encode (i : Fin n) :
    ∀ᵐ x ∂volume.restrict (P.bin i), P.encode x = i :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => P.encode_eq hx

/-- Length of the indicated bin. -/
@[expose]
noncomputable def width (i : Fin n) : ℝ := P.cut (i.val + 1) - P.cut i

/-- Every message has positive probability. -/
theorem width_pos (i : Fin n) : 0 < P.width i := sub_pos.mpr (P.step _ i.isLt)

/-- The bin lengths sum to the mass of the prior. -/
theorem sum_width : ∑ i, P.width i = 1 := by
  unfold width
  rw [Fin.sum_univ_eq_sum_range (fun i => P.cut (i + 1) - P.cut i),
    Finset.sum_range_sub, P.zero, P.one, sub_zero]

/-- Integrated squared error at the midpoint rule. -/
@[expose]
noncomputable def distortion : ℝ := ∑ i, P.width i ^ 3 / 12

/-- Integrated squared error is nonnegative. -/
theorem distortion_nonneg : 0 ≤ P.distortion := by
  apply Finset.sum_nonneg
  intro i _
  have := P.width_pos i
  positivity

/-- Expected squared loss for any deterministic real replies, with the bias added to
the state. This includes the receiver's objective by setting the bias to zero. -/
theorem senderRisk (b : ℝ) (g : Fin n → ℝ) :
    kernelRisk uniformPrior P.encoder (decoder g) 0 (quadratic id b).senderPayoff =
      ENNReal.ofReal (P.distortion + ∑ i, P.width i * (P.midpoint i + b - g i) ^ 2) := by
  rw [encoder, kernelRisk_eq_tsum _ _ _ _ P.split_prior P.ae_encode, tsum_fintype,
    distortion, ← Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [decoder, Kernel.lintegral_deterministic, quadratic, quadraticOn, id_eq,
      Real.norm_eq_abs, sq_abs, zero_sub, neg_neg, bin]
    rw [show (fun x : ℝ => ENNReal.ofReal ((x + b - g i) ^ 2)) =
        fun x => ENNReal.ofReal ((x - (g i - b)) ^ 2) by
          ext x
          rw [sub_sub_eq_add_sub],
      lintegral_Ioc_sub_sq (P.step _ i.isLt).le]
    simp only [width, midpoint, sub_sub_eq_add_sub]
  · intro i _
    have := P.width_pos i
    positivity

/-- For a Markov receiver the excess over the midpoint loss is the sum of
the mean squared deviations from each midpoint, weighted by bin mass.
This identity also applies to receiver kernels with infinite loss. -/
theorem receiverRisk_kernel (b : ℝ) (ρ : Kernel (Fin n) ℝ) [IsMarkovKernel ρ] :
    kernelRisk uniformPrior P.encoder ρ 0 (quadratic id b).receiverPayoff =
      ENNReal.ofReal P.distortion +
        ∑ i, ∫⁻ a, ENNReal.ofReal (P.width i * (P.midpoint i - a) ^ 2) ∂ρ i := by
  have hw (i : Fin n) : 0 ≤ P.width i ^ 3 / 12 := by
    have := P.width_pos i
    positivity
  rw [encoder, kernelRisk_eq_tsum _ _ _ _ P.split_prior P.ae_encode, tsum_fintype,
    distortion, ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [quadratic, quadraticOn, id_eq, Real.norm_eq_abs, sq_abs, zero_sub, neg_neg]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have he (a : ℝ) : (∫⁻ x in P.bin i, ENNReal.ofReal ((x - a) ^ 2)) =
      ENNReal.ofReal (P.width i ^ 3 / 12) +
        ENNReal.ofReal (P.width i * (P.midpoint i - a) ^ 2) := by
    rw [bin, lintegral_Ioc_sub_sq (P.step _ i.isLt).le]
    exact ENNReal.ofReal_add (hw i) (mul_nonneg (P.width_pos i).le (sq_nonneg _))
  simp only [he, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- Any departure from midpoint replies adds the squared errors weighted by bin mass. -/
theorem receiverRisk (g : Fin n → ℝ) :
    kernelRisk uniformPrior P.encoder (decoder g) 0 (quadratic id b).receiverPayoff =
      ENNReal.ofReal (P.distortion + ∑ i, P.width i * (P.midpoint i - g i) ^ 2) := by
  simpa only [quadratic, quadraticOn, add_zero] using P.senderRisk 0 g

/-- The receiver's loss under the centroid rule is the sum of cubed widths over twelve. -/
theorem receiverRisk_midpoint (b : ℝ) :
    kernelRisk uniformPrior P.encoder (decoder P.midpoint) 0 (quadratic id b).receiverPayoff =
      ENNReal.ofReal P.distortion := by
  simp [receiverRisk]

/-- At the centroid rule the sender pays exactly the squared bias in addition to
the receiver's loss, even without sender optimality.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, p. 674, calculation after (18.5). -/
theorem senderRisk_midpoint (b : ℝ) :
    kernelRisk uniformPrior P.encoder (decoder P.midpoint) 0 (quadratic id b).senderPayoff =
      ENNReal.ofReal (P.distortion + b ^ 2) := by
  simp [senderRisk, ← Finset.sum_mul, sum_width]

variable {P}

/-- The only Markov receiver matching or improving on the midpoint rule is the
midpoint rule itself. Every bin has positive mass. Sender optimality is unnecessary. -/
theorem eq_decoder_midpoint_of_le {ρ : Kernel (Fin n) ℝ} [IsMarkovKernel ρ]
    (h : kernelRisk uniformPrior P.encoder ρ 0 (quadratic id b).receiverPayoff ≤
      kernelRisk uniformPrior P.encoder (decoder P.midpoint) 0 (quadratic id b).receiverPayoff) :
    ρ = decoder P.midpoint := by
  rw [P.receiverRisk_kernel, P.receiverRisk_midpoint] at h
  have hz : (∑ i, ∫⁻ a, ENNReal.ofReal (P.width i * (P.midpoint i - a) ^ 2) ∂ρ i) = 0 := by
    apply le_antisymm _ bot_le
    apply (ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := P.distortion))).mp
    simpa using h
  ext1 i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => bot_le).mp hz i (Finset.mem_univ i)
  have hae : ∀ᵐ a ∂ρ i, a = P.midpoint i := by
    rw [lintegral_eq_zero_iff (by fun_prop)] at hi
    filter_upwards [hi] with a ha
    by_contra hne
    exact (ENNReal.ofReal_pos.mpr (mul_pos (P.width_pos i)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))))).ne' ha
  have he : (ρ i).map id = (ρ i).map (fun _ => P.midpoint i) := Measure.map_congr hae
  simpa only [decoder, Kernel.deterministic_apply, Measure.map_id, Measure.map_const,
    measure_univ, one_smul] using he

/-- Every deterministic equilibrium reply to a positive-length interval partition
must use the midpoint of each bin. All messages are reached. -/
theorem eq_midpoint_of_equilibrium {g : Fin n → ℝ}
    (h : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder (decoder g) 0 0) :
    g = P.midpoint := by
  have he := eq_decoder_midpoint_of_le (h.receiver (decoder P.midpoint) inferInstance)
  funext i
  exact dirac_eq_dirac_iff.mp (congrArg (fun κ : Kernel (Fin n) ℝ => κ i) he)

/-- A sender best response against midpoint actions forces indifference at every
internal cut. Continuous payoff comparisons extend to both ends of each bin. -/
theorem hasIndifferentCuts_of_equilibrium
    (h : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder
      (decoder P.midpoint) 0 0) : P.HasIndifferentCuts b := by
  apply P.hasIndifferentCuts_iff_prefer.mpr
  intro i x hx j
  let u (k : Fin n) (y : ℝ) := (quadratic id b).senderPayoff y (P.midpoint k)
  have hc (k : Fin n) : Continuous (u k) := by
    unfold u quadratic quadraticOn
    fun_prop
  have hle := h.ae_prefer j
  have hsub : P.bin i ⊆ Ioc 0 1 := P.iUnion_bin ▸ subset_iUnion P.bin i
  have heq : (fun y => max (u j y) (u i y)) =ᵐ[volume.restrict (P.bin i)] u i := by
    filter_upwards [P.ae_encode i, ae_restrict_of_ae_restrict_of_subset hsub hle] with y hy h'
    rw [hy] at h'
    exact max_eq_right h'
  rw [bin, restrict_Ioc_eq_restrict_Icc] at heq
  exact max_eq_right_iff.mp
    (Measure.eqOn_Icc_of_ae_eq volume (P.step _ i.isLt).ne heq ((hc j).max (hc i)).continuousOn
      (hc i).continuousOn hx)

/-- Indifference and midpoint replies suffice even against randomized kernels with
arbitrary action support. -/
theorem HasIndifferentCuts.equilibrium (h : P.HasIndifferentCuts b) :
    (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder
      (decoder P.midpoint) 0 0 := by
  apply isKernelCheapTalkEquilibrium_deterministic P.measurable_encode
    (measurable_of_countable P.midpoint) _ _ _ _ _ _ P.split_prior P.ae_encode
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := 0) (b := 1))] with x hx
    rw [← P.iUnion_bin] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [P.encode_eq hi]
    exact (P.hasIndifferentCuts_iff_prefer.mp h) i x ⟨hi.1.le, hi.2⟩
  · intro i a
    simp only [quadratic, quadraticOn, Real.norm_eq_abs, id_eq, sq_abs, zero_sub, neg_neg]
    exact lintegral_Ioc_sub_midpoint_sq_le a
  · simp only [quadratic, quadraticOn]
    fun_prop
  · simp only [quadratic, quadraticOn]
    fun_prop
  · exact ae_of_all _ fun _ _ => neg_nonpos.mpr (sq_nonneg _)
  · exact ae_of_all _ fun _ _ => neg_nonpos.mpr (sq_nonneg _)
  · exact ne_of_eq_of_ne (P.senderRisk_midpoint b) ENNReal.ofReal_ne_top
  · exact ne_of_eq_of_ne (P.receiverRisk_midpoint b) ENNReal.ofReal_ne_top

/-- An arbitrary Markov receiver in equilibrium must play the midpoint of each
bin with probability one. For each count the ordered cut positions are unique.
Yüksel & Başar attribute the uniform model to Crawford & Sobel (1982).

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, Theorem 18.2.13, interval encoders with reversed bias. -/
theorem equilibrium_iff_kernel (P : IntervalPartition n) (b : ℝ) (ρ : Kernel (Fin n) ℝ)
    [IsMarkovKernel ρ] :
    (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder ρ 0 0 ↔
      ρ = decoder P.midpoint ∧ ∀ i ≤ n, P.cut i = uniformCut b n i := by
  rw [← P.hasIndifferentCuts_iff_cut]
  constructor
  · intro h
    obtain rfl := eq_decoder_midpoint_of_le (h.receiver (decoder P.midpoint) inferInstance)
    exact ⟨rfl, hasIndifferentCuts_of_equilibrium h⟩
  · rintro ⟨rfl, h⟩
    exact h.equilibrium

/-- Characterization among positive-length interval encoders and deterministic real
replies. For each bin count the ordered cut positions and replies are unique.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, Theorem 18.2.13, interval profiles and reversed bias. -/
theorem equilibrium_iff (P : IntervalPartition n) (b : ℝ) (g : Fin n → ℝ) :
    (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder (decoder g) 0 0 ↔
      g = P.midpoint ∧ ∀ i ≤ n, P.cut i = uniformCut b n i := by
  rw [← P.hasIndifferentCuts_iff_cut]
  constructor
  · intro h
    obtain rfl := eq_midpoint_of_equilibrium h
    exact ⟨rfl, hasIndifferentCuts_of_equilibrium h⟩
  · rintro ⟨rfl, h⟩
    exact h.equilibrium

end IntervalPartition

open IntervalPartition

/-- The canonical cuts and midpoint decoder implement an equilibrium whenever
the strict feasibility bound holds. -/
theorem uniformPartition_equilibrium {n : ℕ} (hn : 0 < n) {b : ℝ}
    (hb : 2 * |b| * n * ((n : ℝ) - 1) < 1) :
    (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior (uniformPartition hn hb).encoder
      (decoder (uniformPartition hn hb).midpoint) 0 0 :=
  ((uniformPartition hn hb).equilibrium_iff b _).mpr ⟨rfl, fun _ _ => rfl⟩

/-- Sharp bin-count test for uniform interval equilibria with deterministic replies.
This avoids rounding and division by the bias, and includes the case of aligned interests.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, Theorem 18.2.13, positive-length ordered intervals. -/
theorem exists_uniform_equilibrium_iff {n : ℕ} (hn : 0 < n) (b : ℝ) :
    (∃ (P : IntervalPartition n) (g : Fin n → ℝ),
      (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder (decoder g) 0 0) ↔
        2 * |b| * n * ((n : ℝ) - 1) < 1 := by
  constructor
  · rintro ⟨P, g, h⟩
    have hc := ((P.equilibrium_iff b g).mp h).2
    apply (uniformCut_strict_iff hn b).mp
    intro i hi
    rw [← hc i hi.le, ← hc _ hi]
    exact P.step i hi
  · intro hb
    exact ⟨uniformPartition hn hb, _, uniformPartition_equilibrium hn hb⟩

/-- Randomized receiver policies allow exactly the same positive bin counts.
The sender's encoder is an ordered partition into intervals of positive length. -/
theorem exists_uniform_kernel_equilibrium_iff {n : ℕ} (hn : 0 < n) (b : ℝ) :
    (∃ (P : IntervalPartition n) (ρ : Kernel (Fin n) ℝ) (_ : IsMarkovKernel ρ),
      (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder ρ 0 0) ↔
        2 * |b| * n * ((n : ℝ) - 1) < 1 := by
  rw [← exists_uniform_equilibrium_iff hn b]
  constructor
  · rintro ⟨P, ρ, hρ, h⟩
    obtain rfl := eq_decoder_midpoint_of_le (h.receiver (decoder P.midpoint) inferInstance)
    exact ⟨P, P.midpoint, h⟩
  · rintro ⟨P, g, h⟩
    exact ⟨P, decoder g, inferInstance, h⟩

/-- Two positive-length bins are possible precisely below a quarter in absolute bias.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, Theorem 18.2.13. -/
theorem exists_two_bin_equilibrium_iff (b : ℝ) :
    (∃ (P : IntervalPartition 2) (g : Fin 2 → ℝ),
      (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder (decoder g) 0 0) ↔
        |b| < 1 / 4 := by
  rw [exists_uniform_equilibrium_iff (by decide)]
  norm_num
  constructor <;> intro h <;> linarith

end

end GameTheoryLib.SenderReceiverGame
