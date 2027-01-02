module

public import GameTheoryLib.Information.Communication.UniformCheapTalk
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bin counts and losses under a uniform source

For nonzero bias the strict feasibility bound yields an attained maximum count
by rounding up. Both players strictly prefer a feasible profile with more bins.
The loss comparison also holds at zero bias, when there is no finite maximum.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open IntervalPartition ProbabilityTheory

variable {n k : ℕ} {b : ℝ}

/-- The ceiling form of the sharp bin bound. At an integral root the strict
width constraint excludes the next bin count.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, Theorem 18.2.13, ordered interval profiles. -/
theorem exists_uniform_equilibrium_iff_le_ceil (hn : 0 < n) (hb : b ≠ 0) :
    (∃ (P : IntervalPartition n) (g : Fin n → ℝ),
      (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder (decoder g) 0 0) ↔
        n ≤ ⌈(Real.sqrt (1 + 2 / |b|) - 1) / 2⌉₊ := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpred (m : ℕ) : n ≤ m ↔ n - 1 < m := by omega
  rw [exists_uniform_equilibrium_iff hn, hpred, Nat.lt_ceil,
    Nat.cast_sub hn, Nat.cast_one, lt_div_iff₀ (by norm_num), lt_sub_iff_add_lt,
    Real.lt_sqrt (by linarith), ← sub_lt_iff_lt_add', lt_div_iff₀ (abs_pos.mpr hb)]
  constructor <;> intro h <;> linarith

/-- The ceiling is attained and bounds every equilibrium bin count in this class.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, Theorem 18.2.13. -/
theorem isGreatest_uniform_binCount (hb : b ≠ 0) :
    IsGreatest {n : ℕ | ∃ (P : IntervalPartition n) (g : Fin n → ℝ),
      (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder (decoder g) 0 0}
      ⌈(Real.sqrt (1 + 2 / |b|) - 1) / 2⌉₊ := by
  constructor
  · have hpos : 0 < ⌈(Real.sqrt (1 + 2 / |b|) - 1) / 2⌉₊ := by
      rw [Nat.ceil_pos]
      exact div_pos (sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by
        rw [one_pow]
        exact lt_add_of_pos_right _ (by positivity)))) (by norm_num)
    exact (exists_uniform_equilibrium_iff_le_ceil hpos hb).mpr le_rfl
  · rintro n ⟨P, g, h⟩
    exact (exists_uniform_equilibrium_iff_le_ceil P.pos hb).mp ⟨P, g, h⟩

/-- The maximal count remains sharp when receiver policies range over all Markov kernels. -/
theorem isGreatest_uniform_kernel_binCount (hb : b ≠ 0) :
    IsGreatest {n : ℕ | ∃ (P : IntervalPartition n) (ρ : Kernel (Fin n) ℝ) (_ : IsMarkovKernel ρ),
      (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder ρ 0 0}
      ⌈(Real.sqrt (1 + 2 / |b|) - 1) / 2⌉₊ := by
  obtain ⟨⟨P, g, h⟩, hmax⟩ := isGreatest_uniform_binCount hb
  refine ⟨⟨P, decoder g, inferInstance, h⟩, ?_⟩
  rintro k ⟨Q, ρ, hρ, hQ⟩
  obtain rfl := eq_decoder_midpoint_of_le (hQ.receiver (decoder Q.midpoint) inferInstance)
  exact hmax ⟨Q, Q.midpoint, hQ⟩

namespace IntervalPartition

variable {P : IntervalPartition n} {Q : IntervalPartition k}

/-- Closed form of the receiver's loss under the equilibrium boundary equations. -/
theorem HasIndifferentCuts.distortion_eq (h : P.HasIndifferentCuts b) :
    P.distortion = 1 / (12 * (n : ℝ) ^ 2) + ((n : ℝ) ^ 2 - 1) * b ^ 2 / 3 := by
  have hc := P.hasIndifferentCuts_iff_cut.mp h
  -- Telescope the loss of the first i bins using their average width.
  let w (i : ℕ) : ℝ := 1 / (n : ℝ) + 2 * b * (i - (n : ℝ))
  let D (i : ℕ) : ℝ := i * (w i ^ 3 / 12 + ((i : ℝ) ^ 2 - 1) * b ^ 2 * w i / 3)
  have he (i : Fin n) : P.width i ^ 3 / 12 = D (i.val + 1) - D i.val := by
    rw [width, hc _ i.isLt, hc _ i.isLt.le]
    unfold D w uniformCut
    push_cast
    ring
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
  rw [distortion, Finset.sum_congr rfl fun i _ => he i,
    Fin.sum_univ_eq_sum_range (fun i => D (i + 1) - D i), Finset.sum_range_sub]
  simp only [D, w, sub_self, mul_zero, add_zero, Nat.cast_zero, zero_mul, sub_zero]
  field_simp

/-- More equilibrium bins strictly lower receiver loss. The two bin counts can be
nonconsecutive, and the sender bias can vanish. -/
theorem HasIndifferentCuts.distortion_lt (h : P.HasIndifferentCuts b)
    (hQ : Q.HasIndifferentCuts b) (hkn : k < n) : P.distortion < Q.distortion := by
  have hn : (0 : ℝ) < n := by exact_mod_cast P.pos
  have hk : (0 : ℝ) < k := by exact_mod_cast Q.pos
  have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hfeas := (exists_uniform_equilibrium_iff P.pos b).mp ⟨P, _, h.equilibrium⟩
  have hsmall : 2 * |b| * n * (k : ℝ) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hfeas
  have hsq := pow_lt_pow_left₀ hsmall (by positivity) (show (2 : ℕ) ≠ 0 by decide)
  rw [mul_pow, mul_pow, mul_pow, sq_abs] at hsq
  have hgap := mul_pos (sub_pos.mpr (pow_lt_pow_left₀ (show (k : ℝ) < n by linarith)
    hk.le (show (2 : ℕ) ≠ 0 by decide))) (sub_pos.mpr hsq)
  rw [h.distortion_eq, hQ.distortion_eq]
  field_simp
  linarith

/-- Both players prefer a larger feasible number of bins under the same bias.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, Theorem 18.2.13, comparison of interval equilibria. -/
theorem risk_lt_of_more_bins_kernel {ρ : Kernel (Fin n) ℝ} {τ : Kernel (Fin k) ℝ}
    [IsMarkovKernel ρ] [IsMarkovKernel τ]
    (hP : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder ρ 0 0)
    (hQ : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior Q.encoder τ 0 0)
    (hkn : k < n) :
    kernelRisk uniformPrior P.encoder ρ 0 (quadratic id b).senderPayoff <
      kernelRisk uniformPrior Q.encoder τ 0 (quadratic id b).senderPayoff ∧
    kernelRisk uniformPrior P.encoder ρ 0 (quadratic id b).receiverPayoff <
      kernelRisk uniformPrior Q.encoder τ 0 (quadratic id b).receiverPayoff := by
  obtain rfl := eq_decoder_midpoint_of_le (hP.receiver (decoder P.midpoint) inferInstance)
  obtain rfl := eq_decoder_midpoint_of_le (hQ.receiver (decoder Q.midpoint) inferInstance)
  have hlt := (hasIndifferentCuts_of_equilibrium hP).distortion_lt
    (hasIndifferentCuts_of_equilibrium hQ) hkn
  rw [P.senderRisk_midpoint, Q.senderRisk_midpoint, P.receiverRisk_midpoint,
    Q.receiverRisk_midpoint]
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (add_nonneg P.distortion_nonneg (sq_nonneg _))).mpr (add_lt_add_left hlt _),
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg P.distortion_nonneg).mpr hlt⟩

/-- Strict loss comparison specialized to deterministic receiver policies. -/
theorem risk_lt_of_more_bins {g : Fin n → ℝ} {f : Fin k → ℝ}
    (hP : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior P.encoder (decoder g) 0 0)
    (hQ : (quadratic id b).IsKernelCheapTalkEquilibrium uniformPrior Q.encoder (decoder f) 0 0)
    (hkn : k < n) :
    kernelRisk uniformPrior P.encoder (decoder g) 0 (quadratic id b).senderPayoff <
      kernelRisk uniformPrior Q.encoder (decoder f) 0 (quadratic id b).senderPayoff ∧
    kernelRisk uniformPrior P.encoder (decoder g) 0 (quadratic id b).receiverPayoff <
      kernelRisk uniformPrior Q.encoder (decoder f) 0 (quadratic id b).receiverPayoff :=
  risk_lt_of_more_bins_kernel hP hQ hkn

end IntervalPartition

end

end GameTheoryLib.SenderReceiverGame
