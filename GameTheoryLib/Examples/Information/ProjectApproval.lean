module

public import GameTheoryLib.Information.Communication.LimitedPersuasion

import GameTheoryLib.MathlibExtras.RelativeEntropy
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A firm presents its projects

A firm has many projects. Each one is bad (state `0`) or good (state `1`), with probability one
half, independently of the others. The investors approve a project (action `1`) or reject it (action
`0`). They gain `1` from a good project and lose `7` from a bad one, so they approve a project only
if it is good with probability at least `7 / 8`. The firm wants as many approvals as possible.

If the firm can say anything, it gets at most `4 / 7` of its projects approved. Now it has less
time, and can use a noisy channel only a limited number of times.

* If the channel carries at most half a bit per project, no strategy gets more than `13 / 25` of the
  projects approved, whatever the number of projects.
* If the channel carries more than one bit per project, then for many projects the firm comes as
  close as it wants to `4 / 7`. The strategy uses Shannon's source and channel codes.
* With one bit for two projects, a joint message gets `1 / 3` of the projects approved. A message
  about only one of them gets `2 / 7`.

Reference: Le Treust & Tomala, *Persuasion with limited communication capacity* (2019), §1.1. For
half a bit per project they compute the limit for many projects, which is about `0.519`.
-/

namespace GameTheoryLib.Examples.ProjectApproval

public section

open Convexity MathlibExtras PersuasionGame Real Filter Topology

/-- The firm gets one for each approval. The investors gain one from a good project and lose seven
from a bad one. -/
@[expose] noncomputable def game : PersuasionGame (Fin 2) (Fin 2) where
  senderPayoff _ a := if a = 1 then 1 else 0
  receiverPayoff ω a := if a = 1 then if ω = 1 then 1 else -7 else 0

/-- The law on `{0, 1}` that gives the weight `x` to `1`. -/
@[expose] noncomputable def law (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : StdSimplex ℝ (Fin 2) :=
  .duple 0 1 (sub_nonneg.mpr h₁) h₀ (by ring)

private theorem law_zero {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : (law x h₀ h₁).weights 0 = 1 - x := by
  simp [law, StdSimplex.duple]

private theorem law_one {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : (law x h₀ h₁).weights 1 = x := by
  simp [law, StdSimplex.duple]

/-- A project is good with probability one half. -/
@[expose] noncomputable def prior : StdSimplex ℝ (Fin 2) := law (1 / 2) (by norm_num) (by norm_num)

private theorem prior_weights (ω : Fin 2) : prior.weights ω = 1 / 2 := by
  fin_cases ω
  · exact (law_zero _ _).trans (by norm_num)
  · exact law_one _ _

private theorem total (ν : StdSimplex ℝ (Fin 2)) : ν.weights 0 + ν.weights 1 = 1 := by
  simp [← Fin.sum_univ_two]

private theorem sender_eq (ν : StdSimplex ℝ (Fin 2)) (a : Fin 2) :
    (ν.iConvexComb fun ω => game.senderPayoff ω a) = if a = 1 then 1 else 0 :=
  iConvexComb_const ν _

private theorem receiver_eq (ν : StdSimplex ℝ (Fin 2)) (a : Fin 2) :
    (ν.iConvexComb fun ω => game.receiverPayoff ω a) =
      if a = 1 then ν.weights 1 - 7 * ν.weights 0 else 0 := by
  rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
  fin_cases a
  · simp [game]
  · simp [game]
    ring

/-- The investors approve a project if it is good with probability at least `7 / 8`. -/
theorem senderValue_eq (ν : StdSimplex ℝ (Fin 2)) :
    game.senderValue ν = if 7 / 8 ≤ ν.weights 1 then 1 else 0 := by
  have hν := total ν
  obtain ⟨a, hbest, ha⟩ := game.exists_isBestResponse_eq_senderValue ν
  rw [sender_eq] at ha
  split_ifs with h
  · refine le_antisymm (by rw [← ha]; split_ifs <;> norm_num) ?_
    have h₁ : game.IsBestResponse ν 1 := fun b => by
      rw [receiver_eq, receiver_eq]
      fin_cases b
      · simp
        linarith
      · exact le_rfl
    exact (sender_eq ν 1).ge.trans (game.iConvexComb_le_senderValue h₁)
  · rw [← ha, ite_eq_right]
    rintro rfl
    have := hbest 0
    rw [receiver_eq, receiver_eq] at this
    simp at this
    linarith

/-- Without any limit on communication, at most `4 / 7` of the projects are approved. -/
theorem concaveEnvelope_le : concaveEnvelope game.senderValue prior ≤ 4 / 7 := by
  refine (concaveEnvelope_le_iConvexComb (a := ![0, 8 / 7]) (fun ν => ?_) prior).trans_eq ?_
  · rw [senderValue_eq, iConvexComb_eq_univ_sum, Fin.sum_univ_two]
    have := ν.weights_nonneg 1
    split_ifs
    · simp
      linarith
    · simp [this]
  · rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two, prior_weights, prior_weights]
    norm_num

/-- The belief `1 / 9` is close to the optimal belief about the projects that are rejected. -/
private noncomputable def low : StdSimplex ℝ (Fin 2) := law (1 / 9) (by norm_num) (by norm_num)

private theorem low_pos (ω : Fin 2) : 0 < low.weights ω := by
  fin_cases ω
  · exact (law_zero _ _).symm ▸ by norm_num
  · exact (law_one _ _).symm ▸ by norm_num

/-- A belief that is high enough for an approval is far from `low`. -/
private theorem senderValue_mul_le (ν : StdSimplex ℝ (Fin 2)) :
    game.senderValue ν * (7 / 8 * log (63 / 8) + 1 / 8 * log (9 / 64)) ≤ relEntropy ν low := by
  have hν := total ν
  rw [senderValue_eq]
  split_ifs with h
  · let w : StdSimplex ℝ (Fin 2) := law (7 / 8) (by norm_num) (by norm_num)
    have hw (ω : Fin 2) : 0 < w.weights ω := by
      fin_cases ω
      · exact (law_zero _ _).symm ▸ by norm_num
      · exact (law_one _ _).symm ▸ by norm_num
    have h₁ : relEntropy ν low = relEntropy ν w +
        ∑ ω, ν.weights ω * log (w.weights ω / low.weights ω) := by
      rw [relEntropy, relEntropy, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rcases (ν.weights_nonneg ω).eq_or_lt with h | h
      · simp [← h]
      · rw [← mul_add, ← log_mul (div_pos h (hw ω)).ne' (div_pos (hw ω) (low_pos ω)).ne',
          div_mul_div_cancel₀ (hw ω).ne']
    have h₂ : log (w.weights 0 / low.weights 0) = log (9 / 64) := by
      rw [show w.weights 0 = 1 / 8 from (law_zero _ _).trans (by norm_num),
        show low.weights 0 = 8 / 9 from (law_zero _ _).trans (by norm_num)]
      norm_num
    have h₃ : log (w.weights 1 / low.weights 1) = log (63 / 8) := by
      rw [show w.weights 1 = 7 / 8 from law_one _ _, show low.weights 1 = 1 / 9 from law_one _ _]
      norm_num
    rw [h₁, Fin.sum_univ_two, h₂, h₃]
    have h₄ : 0 ≤ relEntropy ν w := relEntropy_nonneg fun ω _ => hw ω
    have h₅ : 0 ≤ (ν.weights 1 - 7 / 8) * (log (63 / 8) - log (9 / 64)) :=
      mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (log_le_log (by norm_num) (by norm_num)))
    rw [show ν.weights 0 = 1 - ν.weights 1 by linarith]
    linarith
  · rw [zero_mul]
    exact relEntropy_nonneg fun ω _ => low_pos ω

/-- With at most half a bit of information per project, at most `13 / 25` of the projects are
approved. -/
theorem limitedValue_le : game.limitedValue prior (log 2 / 2) ≤ 13 / 25 := by
  refine game.limitedValue_le (by positivity) fun τ hτ hc => ?_
  rw [entropy_sub_iConvexComb_entropy hτ (v := low) fun ω _ => low_pos ω] at hc
  have hprior : relEntropy prior low = log (9 / 4) - log 2 / 2 := by
    rw [relEntropy, Fin.sum_univ_two, prior_weights, prior_weights,
      show low.weights 0 = 8 / 9 from (law_zero _ _).trans (by norm_num),
      show low.weights 1 = 1 / 9 from law_one _ _, ← mul_add,
      ← log_mul (by norm_num) (by norm_num)]
    have h : 2 * log (9 / 4 : ℝ) = log (1 / 2 / (8 / 9) * (1 / 2 / (1 / 9))) + log 2 := by
      rw [← log_mul (by norm_num) (by norm_num), ← Nat.cast_two, ← log_pow]
      norm_num
    linarith
  have h₁ : (τ.iConvexComb game.senderValue) *
      (7 / 8 * log (63 / 8) + 1 / 8 * log (9 / 64)) ≤ log (9 / 4) := by
    rw [mul_comm, ← iConvexComb_const_mul]
    refine (iConvexComb_mono fun ν _ => (mul_comm _ _).trans_le (senderValue_mul_le ν)).trans ?_
    linarith
  -- The remaining inequality compares two integer powers.
  have h₂ : 200 * log (9 / 4 : ℝ) ≤ 13 * (7 * log (63 / 8) + log (9 / 64)) := by
    have h : log ((9 / 4 : ℝ) ^ 200) ≤ log (((63 / 8) ^ 7 * (9 / 64)) ^ 13) :=
      log_le_log (by positivity) (by norm_num)
    rw [log_pow, log_pow, log_mul (by norm_num) (by norm_num), log_pow] at h
    exact_mod_cast h
  have h₃ : 0 < log (9 / 4 : ℝ) := log_pos (by norm_num)
  have h₄ : 0 < 7 / 8 * log (63 / 8 : ℝ) + 1 / 8 * log (9 / 64) := by linarith
  refine le_of_mul_le_mul_right (h₁.trans ?_) h₄
  linarith

/-- **An upper bound for every strategy.** The firm presents `n` projects over a channel that it
uses `k` times. If the channel carries at most half a bit per project, then at most `13 / 25` of the
projects are approved on average. -/
theorem approvals_le {X Y : Type*} [Fintype Y] (W : Experiment X Y) {n k : ℕ} [NeZero n]
    (hW : k / n * capacity W ≤ log 2 / 2) (σ : Experiment (Fin n → Fin 2) (Fin k → X))
    {δ : (Fin k → Y) → Fin n → Fin 2}
    (hδ : (game.copies n).IsOptimalRule (independentProduct fun _ => prior)
      (σ.postprocess (blockChannel W k)) δ) :
    (game.copies n).expectedSenderPayoff (independentProduct fun _ => prior)
      (σ.postprocess (blockChannel W k)) δ ≤ 13 / 25 :=
  (game.expectedSenderPayoff_copies_le W σ hδ).trans <| (game.limitedValue_mono
    (mul_nonneg (by positivity) (capacity_nonneg W)) hW).trans limitedValue_le

/-- **Coding helps the firm.** If the channel carries more than one bit per project, then for many
projects the firm gets almost `4 / 7` of them approved, whichever best response the investors
choose. -/
theorem eventually_le_approvals {X Y : Type*} [Fintype Y] (W : Experiment X Y) {k : ℕ → ℕ}
    {r : ℝ} (hk : Tendsto (fun n => (k n / n : ℝ)) atTop (𝓝 r)) (hW : log 2 < r * capacity W)
    {v : ℝ} (hv : v < 4 / 7) :
    ∀ᶠ n : ℕ in atTop, ∃ σ : Experiment (Fin n → Fin 2) (Fin (k n) → X),
      ∀ δ : (Fin (k n) → Y) → Fin n → Fin 2,
        (game.copies n).IsOptimalRule (independentProduct fun _ => prior)
          (σ.postprocess (blockChannel W (k n))) δ →
        v ≤ (game.copies n).expectedSenderPayoff (independentProduct fun _ => prior)
          (σ.postprocess (blockChannel W (k n))) δ := by
  -- Recommend all good projects, and bad ones with a probability `x` just below `1 / 7`.
  obtain ⟨x, hx, hx'⟩ := exists_between (max_lt (show 2 * v - 1 < 1 / 7 by linarith)
    (show (0 : ℝ) < 1 / 7 by norm_num))
  have hx₀ : 0 ≤ x := (le_max_right _ _).trans hx.le
  have hx₁ : x ≤ 1 := by linarith
  have hxv := (le_max_left _ _).trans_lt hx
  let P : Experiment (Fin 2) (Fin 2) := ![law x hx₀ hx₁, .single 1]
  have hP : game.expectedSenderPayoff prior P id = (1 + x) / 2 := by
    simp only [expectedSenderPayoff, iConvexComb_eq_univ_sum, Fin.sum_univ_two, prior_weights, P]
    simp [game, law_one]
    ring
  have hent : entropy (prior.iConvexComb P) ≤ log 2 := by
    have h := total (prior.iConvexComb P)
    rw [entropy_eq_univ_sum, Fin.sum_univ_two,
      show (prior.iConvexComb P).weights 1 = 1 - (prior.iConvexComb P).weights 0 by linarith,
      ← binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    exact binEntropy_le_log_two
  have h := game.eventually_exists_forall_isOptimalRule (P := P) (δ := id) (fun s a ha => by
    simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_two, prior_weights, P]
    fin_cases s <;> fin_cases a <;> simp [game, law_zero, law_one] at ha ⊢ <;> linarith)
    W hk (hent.trans_lt hW) (ε := (1 + x) / 2 - v) (by linarith)
  refine h.mono fun n ⟨σ, hσ⟩ => ⟨σ, fun δ hδ => ?_⟩
  have := hσ δ hδ
  rwa [hP, sub_sub_cancel] at this

/-- One message about two projects. Say "good" if both are good, and with probability `1 / 6` if
only one is good. -/
noncomputable def jointMessage : Experiment (Fin 2 → Fin 2) (Fin 2) := fun ω =>
  if ω 0 = ω 1 then .single (ω 0) else law (1 / 6) (by norm_num) (by norm_num)

private theorem iConvexComb_two (f : (Fin 2 → Fin 2) → ℝ) :
    (independentProduct fun _ : Fin 2 => prior).iConvexComb f =
      (f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1]) / 4 := by
  rw [iConvexComb_eq_univ_sum]
  simp only [independentProduct_weights, Fin.prod_univ_two, prior_weights]
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, finTwoArrowEquiv]
  ring

/-- After the message, the investors approve both projects or neither. -/
theorem isOptimalRule_jointMessage : (game.copies 2).IsOptimalRule
    (independentProduct fun _ => prior) jointMessage fun s _ => s := by
  intro s b
  rw [iConvexComb_two, iConvexComb_two]
  generalize h₀ : b 0 = b₀
  generalize h₁ : b 1 = b₁
  fin_cases s <;> fin_cases b₀ <;> fin_cases b₁ <;>
    simp [copies, game, jointMessage, Fin.sum_univ_two, h₀, h₁, law_zero, law_one] <;> norm_num

/-- A joint message about two projects gets one third of them approved. -/
theorem expectedSenderPayoff_jointMessage : (game.copies 2).expectedSenderPayoff
    (independentProduct fun _ => prior) jointMessage (fun s _ => s) = 1 / 3 := by
  rw [expectedSenderPayoff, iConvexComb_two]
  simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
  simp [copies, game, jointMessage, law_zero, law_one]
  norm_num

end

end GameTheoryLib.Examples.ProjectApproval
