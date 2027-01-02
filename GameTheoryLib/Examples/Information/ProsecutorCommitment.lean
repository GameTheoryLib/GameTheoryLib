module

public import GameTheoryLib.Examples.Information.Prosecutor
public import GameTheoryLib.Information.Communication.CommitmentComparison

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A persuasion supremum without a pessimistic equilibrium

In the prosecutor game, a judge who acquits at indifference requires strictly
more than half posterior guilt probability to convict. The prosecutor can come
arbitrarily close to the optimistic value by slightly reducing false accusations.
All policies and randomized best replies are allowed in the nonattainment proof.
-/

namespace GameTheoryLib.Examples.Prosecutor

public section

open Convexity MathlibExtras SenderReceiverGame

variable (μ : StdSimplex ℝ (Fin 2)) {M : Type*}

/-- An adverse judge convicts only above the threshold, excluding equality. -/
theorem senderValueFor_pessimistic_eq :
    game.senderValueFor .pessimistic μ = if 1 / 2 < μ.weights 1 then 1 else 0 := by
  have hμ : μ.weights 0 + μ.weights 1 = 1 := by simp [← Fin.sum_univ_two]
  obtain ⟨a, ha, he⟩ := game.exists_isBestResponse_eq_senderValueFor .pessimistic μ
  have hs (b : Fin 2) :
      (μ.iConvexComb fun ω => game.senderPayoff ω b) = if b = 1 then 1 else 0 :=
    iConvexComb_const μ _
  split_ifs with h
  · have hb := ha 1
    rw [receiver_eq, receiver_eq] at hb
    have : a = 1 := by
      fin_cases a
      · change μ.weights 1 ≤ μ.weights 0 at hb
        linarith
      · rfl
    rw [← he, hs, this, ite_eq_left rfl]
  · have hb : game.IsBestResponse μ 0 := by
      intro b
      rw [receiver_eq, receiver_eq]
      fin_cases b
      · exact le_rfl
      · change μ.weights 1 ≤ μ.weights 0
        linarith
    refine le_antisymm ((game.senderValueFor_pessimistic_le hb).trans_eq ?_) ?_
    · rw [hs, ite_eq_right zero_ne_one]
    · rw [← he, hs]
      split <;> norm_num

/-- No investigation attains twice a positive prior guilt probability under
pessimism, for any alphabet or randomized reply. -/
theorem lt_twice_of_mem_pessimistic (hp : 0 < μ.weights 1) {v : ℝ}
    (hv : v ∈ game.commitmentPayoffs μ M .pessimistic) : v < 2 * μ.weights 1 := by
  obtain ⟨τ, q, ht, rfl⟩ := game.mem_commitmentPayoffs_iff.mp hv
  have hb (m : M) : game.senderValueFor .pessimistic (q m) ≤ 2 * (q m).weights 1 := by
    rw [senderValueFor_pessimistic_eq]
    split <;> linarith [(q m).weights_nonneg 1]
  have hμ : (τ.iConvexComb fun m => (q m).weights 1) = μ.weights 1 := by
    rw [← weights_iConvexComb_apply, ht]
  rw [← hμ, ← iConvexComb_const_mul]
  refine (iConvexComb_mono fun m _ => hb m).lt_of_ne ?_
  intro he
  have he' := (iConvexComb_eq_iff_of_le τ (fun m _ => hb m)).mp he
  have hz : (τ.iConvexComb fun m => (q m).weights 1) = 0 := by
    refine Eq.trans ?_ (iConvexComb_const τ 0)
    refine iConvexComb_congr fun m hm => ?_
    have h := he' m (Finsupp.mem_support_iff.mpr hm)
    rw [senderValueFor_pessimistic_eq] at h
    split at h <;> linarith
  exact hp.ne (hz.symm.trans hμ)

/-- If some innocents escape accusation and false accusations have less mass
than true accusations, both verdicts are strictly optimal at their messages. -/
theorem isReceiverBestResponse_investigationAt_iff {t : ℝ} (ht : 0 ≤ t)
    (ht₀ : t < μ.weights 0) (ht₁ : t < μ.weights 1) {ρ : Experiment (Fin 2) (Fin 2)} :
    game.IsReceiverBestResponse μ (investigationAt μ t ht ht₀.le) ρ ↔ ρ = .deterministic id := by
  have h₀ : 0 < μ.weights 0 := ht.trans_lt ht₀
  apply game.isReceiverBestResponse_iff_of_strict
  intro m a hne
  simp only [iConvexComb_eq_univ_sum μ, Fin.sum_univ_two, investigationAt]
  fin_cases m <;> fin_cases a <;> first | exact (hne rfl).elim | simp [game, StdSimplex.duple]
  all_goals field_simp
  all_goals linarith

/-- Every payoff between truthful conviction probability and twice that
probability, excluding the upper endpoint, is feasible under either rule. -/
theorem add_mem_commitmentPayoffs (e : Fin 2 ↪ M) (hp : μ.weights 1 ≤ 1 / 2)
    {t : ℝ} (ht : 0 ≤ t) (hlt : t < μ.weights 1) (rule : TieBreaking) :
    t + μ.weights 1 ∈ game.commitmentPayoffs μ M rule := by
  have hμ : μ.weights 0 + μ.weights 1 = 1 := by simp [← Fin.sum_univ_two]
  have ht₀ : t < μ.weights 0 := by linarith
  let σ := investigationAt μ t ht ht₀.le
  have hu : ∃! ρ, (game.policyGame μ (Fin 2)).IsFollowerBestResponse σ ρ := by
    simp only [isFollowerBestResponse_policyGame_iff, σ,
      isReceiverBestResponse_investigationAt_iff μ ht ht₀ hlt]
    exact existsUnique_eq
  have h : (game.policyGame μ (Fin 2)).IsFollowerBestResponse σ (.deterministic id) :=
    (isReceiverBestResponse_investigationAt_iff μ ht ht₀ hlt).mpr rfl
  apply game.commitmentPayoffs_mono μ rule e
  refine ⟨σ, _, h.isStackelbergResponse hu rule, ?_⟩
  rw [senderPolicyPayoff_deterministic]
  exact expectedSenderPayoff_investigationAt μ ht ht₀.le

private noncomputable def enoughMessages (e : Fin 2 ↪ M) :
    Fin (min μ.weights.support.card (Nat.card (Fin 2))) ↪ M :=
  (Fin.castLEEmb ((min_le_right _ _).trans (by simp))).trans e

/-- Two messages suffice for an optimistic policy equilibrium at the optimal
investigation of the prosecutor game. -/
theorem isStackelbergEquilibrium_investigation (hp : μ.weights 1 ≤ 1 / 2) :
    (game.policyGame μ (Fin 2)).IsStackelbergEquilibrium .optimistic
      (investigation μ hp) (.deterministic id) := by
  apply (game.isStackelbergEquilibrium_iff_eq_concaveEnvelope
    (enoughMessages μ (Function.Embedding.refl _))).mpr
  refine ⟨game.isReceiverBestResponse_deterministic_iff.mpr (isOptimalRule_investigation μ hp), ?_⟩
  rw [senderPolicyPayoff_deterministic]
  exact (expectedSenderPayoff_investigation μ hp).trans (concaveEnvelope_eq μ hp).symm

/-- The optimistic commitment value with at least two messages. -/
theorem optimistic_commitmentValue_eq (e : Fin 2 ↪ M) (hp : μ.weights 1 ≤ 1 / 2) :
    game.commitmentValue μ M .optimistic = 2 * μ.weights 1 := by
  rw [game.commitmentValue_eq_concaveEnvelope (enoughMessages μ e)]
  exact concaveEnvelope_eq μ hp

/-- Under adverse ties the same supremum is approached with strict verdicts.
This includes the boundary prior of one half. -/
theorem pessimistic_commitmentValue_eq (e : Fin 2 ↪ M) (hp : 0 < μ.weights 1)
    (hu : μ.weights 1 ≤ 1 / 2) :
    game.commitmentValue μ M .pessimistic = 2 * μ.weights 1 := by
  have : Nonempty M := ⟨e 0⟩
  refine (game.pessimistic_commitmentValue_le_optimistic μ M).trans_eq
    (optimistic_commitmentValue_eq μ e hu) |>.antisymm ?_
  by_contra! h
  obtain ⟨t, ht, hlt⟩ := exists_between (max_lt hp
    (show game.commitmentValue μ M .pessimistic - μ.weights 1 < μ.weights 1 by linarith))
  obtain ⟨σ, ρ, hr, he⟩ := add_mem_commitmentPayoffs μ e hu (le_max_left _ _ |>.trans ht.le)
    hlt .pessimistic
  have hv := game.senderPolicyPayoff_le_commitmentValue hr
  rw [he] at hv
  exact (lt_of_le_of_lt (le_max_right _ _) ht).not_ge (le_sub_iff_add_le.mpr hv)

/-- Even with binary states and actions, no policy equilibrium need exist
under pessimistic tie breaking. Enlarging the alphabet does not help. -/
theorem not_exists_isStackelbergEquilibrium_pessimistic (e : Fin 2 ↪ M)
    (hp : 0 < μ.weights 1) (hu : μ.weights 1 ≤ 1 / 2) :
    ¬ ∃ σ ρ, (game.policyGame μ M).IsStackelbergEquilibrium .pessimistic σ ρ := by
  rw [game.exists_isStackelbergEquilibrium_policyGame_iff,
    pessimistic_commitmentValue_eq μ e hp hu]
  exact fun hv => (lt_twice_of_mem_pessimistic μ hp hv).false

/-- With guilt less likely than innocence, the judge always acquits on path
in cheap talk. The innocent type could imitate any more successful guilty type. -/
theorem senderPolicyPayoff_eq_zero_of_isCheapTalkEquilibrium (hp : μ.weights 1 < 1 / 2)
    {σ : Experiment (Fin 2) M} {ρ : Experiment M (Fin 2)}
    (h : game.IsCheapTalkEquilibrium μ σ ρ) :
    game.senderPolicyPayoff μ σ ρ = 0 := by
  have hμ : μ.weights 0 + μ.weights 1 = 1 := by simp [← Fin.sum_univ_two]
  have h₀ : 0 ∈ μ.weights.support :=
    Finsupp.mem_support_iff.mpr (by linarith)
  have hs := (game.isSenderBestResponse_iff_interim.mp h.1) 0 h₀ (σ 1)
  have hr := h.2.isOptimalRule 1 0
  let P := σ.postprocess ρ
  simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_two] at hs hr
  have hs' : (P 1).weights 1 ≤ (P 0).weights 1 := by
    simpa [game, P, Experiment.postprocess] using hs
  have hr' : μ.weights 0 * (P 0).weights 1 ≤ μ.weights 1 * (P 1).weights 1 := by
    simpa [game, P] using hr
  have hz : (P 0).weights 1 = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) ((P 0).weights_nonneg _)
    exact (mul_lt_mul_of_pos_right (show μ.weights 1 < μ.weights 0 by linarith) hpos).not_ge
      (hr'.trans (mul_le_mul_of_nonneg_left hs' (μ.weights_nonneg _)))
  have hz' := (hs'.trans_eq hz).antisymm ((P 1).weights_nonneg _)
  change (μ.iConvexComb fun ω => (P ω).iConvexComb (game.senderPayoff ω)) = 0
  simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
  simp [game, hz, hz']

/-- The gap between optimal commitment and optimal cheap talk is exactly twice
the prior guilt probability, for any alphabet with at least two messages. -/
theorem commitment_gap_eq (e : Fin 2 ↪ M) (hp : μ.weights 1 < 1 / 2) :
    game.commitmentValue μ M .optimistic - game.senderCheapTalkValue μ M = 2 * μ.weights 1 := by
  have : Nonempty M := ⟨e 0⟩
  obtain ⟨σ, ρ, h, he⟩ := game.exists_isCheapTalkEquilibrium_eq_senderCheapTalkValue μ M
  rw [optimistic_commitmentValue_eq μ e hp.le, ← he,
    senderPolicyPayoff_eq_zero_of_isCheapTalkEquilibrium μ hp h, sub_zero]

end

end GameTheoryLib.Examples.Prosecutor
