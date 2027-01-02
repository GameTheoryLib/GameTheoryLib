module

public import GameTheoryLib.Information.Communication.Persuasion

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.NormNum

/-!
# Loan approval with unbounded sender value

A broker knows the applicant's type `n : ℕ`. Approval earns the broker `n + 1`.
The bank gains one if the borrower repays (positive type) and loses one otherwise.
Rejection gives both players zero. With probability `3/4` of type zero and `1/4`
of type one, a recommendation to approve some bad loans is optimal for the broker
under favorable tie breaking. Only the two possible types enter the upper bound.
-/

namespace GameTheoryLib.Examples.LoanApproval

public section

open Convexity MathlibExtras SenderReceiverGame

/-- The broker sends a signal and the bank chooses whether to approve. -/
@[expose]
noncomputable def game : SenderReceiverGame ℕ Bool where
  senderPayoff n a := if a then n + 1 else 0
  receiverPayoff n a := if a then (if n = 0 then -1 else 1) else 0

/-- Only types zero and one have positive probability. -/
@[expose]
noncomputable def prior : StdSimplex ℝ ℕ :=
  .duple 0 1 (s := 3 / 4) (t := 1 / 4) (by norm_num) (by norm_num) (by norm_num)

/-- A bank certain of any positive type approves the loan. The resulting
broker payoffs have no finite upper bound over all beliefs. -/
theorem not_bddAbove_range_senderValue : ¬ BddAbove (Set.range game.senderValue) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have ha : game.IsBestResponse (.single (n + 1)) true := by
    intro b
    cases b <;> norm_num [game]
  refine hn.not_ge (le_trans ?_ ((game.iConvexComb_le_senderValue ha).trans (hC ⟨_, rfl⟩)))
  norm_num [game, add_assoc]

private theorem prior_average (f : ℕ → ℝ) :
    prior.iConvexComb f = 3 / 4 * f 0 + 1 / 4 * f 1 := by
  rw [prior, ← sConvexComb_map, StdSimplex.map_duple]
  exact convexCombPair_eq_sum _ _ _ _ _ _ _

/-- The support bound in this example is two, regardless of the infinite state type. -/
theorem support_prior : prior.weights.support = {0, 1} := by
  ext n
  by_cases h₀ : n = 0
  · norm_num [h₀, prior, StdSimplex.duple, Finsupp.single_apply]
  by_cases h₁ : n = 1
  · norm_num [h₁, prior, StdSimplex.duple, Finsupp.single_apply]
  simp [prior, StdSimplex.duple, h₀, h₁]

/-- Without information the bank rejects the loan. -/
theorem senderValue_prior : game.senderValue prior = 0 := by
  obtain ⟨a, ha, he⟩ := game.exists_isBestResponse_eq_senderValue prior
  have hb := ha false
  rw [← he, prior_average]
  rw [prior_average, prior_average] at hb
  cases a <;> norm_num [game] at *

/-- Recommend all good loans and one third of the bad loans for approval. -/
@[expose]
noncomputable def report : Experiment ℕ Bool := fun n =>
  if n = 0 then
    .duple false true (s := 2 / 3) (t := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  else .single true

/-- The bank breaks even on approvals and strictly prefers to follow rejections. -/
theorem isOptimalRule_report : game.IsOptimalRule prior report id := by
  intro s b
  rw [prior_average, prior_average]
  cases s <;> cases b <;> norm_num [report, game, StdSimplex.duple, Finsupp.single_apply]

/-- The broker earns three quarters with the obedient report. -/
theorem expectedSenderPayoff_report : game.expectedSenderPayoff prior report id = 3 / 4 := by
  rw [expectedSenderPayoff, prior_average]
  simp only [iConvexComb_eq_univ_sum, Fintype.sum_bool]
  norm_num [report, game, StdSimplex.duple, Finsupp.single_apply]

/-- At each feasible posterior the broker's payoff is at most three times
the probability of type one. This bound fails at beliefs certain of type two. -/
theorem senderValue_le {q : StdSimplex ℝ ℕ} (hq : q.weights.support ⊆ prior.weights.support) :
    game.senderValue q ≤ q.iConvexComb fun n => if n = 1 then 3 else 0 := by
  obtain ⟨a, ha, he⟩ := game.exists_isBestResponse_eq_senderValue q
  have hb : 0 ≤ q.iConvexComb fun n => game.receiverPayoff n a := by
    simpa only [show (fun n => game.receiverPayoff n false) = fun _ => 0 from rfl,
      iConvexComb_const] using ha false
  rw [← he]
  refine (le_add_of_nonneg_right hb).trans ?_
  rw [← iConvexComb_add]
  refine iConvexComb_mono fun n hn => ?_
  have hi := hq hn
  rw [support_prior, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> cases a <;> norm_num [game]

/-- The optimal value follows from a majorant on the prior face alone. -/
theorem concaveEnvelope_eq : concaveEnvelope game.senderValue prior = 3 / 4 := by
  refine le_antisymm ?_
    (expectedSenderPayoff_report ▸ game.expectedSenderPayoff_le isOptimalRule_report)
  refine (concaveEnvelope_le_iConvexComb_of_support (a := fun n => if n = 1 then 3 else 0)
    (fun _ h => senderValue_le h)).trans_eq ?_
  rw [prior_average]
  norm_num

/-- The support bound is sharp. Every experiment attaining the optimum must
use at least two signals, even with arbitrary alphabets and randomized replies. -/
theorem two_le_card_of_optimal {S : Type*} {P : Experiment ℕ S} {ρ : Experiment S Bool}
    (h : game.IsReceiverBestResponse prior P ρ)
    (he : game.senderPolicyPayoff prior P ρ = concaveEnvelope game.senderValue prior) :
    2 ≤ (prior.iConvexComb P).weights.support.card := by
  apply h.two_le_card_of_senderValue_lt
  rw [he, concaveEnvelope_eq, senderValue_prior]
  norm_num

end

end GameTheoryLib.Examples.LoanApproval
