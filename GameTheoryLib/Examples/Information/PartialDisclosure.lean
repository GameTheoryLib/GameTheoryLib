module

public import GameTheoryLib.Information.Communication.CheapTalkSupport
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A sharp message bound for partial disclosure

The sender knows a fair bit and dislikes only a wrong guess. The receiver can guess or
abstain for half credit. Revealing the bit half the time gives payoffs `(0, 3/4)` and
requires three messages even with randomized replies. Revealing it every time needs
just two messages and improves the receiver's payoff to one.
-/

namespace GameTheoryLib.Examples.PartialDisclosure

@[expose] public section

open Convexity MathlibExtras SenderReceiverGame

/-- The receiver earns half a point for abstaining. A wrong guess hurts both players. -/
noncomputable def game : SenderReceiverGame Bool (Option Bool) where
  senderPayoff ω a := if a = some (!ω) then -1 else 0
  receiverPayoff ω a := if a = none then 1 / 2 else if a = some ω then 1 else 0

/-- The two states are equally likely. -/
noncomputable def prior : StdSimplex ℝ Bool := .barycenter

/-- Reveal the bit with probability one half and otherwise recommend abstention. -/
noncomputable def partialReport : Experiment Bool (Option Bool) := fun ω =>
  .duple none (some ω) (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- Reveal the bit with certainty. -/
noncomputable def fullReport : Experiment Bool (Option Bool) := .deterministic some

private theorem prior_average (f : Bool → ℝ) :
    prior.iConvexComb f = 1 / 2 * f true + 1 / 2 * f false := by
  rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
  norm_num [prior, StdSimplex.weights_barycenter_apply]

/-- Guessing the reported bit and abstaining after silence is an equilibrium. -/
theorem isCheapTalkEquilibrium_partialReport :
    game.IsCheapTalkEquilibrium prior partialReport (.deterministic id) := by
  refine IsOptimalRule.isCheapTalkEquilibrium (fun m a => ?_) fun ω _ m n hm => ?_
  · rw [prior_average, prior_average]
    rcases m with _ | (_ | _) <;> rcases a with _ | (_ | _) <;>
      norm_num [partialReport, StdSimplex.duple, Finsupp.single_apply, game]
  · have hne : m ≠ some (!ω) := by
      rintro rfl
      cases ω <;> simp [partialReport, StdSimplex.duple] at hm
    simp [game, hne]
    split <;> norm_num

/-- Partial disclosure earns full credit on half of the draws and half credit on the rest. -/
theorem payoffs_partialReport :
    (game.senderPolicyPayoff prior partialReport (.deterministic id),
      game.receiverPolicyPayoff prior partialReport (.deterministic id)) = (0, 3 / 4) := by
  simp only [senderPolicyPayoff_deterministic, receiverPolicyPayoff_deterministic,
    expectedSenderPayoff, expectedReceiverPayoff, prior_average]
  simp only [iConvexComb_eq_univ_sum, Fintype.sum_option, Fintype.sum_bool]
  norm_num [partialReport, StdSimplex.duple, Finsupp.single_apply, game]

/-- With full disclosure the sender still gets zero and the receiver gets one. -/
theorem payoffs_fullReport :
    (game.senderPolicyPayoff prior fullReport (.deterministic id),
      game.receiverPolicyPayoff prior fullReport (.deterministic id)) = (0, 1) := by
  simp only [senderPolicyPayoff_deterministic, receiverPolicyPayoff_deterministic,
    expectedSenderPayoff, expectedReceiverPayoff, prior_average, fullReport,
    Experiment.deterministic, iConvexComb_single]
  norm_num [game]

/-- All three messages occur under partial disclosure. -/
theorem support_partialReport :
    (prior.iConvexComb partialReport).weights.support = Finset.univ := by
  ext m
  refine iff_of_true ?_ (Finset.mem_univ m)
  rw [Finsupp.mem_support_iff, weights_iConvexComb_apply, prior_average]
  rcases m with _ | (_ | _) <;>
    norm_num [partialReport, StdSimplex.duple, Finsupp.single_apply]

/-- Only the two guesses occur under full disclosure. -/
theorem support_fullReport :
    (prior.iConvexComb fullReport).weights.support = {some true, some false} := by
  ext m
  simp only [Finsupp.mem_support_iff, weights_iConvexComb_apply, prior_average]
  rcases m with _ | (_ | _) <;> norm_num [fullReport, Experiment.deterministic]

/-- Dropping the neutral message is a support reduction with the original receiver rule. -/
theorem isCheapTalkReduction_fullReport :
    game.IsCheapTalkReduction prior partialReport (.deterministic id) fullReport := by
  have h : game.IsCheapTalkEquilibrium prior fullReport (.deterministic id) := by
    refine IsOptimalRule.isCheapTalkEquilibrium (fun m a => ?_) fun ω _ m n hm => ?_
    · rw [prior_average, prior_average]
      rcases m with _ | (_ | _) <;> rcases a with _ | (_ | _) <;>
        norm_num [fullReport, Experiment.deterministic, game]
    · have he : some ω = m := by
        simpa [fullReport, Experiment.deterministic, Finsupp.single_apply] using hm
      cases ω <;> simp [← he, game] <;> split <;> norm_num
  refine ⟨h, ?_, ?_, ?_, fun _ hω =>
    h.1.interim_payoff_eq isCheapTalkEquilibrium_partialReport.1 hω, ?_⟩
  · rw [support_partialReport]
    exact Finset.subset_univ _
  · intro q hq m f
    have he := hq m f
    rw [weights_iConvexComb_apply, prior_average, prior_average] at he ⊢
    rcases m with _ | (_ | _) <;>
      norm_num [fullReport, Experiment.deterministic, partialReport, StdSimplex.duple,
        Finsupp.single_apply] at he ⊢ <;> linarith
  · have hs : prior.weights.support = Finset.univ := by
      ext
      norm_num [prior, StdSimplex.weights_barycenter_apply]
    rw [support_fullReport, hs]
    norm_num
  · have hp := congrArg Prod.snd payoffs_partialReport
    have hf := congrArg Prod.snd payoffs_fullReport
    dsimp only at hp hf
    rw [hp, hf]
    norm_num

-- At sender payoff zero, any guess that occurs must be right. Abstention is optimal
-- only at the fair posterior. These are the three possible posterior and payoff pairs.
private noncomputable def probTrue (a : Option Bool) : ℝ :=
  if a = none then 1 / 2 else if a = some true then 1 else 0

private noncomputable def credit (a : Option Bool) : ℝ := if a = none then 1 / 2 else 1

private theorem coordinates (q : StdSimplex ℝ Bool) (a : Option Bool)
    (hs : (q.iConvexComb fun ω => game.senderPayoff ω none) ≤
      q.iConvexComb fun ω => game.senderPayoff ω a)
    (hr : game.IsBestResponse q a) :
    q.weights true = probTrue a ∧
      (q.iConvexComb fun ω => game.receiverPayoff ω a) = credit a := by
  have ht := hr (some true)
  have hf := hr (some false)
  have htotal := q.total_of_fintype
  have ht₀ := q.weights_nonneg true
  have hf₀ := q.weights_nonneg false
  simp only [iConvexComb_eq_univ_sum, Fintype.sum_bool] at hs ht hf htotal ⊢
  rcases a with _ | (_ | _) <;>
    norm_num [game, probTrue, credit] at hs ht hf ⊢ <;> (try constructor) <;> linarith

private theorem three_actions (p : StdSimplex ℝ (Option Bool))
    (hx : p.iConvexComb probTrue = 1 / 2) (hy : p.iConvexComb credit = 3 / 4) :
    3 ≤ p.weights.support.card := by
  have htotal := p.total_of_fintype
  simp only [iConvexComb_eq_univ_sum, Fintype.sum_option, Fintype.sum_bool] at hx hy htotal
  norm_num [probTrue, credit] at hx hy
  have hall : p.weights.support = Finset.univ := by
    ext a
    refine iff_of_true (Finsupp.mem_support_iff.mpr ?_) (Finset.mem_univ a)
    rcases a with _ | (_ | _) <;> intro hz <;> linarith
  rw [hall]
  norm_num

/-- Every implementation of the partial-disclosure payoffs with an optimal receiver
uses at least three messages, even with arbitrary alphabets and randomized replies.
Thus the extra message for exact payoff preservation can be necessary. -/
theorem three_le_card_of_payoffs {M : Type*} {σ : Experiment Bool M}
    {ρ : Experiment M (Option Bool)} (hr : game.IsReceiverBestResponse prior σ ρ)
    (hs : game.senderPolicyPayoff prior σ ρ = 0)
    (hv : game.receiverPolicyPayoff prior σ ρ = 3 / 4) :
    3 ≤ (prior.iConvexComb σ).weights.support.card := by
  classical
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior prior σ
  let τ := prior.iConvexComb σ
  rw [game.senderPolicyPayoff_eq_of_isPosterior hq] at hs
  rw [game.receiverPolicyPayoff_eq_of_isPosterior hq] at hv
  have hmax := (iConvexComb_iConvexComb_max_iff τ ρ fun m a =>
    (q m).iConvexComb fun ω => game.senderPayoff ω a).mp
  have hzero : ∀ m ∈ τ.weights.support, ∀ a ∈ (ρ m).weights.support, ∀ b,
      ((q m).iConvexComb fun ω => game.senderPayoff ω b) ≤
        (q m).iConvexComb fun ω => game.senderPayoff ω a := by
    apply hmax
    intro r
    refine le_trans ?_ hs.ge
    rw [← iConvexComb_const τ (0 : ℝ)]
    refine iConvexComb_mono fun m _ => ?_
    rw [← iConvexComb_const (r m) (0 : ℝ)]
    refine iConvexComb_mono fun a _ => ?_
    rw [← iConvexComb_const (q m) (0 : ℝ)]
    exact iConvexComb_mono fun ω _ => by simp [game]; split <;> norm_num
  have hbest := (game.isReceiverBestResponse_iff_of_isPosterior hq).mp hr
  choose d hd using fun m => Finsupp.support_nonempty_iff.mpr (ρ m).weights_ne_zero
  have hc (m : M) (hm : m ∈ τ.weights.support) :=
    coordinates (q m) (d m) (hzero m hm _ (hd m) none) (hbest m hm _ (hd m))
  have hx : (τ.map d).iConvexComb probTrue = 1 / 2 := by
    have hp : prior.weights true = 1 / 2 := by
      norm_num [prior, StdSimplex.weights_barycenter_apply]
    rw [iConvexComb_map, ← hp, ← hq.iConvexComb_eq, weights_iConvexComb_apply]
    exact iConvexComb_congr fun m hm => (hc m (Finsupp.mem_support_iff.mpr hm)).1.symm
  have hy : (τ.map d).iConvexComb credit = 3 / 4 := by
    rw [iConvexComb_map, ← hv]
    refine iConvexComb_congr fun m hm => ?_
    have hmem := Finsupp.mem_support_iff.mpr hm
    rw [← (hc m hmem).2]
    refine Eq.trans (iConvexComb_const (ρ m) _).symm ?_
    exact iConvexComb_congr fun a ha =>
      (hbest m hmem a (Finsupp.mem_support_iff.mpr ha) (d m)).antisymm
        (hbest m hmem _ (hd m) a)
  have hcard := three_actions (τ.map d) hx hy
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg τ.nonneg] at hcard
  exact hcard.trans Finset.card_image_le

end

end GameTheoryLib.Examples.PartialDisclosure
