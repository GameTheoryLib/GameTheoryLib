module

public import GameTheoryLib.Information.Communication.WeakPerfectBayesian

import Mathlib.Tactic.NormNum

/-!
# A cheap-talk outcome requiring two off-path changes

Only state `false` occurs. There the sender is indifferent and sends a fair bit. The
receiver follows the bit, preferring either bit to abstaining. After the unused message
`none`, abstaining would be irrational at every belief. In the null state `true`, sending
the low bit would be strictly worse than sending the high bit. These choices do not
affect the joint law, but each can independently preclude a weak perfect Bayesian
assessment of the original policies.
-/

namespace GameTheoryLib.Examples.OffPathAdvice

@[expose] public section

open Convexity SenderReceiverGame

/-- In the null state the sender wants the high bit. The receiver dislikes abstaining. -/
noncomputable def game : SenderReceiverGame Bool (Option Bool) where
  senderPayoff ω a := if ω ∧ a = some true then 1 else 0
  receiverPayoff _ a := if a = none then 0 else 1

/-- Only the state where the sender is indifferent occurs. -/
noncomputable def prior : StdSimplex ℝ Bool := .single false

/-- Send a fair bit in the realized state and a prescribed bit `b` in the null state. -/
noncomputable def sender (b : Bool) : Experiment Bool (Option Bool) := fun ω =>
  if ω then .single (some b) else
    .duple (some false) (some true) (s := 1 / 2) (t := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)

/-- Follow any bit and use the given fallback if no bit arrives. -/
noncomputable def receiver (fallback : Option Bool) : Experiment (Option Bool) (Option Bool) :=
  .deterministic fun m => m.or fallback

/-- Both bits are reached and the empty message is unused. -/
theorem reached_iff (b : Bool) (m : Option Bool) :
    m ∈ (prior.iConvexComb (sender b)).weights.support ↔ m ≠ none := by
  rcases m with _ | (_ | _) <;>
    norm_num [prior, sender, StdSimplex.duple, Finsupp.single_apply]

private theorem posterior (b : Bool) :
    Experiment.IsPosterior prior (sender b) (fun _ => prior) := by
  intro m f
  simp [prior]

/-- Every choice of the bit at the null state and the reply at the unused message
gives a Nash equilibrium. -/
theorem isCheapTalkEquilibrium (b : Bool) (r : Option Bool) :
    game.IsCheapTalkEquilibrium prior (sender b) (receiver r) := by
  rw [game.isCheapTalkEquilibrium_iff_of_isPosterior (posterior b)]
  constructor
  · intro ω hω m _ n
    have hw : ω = false := by simpa [prior] using hω
    simp [hw, game]
  · intro m hm a ha x
    have hne := (reached_iff b m).mp hm
    cases m with
    | none => contradiction
    | some i =>
      have he : a = some i := by simpa [receiver, Experiment.deterministic] using ha
      simp [prior, game, he]
      split <;> norm_num

/-- Abstention is dominated, so no belief justifies the receiver's unused reply. -/
theorem not_isWeakPerfectBayesianEquilibrium_receiver (μ : StdSimplex ℝ Bool)
    (σ : Experiment Bool (Option Bool)) (q : Option Bool → StdSimplex ℝ Bool) :
    ¬ game.IsWeakPerfectBayesianEquilibrium μ σ (receiver none) q := by
  intro h
  have hbad := h.receiver_optimal none none (by simp [receiver, Experiment.deterministic])
    (some false)
  norm_num [game] at hbad

/-- When the null type sends the low bit, changing the receiver alone cannot give a
weak perfect Bayesian assessment with this outcome. Both reached replies are pinned down. -/
theorem not_isWeakPerfectBayesianEquilibrium_sender
    {ρ : Experiment (Option Bool) (Option Bool)} (q : Option Bool → StdSimplex ℝ Bool)
    (he : outcomeLaw prior (sender false) (receiver none) = outcomeLaw prior (sender false) ρ) :
    ¬ game.IsWeakPerfectBayesianEquilibrium prior (sender false) ρ q := by
  intro h
  have hr (i : Bool) := (outcomeLaw_eq_iff.mp he).2 (some i)
    ((reached_iff false _).mpr (by simp))
  have hbad := h.sender_optimal true (some false) (by simp [sender]) (some true)
  rw [← hr false, ← hr true] at hbad
  norm_num [receiver, Experiment.deterministic, game] at hbad

/-- Send the high bit at the null state and play a bit instead of abstaining after
the unused message. The prior works as the belief at every message. -/
theorem isWeakPerfectBayesianEquilibrium (i : Bool) :
    game.IsWeakPerfectBayesianEquilibrium prior (sender true) (receiver (some i))
      (fun _ => prior) := by
  refine ⟨⟨?_, ?_⟩, posterior true⟩
  · intro ω m hm n
    cases ω with
    | false => simp [game]
    | true =>
      have he : m = some true := by simpa [sender] using hm
      simp only [receiver, Experiment.deterministic, iConvexComb_single, he]
      simp [game]
      split <;> norm_num
  · intro m a ha x
    have he : a = m.or (some i) := by simpa [receiver, Experiment.deterministic] using ha
    cases m <;> simp [he, prior, game] <;> split <;> norm_num

/-- The two repairs together leave the full joint distribution unchanged. -/
theorem outcomeLaw_eq (i : Bool) :
    outcomeLaw prior (sender false) (receiver none) =
      outcomeLaw prior (sender true) (receiver (some i)) := by
  refine outcomeLaw_eq_iff.mpr ⟨?_, ?_⟩
  · intro ω hω
    have hw : ω = false := by simpa [prior] using hω
    rw [hw]
    rfl
  · intro m hm
    have hne := (reached_iff false m).mp hm
    cases m
    · contradiction
    · rfl

end

end GameTheoryLib.Examples.OffPathAdvice
