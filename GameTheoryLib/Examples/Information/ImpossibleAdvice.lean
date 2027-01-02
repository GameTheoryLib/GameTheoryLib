module

public import GameTheoryLib.Information.Communication.SequentialEquilibrium

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.NormNum

/-!
# Advice attributing an unused message to an impossible state

A receiver wants to guess a bit that is almost surely false. The sender
is indifferent and always says false. Following both messages can be weak
perfect Bayesian if the unused message is attributed to the impossible state.
No trembles of the players can produce this belief at a fixed prior.
-/

namespace GameTheoryLib.Examples.ImpossibleAdvice

@[expose] public section

open Convexity SenderReceiverGame

/-- Only the receiver cares about guessing the state. -/
noncomputable def game : SenderReceiverGame Bool Bool where
  senderPayoff _ _ := 0
  receiverPayoff ω a := if a = ω then 1 else 0

/-- Nature always chooses false. -/
noncomputable def prior : StdSimplex ℝ Bool := .single false

/-- Both types send the same message. -/
noncomputable def sender : Experiment Bool Bool := fun _ => .single false

private theorem best (ω : Bool) : game.IsBestResponse (.single ω) ω := by
  intro b
  simp only [game, iConvexComb_single, ↓reduceIte]
  split <;> norm_num

/-- Following the message is rational if the receiver believes it literally.
Bayes' rule leaves the belief after true unrestricted. -/
theorem isWeakPerfectBayesianEquilibrium :
    game.IsWeakPerfectBayesianEquilibrium prior sender (.deterministic id)
      (Experiment.deterministic id) := by
  refine isWeakPerfectBayesianEquilibrium_iff.mpr ⟨?_, fun _ _ _ _ => by simp [game], ?_⟩
  · intro m f
    cases m <;> simp [prior, sender, Experiment.deterministic]
  · intro m a ha
    have he : a = m := by simpa [Experiment.deterministic] using ha
    exact he.symm ▸ best m

/-- Every sequential assessment has the same receiver policy and beliefs,
regardless of the sender policy or how many messages are unused. -/
theorem sequential_iff {M : Type*} [Finite M] (σ : Experiment Bool M)
    (ρ : Experiment M Bool) (q : M → StdSimplex ℝ Bool) :
    game.IsSequentialEquilibrium prior σ ρ q ↔
      ρ = (fun _ => .single false) ∧ q = fun _ => prior := by
  constructor
  · intro h
    have hq : q = fun _ => prior :=
      Experiment.isConsistentPosterior_single_iff.mp h.consistent.isConsistentPosterior
    refine ⟨?_, hq⟩
    funext m
    refine MathlibExtras.eq_single_iff_forall_mem_support.mpr fun a ha => ?_
    have hb := h.rational.receiver_optimal m a ha false
    cases a
    · rfl
    · norm_num [hq, prior, game] at hb
  · rintro ⟨rfl, rfl⟩
    refine ⟨isConsistentAssessment_iff_isConsistentPosterior.mpr
      (Experiment.isConsistentPosterior_single_iff.mpr rfl),
      fun _ _ _ _ => by simp [game], ?_⟩
    intro m a ha
    have he : a = false := by simpa using ha
    exact he.symm ▸ best false

/-- Changing only the beliefs cannot make the original policies sequential. -/
theorem not_exists_isSequentialEquilibrium :
    ¬ ∃ q, game.IsSequentialEquilibrium prior sender (.deterministic id) q := by
  rintro ⟨q, h⟩
  have he := congrFun ((sequential_iff _ _ _).mp h).1 true
  exact Bool.noConfusion (StdSimplex.single_injective he)

/-- Guessing false after both messages restores sequential equilibrium. -/
theorem isSequentialEquilibrium :
    game.IsSequentialEquilibrium prior sender (fun _ => .single false) (fun _ => prior) :=
  (sequential_iff _ _ _).mpr ⟨rfl, rfl⟩

/-- The repair leaves the full joint law unchanged. -/
theorem outcomeLaw_eq :
    outcomeLaw prior sender (.deterministic id) =
      outcomeLaw prior sender (fun _ => .single false) := by
  refine outcomeLaw_eq_iff.mpr ⟨fun _ _ => rfl, fun m hm => ?_⟩
  have he : m = false := by simpa [sender, prior] using hm
  rw [he]
  rfl

end

end GameTheoryLib.Examples.ImpossibleAdvice
