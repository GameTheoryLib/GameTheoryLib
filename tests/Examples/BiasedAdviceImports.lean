import GameTheoryLib.Examples.Information.BiasedAdviceCheapTalk

assert_not_imported GameTheoryLib.Information.Communication.Persuasion
assert_not_imported GameTheoryLib.Information.Communication.PolicyGame
assert_not_imported GameTheoryLib.MathlibExtras.ConcaveEnvelope
assert_not_imported GameTheoryLib.NormalForm.TwoPlayer

open GameTheoryLib GameTheoryLib.Examples.BiasedAdvice

-- The sharp upper bound works on a countable alphabet without commitment machinery.
example {σ : Experiment (Fin 3) ℕ} {ρ : Experiment ℕ (Fin 5)}
    (h : game.IsCheapTalkEquilibrium prior σ ρ) :
    game.senderPolicyPayoff prior σ ρ ≤ -79 / 150 :=
  senderPolicyPayoff_le h
