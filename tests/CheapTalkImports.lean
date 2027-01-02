import GameTheoryLib.Information.Communication.CheapTalk

assert_not_imported GameTheoryLib.Information.Communication.PolicyGame
assert_not_imported GameTheoryLib.Information.Communication.Commitment
assert_not_imported GameTheoryLib.NormalForm.Stackelberg

-- The old leaf exposed persuasion and the envelope as well as policy Nash equilibrium.
open GameTheoryLib GameTheoryLib.PersuasionGame GameTheoryLib.MathlibExtras Convexity

namespace CheapTalkImports

noncomputable def game : PersuasionGame Bool Bool where
  senderPayoff _ a := if a then 1 else 0
  receiverPayoff ω a := if ω = a then 1 else 0

example : game = PersuasionGame.mk game.senderPayoff game.receiverPayoff := rfl
example : PersuasionGame.senderPayoff game true true = 1 := by simp [game]
example : PersuasionGame.receiverPayoff game false true = 0 := by simp [game]

variable {Ω A M : Type*} (G : PersuasionGame Ω A) (μ : StdSimplex ℝ Ω)
  (σ : Experiment Ω M) (ρ : Experiment M A) (δ : M → A)

example : PersuasionGame.IsCheapTalkEquilibrium G μ σ ρ ↔
    SenderReceiverGame.IsCheapTalkEquilibrium G μ σ ρ := Iff.rfl

example : G.expectedSenderPayoff μ σ δ = SenderReceiverGame.expectedSenderPayoff G μ σ δ := rfl

example : G.expectedSenderPayoff μ σ δ =
    μ.iConvexComb fun ω => (σ ω).iConvexComb fun m => G.senderPayoff ω (δ m) := by
  rw [expectedSenderPayoff]

example (h : G.IsOptimalRule μ σ δ) : G.IsOptimalRule μ (σ.postprocess (.deterministic δ)) id :=
  h.postprocess

example (a : A) (ha : PersuasionGame.IsBestResponse G μ a) (ν : StdSimplex ℝ M) :
    G.IsCheapTalkEquilibrium μ (fun _ => ν) (fun _ => .single a) :=
  ha.isCheapTalkEquilibrium ν

example (h : G.IsCheapTalkEquilibrium μ σ ρ) (σ' : Experiment Ω M) :
    (μ.iConvexComb fun ω => (σ'.postprocess ρ ω).iConvexComb (G.senderPayoff ω)) ≤
      μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω) :=
  h.1 σ'

example [Finite A] (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    (μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω)) ≤
      concaveEnvelope G.senderValue μ :=
  h.le_concaveEnvelope

example [Finite Ω] [Finite A] [Nonempty A] : ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
    G.expectedSenderPayoff μ P id = concaveEnvelope G.senderValue μ := by
  obtain ⟨P, hP, heq, -⟩ := PersuasionGame.exists_expectedSenderPayoff_eq G μ
  exact ⟨P, hP, heq⟩

end CheapTalkImports
