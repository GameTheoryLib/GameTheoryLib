module

public import GameTheoryLib.Information.Communication.Basic

import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Outcomes of sender–receiver games

The joint law records the state, the actual message and the receiver's action. It determines
both policies on the path of play, including the receiver's randomization at each reached
message. Recording just the state and action would lose this information.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Convexity MathlibExtras

variable {Ω M A : Type*} (μ : StdSimplex ℝ Ω) (σ : Experiment Ω M) (ρ : Experiment M A)

/-- Draw a state from the prior, a message from the sender and an action from the receiver. -/
@[expose]
noncomputable def outcomeLaw : StdSimplex ℝ (Ω × M × A) :=
  μ.iConvexComb fun ω => (σ ω).iConvexComb fun m => (ρ m).map fun a => (ω, m, a)

/-- Integrate a function of all three observations by successive conditional averages. -/
theorem iConvexComb_outcomeLaw {Y : Type*} [ConvexSpace ℝ Y] (f : Ω × M × A → Y) :
    (outcomeLaw μ σ ρ).iConvexComb f =
      μ.iConvexComb fun ω => (σ ω).iConvexComb fun m =>
        (ρ m).iConvexComb fun a => f (ω, m, a) := by
  simp only [outcomeLaw, ← iConvexComb_assoc, iConvexComb_map]

private theorem iConvexComb_outcomeLaw_at [DecidableEq Ω] [DecidableEq M]
    (ω : Ω) (m : M) (g : A → ℝ) :
    ((outcomeLaw μ σ ρ).iConvexComb fun t =>
      if t.1 = ω then if t.2.1 = m then g t.2.2 else 0 else 0) =
        μ.weights ω * ((σ ω).weights m * (ρ m).iConvexComb g) := by
  rw [iConvexComb_outcomeLaw, ← iConvexComb_ite]
  refine iConvexComb_congr fun x _ => ?_
  by_cases hx : x = ω
  · subst x
    simp only [ite_true]
    rw [← iConvexComb_ite]
    refine iConvexComb_congr fun y _ => ?_
    by_cases hy : y = m <;> simp [hy]
  · simp [hx]

/-- The probability of a state, message and action factors along the two policies. -/
theorem weights_outcomeLaw (ω : Ω) (m : M) (a : A) :
    (outcomeLaw μ σ ρ).weights (ω, m, a) = μ.weights ω * ((σ ω).weights m * (ρ m).weights a) := by
  classical
  rw [← iConvexComb_weights_single (outcomeLaw μ σ ρ), ← iConvexComb_weights_single (ρ m),
    ← iConvexComb_outcomeLaw_at]
  refine iConvexComb_congr fun ⟨x, y, z⟩ _ => ?_
  simp [Finsupp.single_apply, Prod.ext_iff, ite_and]

variable {μ σ ρ} {σ' : Experiment Ω M} {ρ' : Experiment M A}

/-- Two pairs of policies induce the same joint law precisely when they agree at all
positive-prior states and all reached messages. -/
theorem outcomeLaw_eq_iff :
    outcomeLaw μ σ ρ = outcomeLaw μ σ' ρ' ↔
      (∀ ω ∈ μ.weights.support, σ ω = σ' ω) ∧
      ∀ m ∈ (μ.iConvexComb σ).weights.support, ρ m = ρ' m := by
  classical
  constructor
  · intro h
    have hσ (ω : Ω) (hω : ω ∈ μ.weights.support) : σ ω = σ' ω := by
      ext m
      apply mul_left_cancel₀ (Finsupp.mem_support_iff.mp hω)
      have he := iConvexComb_outcomeLaw_at μ σ ρ ω m (fun _ => 1)
      rw [h, iConvexComb_outcomeLaw_at μ σ' ρ' ω m (fun _ => 1)] at he
      simpa using he.symm
    refine ⟨hσ, fun m hm => ?_⟩
    obtain ⟨ω, hω, hm⟩ := mem_support_iConvexComb_iff.mp hm
    ext a
    have he := weights_outcomeLaw μ σ ρ ω m a
    rw [h, weights_outcomeLaw, ← hσ ω hω] at he
    exact mul_left_cancel₀ (Finsupp.mem_support_iff.mp hm)
      (mul_left_cancel₀ (Finsupp.mem_support_iff.mp hω) he.symm)
  · rintro ⟨hσ, hρ⟩
    refine iConvexComb_congr fun ω hω => ?_
    have hw := Finsupp.mem_support_iff.mpr hω
    rw [← hσ ω hw]
    refine iConvexComb_congr fun m hm => ?_
    rw [hρ m (mem_support_iConvexComb_iff.mpr ⟨ω, hw, Finsupp.mem_support_iff.mpr hm⟩)]

variable (G : SenderReceiverGame Ω A)

/-- The joint law determines the sender's ex ante payoff. -/
theorem senderPolicyPayoff_eq_of_outcomeLaw_eq (h : outcomeLaw μ σ ρ = outcomeLaw μ σ' ρ') :
    G.senderPolicyPayoff μ σ ρ = G.senderPolicyPayoff μ σ' ρ' := by
  have he := congrArg (fun p => p.iConvexComb fun t => G.senderPayoff t.1 t.2.2) h
  simpa only [iConvexComb_outcomeLaw, senderPolicyPayoff, Experiment.postprocess,
    ← iConvexComb_assoc] using he

/-- The joint law determines the receiver's ex ante payoff. -/
theorem receiverPolicyPayoff_eq_of_outcomeLaw_eq (h : outcomeLaw μ σ ρ = outcomeLaw μ σ' ρ') :
    G.receiverPolicyPayoff μ σ ρ = G.receiverPolicyPayoff μ σ' ρ' := by
  have he := congrArg (fun p => p.iConvexComb fun t => G.receiverPayoff t.1 t.2.2) h
  simpa only [iConvexComb_outcomeLaw, receiverPolicyPayoff, Experiment.postprocess,
    ← iConvexComb_assoc] using he

end

end GameTheoryLib.SenderReceiverGame
