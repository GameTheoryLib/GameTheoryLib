import GameTheoryLib.Information
import GameTheoryLib.Examples.Information
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open GameTheoryLib GameTheoryLib.MathlibExtras GameTheoryLib.Examples

-- Keep sections sorted alphabetically by topic.

section BiasedAdvice

open GameTheoryLib.Examples.BiasedAdvice

-- The original discrete advice game uses the same positive bias convention.
example : game = SenderReceiverGame.quadraticOn (fun i : Fin 3 => (i : ℝ))
    (fun a : Fin 5 => (a : ℝ) / 2) (3 / 5) := by
  simp only [game, SenderReceiverGame.quadraticOn, Real.norm_eq_abs, sq_abs]
  congr 1 <;> funext i a <;> rw [← neg_sub, neg_sq]

-- The best experiment gives the sender at least as much as the advice.
example : (-79 / 150 : ℝ) ≤ concaveEnvelope game.senderValue prior := by
  simpa only [game.senderPolicyPayoff_deterministic, sender_payoffs.1] using
    isCheapTalkEquilibrium_advice.le_concaveEnvelope

-- Announcing the sampled action preserves both payoffs and receiver obedience.
example : game.IsOptimalRule prior (advice.postprocess (.deterministic reply)) id :=
  isCheapTalkEquilibrium_advice.isOptimalRule

example : game.expectedSenderPayoff prior (advice.postprocess (.deterministic reply)) id =
    -79 / 150 := by
  simp [sender_payoffs.1]

example : game.expectedReceiverPayoff prior (advice.postprocess (.deterministic reply)) id =
    -1 / 6 := by
  calc
    _ = game.expectedReceiverPayoff prior advice reply := by simp
    _ = -1 / 6 := receiver_payoffs.1

-- The profitable deviation (action index 1, corresponding to 1/2) is never recommended.
example (ω : Fin 3) : (advice.postprocess (.deterministic reply) ω).weights 1 = 0 := by
  fin_cases ω <;> simp [advice, Experiment.postprocess, Experiment.deterministic, reply]

-- Obedience and payoff preservation can hold even when the sender gains a deviation.
example : ¬ game.IsCheapTalkEquilibrium prior (advice.postprocess (.deterministic reply))
    (.deterministic id) :=
  not_isCheapTalkEquilibrium_direct

example : (game.policyGame prior (Fin 2)).toStrategicGame.IsNashEquilibrium
    ((game.policyGame prior (Fin 2)).profile advice (.deterministic reply)) :=
  (game.isNashEquilibrium_iff_isCheapTalkEquilibrium prior _ _).mpr isCheapTalkEquilibrium_advice

example : prior.weights.support = Finset.univ :=
  Finset.eq_univ_of_forall mem_support_prior

example : (prior.iConvexComb fun ω => (ω : ℝ)) = 1 := by
  rw [iConvexComb_prior]
  norm_num

example : (-896 / 975, -7 / 15) ∈ game.cheapTalkPayoffs prior (Fin 2) :=
  ⟨_, _, isCheapTalkEquilibrium_mixedAdvice, payoffs_mixedAdvice⟩

example : game.cheapTalkPayoffs prior Unit = {(-77 / 75, -2 / 3)} :=
  cheapTalkPayoffs_eq_singleton Unit

-- Enlarging the alphabet from two labels to countably many adds no payoff pairs.
example : game.cheapTalkPayoffs prior ℕ = game.cheapTalkPayoffs prior (Fin 2) := by
  rw [cheapTalkPayoffs_eq Fin.valEmbedding, cheapTalkPayoffs_eq (Function.Embedding.refl _)]

variable {M : Type*} {σ : Experiment (Fin 3) M} {ρ : Experiment M (Fin 5)}

example (h : game.IsCheapTalkEquilibrium prior σ ρ)
    (hp : σ.postprocess ρ ≠ fun _ => .single 2)
    (ha : σ.postprocess ρ ≠ advice.postprocess (.deterministic reply)) :
    σ.postprocess ρ = mixedAdvice.postprocess mixedReply :=
  ((postprocess_cases h).resolve_left hp).resolve_left ha

example (h : game.IsCheapTalkEquilibrium prior σ ρ) :
    (game.senderPolicyPayoff prior σ ρ, game.receiverPolicyPayoff prior σ ρ) ∈
      game.cheapTalkPayoffs prior (Fin 2) := by
  rw [cheapTalkPayoffs_eq (Function.Embedding.refl _)]
  exact payoffs_mem h

example (h : game.IsCheapTalkEquilibrium prior σ ρ) :
    game.senderPolicyPayoff prior σ ρ ≤ game.expectedSenderPayoff prior advice reply ∧
    game.receiverPolicyPayoff prior σ ρ ≤ game.expectedReceiverPayoff prior advice reply :=
  ⟨(senderPolicyPayoff_le h).trans_eq sender_payoffs.1.symm,
    (receiverPolicyPayoff_le h).trans_eq receiver_payoffs.1.symm⟩

example (hσ : ∀ m ω ω', ω ≠ ω' → (σ ω).weights m = 0 ∨ (σ ω').weights m = 0)
    (hr : game.IsReceiverBestResponse prior σ ρ) :
    σ.postprocess ρ = .deterministic truthReply ∧
      game.senderPolicyPayoff prior σ ρ = -9 / 25 :=
  ⟨postprocess_of_reveals hσ hr, senderPolicyPayoff_of_reveals hσ hr⟩

example (hσ : ∀ m ω ω', ω ≠ ω' → (σ ω).weights m = 0 ∨ (σ ω').weights m = 0)
    (hr : game.IsReceiverBestResponse prior σ ρ) :
    game.senderPolicyPayoff prior σ ρ <
      game.senderPolicyPayoff prior noisyReport (.deterministic noisyReply) :=
  senderPolicyPayoff_lt_noisyReport hσ hr (isReceiverBestResponse_noisyReport_iff.mpr rfl)

-- The strict improvement survives every choice of best responses.
example {δ δ' : Experiment (Fin 3) (Fin 5)}
    (ht : game.IsReceiverBestResponse prior (.deterministic id) δ)
    (hn : game.IsReceiverBestResponse prior noisyReport δ') :
    game.senderPolicyPayoff prior noisyReport δ' -
      game.senderPolicyPayoff prior (.deterministic id) δ = 1 / 300 := by
  rw [senderPolicyPayoff_noisyReport hn, isReceiverBestResponse_truth_iff.mp ht,
    SenderReceiverGame.senderPolicyPayoff, iConvexComb_prior]
  norm_num [Experiment.postprocess, Experiment.deterministic, truthReply, game]

example (q : Convexity.StdSimplex ℝ (Fin 3)) :
    game.senderValue q ≤ concaveEnvelope game.senderValue prior := by
  rw [concaveEnvelope_eq]
  exact senderValue_le q

example : game.senderValue prior < game.expectedSenderPayoff prior optimalReport ![0, 2, 3] := by
  rw [senderValue_prior, rounding_down.2]
  norm_num

-- Rounding up is an optimistic Stackelberg response, even among randomized policies.
example : (game.policyGame prior (Fin 3)).IsStackelbergResponse .optimistic optimalReport
    (.deterministic optimalReply) := by
  refine ⟨game.isReceiverBestResponse_deterministic_iff.mpr isOptimalRule_optimalReport, ?_⟩
  intro δ (h : game.IsReceiverBestResponse prior optimalReport δ)
  change game.senderPolicyPayoff prior optimalReport δ ≤
    game.senderPolicyPayoff prior optimalReport (.deterministic optimalReply)
  rw [game.senderPolicyPayoff_deterministic, expectedSenderPayoff_optimalReport,
    ← concaveEnvelope_eq]
  exact h.le_concaveEnvelope

example (h : game.IsCheapTalkEquilibrium prior σ ρ) :
    concaveEnvelope game.senderValue prior - game.senderPolicyPayoff prior advice
      (.deterministic reply) ≤
    concaveEnvelope game.senderValue prior - game.senderPolicyPayoff prior σ ρ := by
  rw [commitment_gap_eq]
  exact commitment_gap_le h

-- On a common countably infinite alphabet the best-payoff difference is still exact.
example : game.commitmentValue prior ℕ .optimistic - game.senderCheapTalkValue prior ℕ =
    13 / 60 := by
  obtain ⟨σ, ρ, h, he⟩ := game.exists_isCheapTalkEquilibrium_eq_senderCheapTalkValue prior ℕ
  have hc : game.senderCheapTalkValue prior ℕ =
      game.senderPolicyPayoff prior advice (.deterministic reply) := by
    refine le_antisymm ?_
      (isCheapTalkEquilibrium_advice.le_senderCheapTalkValue.trans
        (game.senderCheapTalkValue_mono prior Fin.valEmbedding))
    rw [← he, game.senderPolicyPayoff_deterministic, sender_payoffs.1]
    exact senderPolicyPayoff_le h
  rw [game.commitmentValue_eq_concaveEnvelope Fin.valEmbedding, hc]
  exact commitment_gap_eq

end BiasedAdvice

section BinarySensor

open GameTheoryLib.Examples.BinarySensor Experiment

variable (ε η : Set.Icc (0 : ℝ) (1 / 2))

example (θ : Bool) : (sensor ε θ).weights (!θ) = ε.val := by
  cases θ <;> simp

example (θ : Bool) : (sensor ε).risk loss (deterministic id) θ = ε.val :=
  risk_copy ε θ

-- This lower bound covers every randomized rule, including a biased coin.
example (δ : Experiment Bool Bool) : ε.val ≤ (sensor ε).avgRisk loss .barycenter δ := by
  rw [avgRisk_eq]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ε.property.2)
    (add_nonneg ((δ false).weights_nonneg _) ((δ true).weights_nonneg _)))

example : (sensor ε).bayesRisk loss .barycenter ≤
    ((sensor ε).postprocess (sensor η)).bayesRisk loss .barycenter := by
  rw [sensor_postprocess, bayesRisk_eq, bayesRisk_eq, EReal.coe_le_coe_iff]
  exact le_crossover ε η

example (hε : ε.val < 1 / 2) (hη : 0 < η.val) :
    (sensor ε).minimaxRisk loss < ((sensor ε).postprocess (sensor η)).minimaxRisk loss := by
  rw [sensor_postprocess, minimaxRisk_eq, minimaxRisk_eq, EReal.coe_lt_coe_iff]
  exact lt_crossover ε η hε hη

-- Two independent one-quarter flips give error three eighths.
example :
    let P := sensor ⟨1 / 4, by norm_num⟩
    (P.postprocess P).bayesRisk loss .barycenter = ((3 / 8 : ℝ) : EReal) := by
  dsimp only
  rw [sensor_postprocess, bayesRisk_eq, EReal.coe_eq_coe_iff]
  norm_num [crossover]

-- Even a perfect sensor becomes uninformative after a fair flip.
example : ((sensor ⟨0, by norm_num⟩).postprocess (sensor ⟨1 / 2, by norm_num⟩)).minimaxRisk loss =
    ((1 / 2 : ℝ) : EReal) := by
  rw [sensor_postprocess, minimaxRisk_eq, EReal.coe_eq_coe_iff]
  norm_num [crossover]

end BinarySensor

section ImpossibleAdvice

open GameTheoryLib.Examples.ImpossibleAdvice SenderReceiverGame

-- The obstruction concerns the entire pair, even allowing an arbitrary new belief system.
example : game.IsWeakPerfectBayesianEquilibrium prior sender (.deterministic id)
    (Experiment.deterministic id) ∧
    ¬ ∃ q, game.IsSequentialEquilibrium prior sender (.deterministic id) q :=
  ⟨isWeakPerfectBayesianEquilibrium, not_exists_isSequentialEquilibrium⟩

example {σ : Experiment Bool (Fin 4)} {ρ : Experiment (Fin 4) Bool}
    {q : Fin 4 → Convexity.StdSimplex ℝ Bool} (h : game.IsSequentialEquilibrium prior σ ρ q)
    (m : Fin 4) : ρ m = .single false ∧ q m = prior := by
  obtain ⟨rfl, rfl⟩ := (sequential_iff σ ρ q).mp h
  exact ⟨rfl, rfl⟩

example : ∃ ρ q, game.IsSequentialEquilibrium prior sender ρ q ∧
    outcomeLaw prior sender (.deterministic id) = outcomeLaw prior sender ρ :=
  ⟨_, _, isSequentialEquilibrium, outcomeLaw_eq⟩

-- The repaired assessment gives a pure Nash profile in the strategic game of policies.
example : (game.policyGame prior Bool).toStrategicGame.IsNashEquilibrium
    ((game.policyGame prior Bool).profile sender (fun _ => .single false)) :=
  (game.isNashEquilibrium_iff_isCheapTalkEquilibrium _ _ _).mpr
    isSequentialEquilibrium.isCheapTalkEquilibrium

end ImpossibleAdvice

section InfiniteLoss

open GameTheoryLib.Examples.InfiniteLoss SenderReceiverGame ProbabilityTheory
open scoped ENNReal

-- A zero-loss equilibrium still admits a unilateral deviation of infinite loss.
example : game.IsKernelCheapTalkEquilibrium prior report guess 0 0 ∧
    kernelRisk prior pool guess 0 payoff = ∞ :=
  ⟨equilibrium_report_guess, risk_pool guess⟩

example : kernelRisk prior report guess 0 payoff = 0 := risk_report_guess

-- Both inequalities hold for all deviations, even though changing to one helps in every state.
example (τ : Kernel ℕ ℕ) [IsMarkovKernel τ] :
    kernelRisk prior pool pool 0 payoff ≤ kernelRisk prior τ pool 0 payoff ∧
    kernelRisk prior pool pool 0 payoff ≤ kernelRisk prior pool τ 0 payoff :=
  pooling_comparisons τ

example (s r : ℝ) : (∀ n, payoff n 0 < payoff n 1) ∧
    ¬ game.IsKernelCheapTalkEquilibrium prior pool pool s r :=
  ⟨payoff_zero_lt_one, not_equilibrium_pool s r⟩

end InfiniteLoss

section LoanApproval

open GameTheoryLib.Examples.LoanApproval

-- There is no global sender bound. The two possible types suffice for the kernel test.
example : ∃ (σ : Experiment ℕ Bool) (ρ : Experiment Bool Bool),
    game.IsKernelCheapTalkEquilibrium (toPMF prior).toMeasure σ.toKernel ρ.toKernel 2 1 := by
  obtain ⟨σ, ρ, h⟩ := game.exists_isCheapTalkEquilibrium (M := Bool) prior
  refine ⟨σ, ρ, (game.isKernelCheapTalkEquilibrium_toKernel_iff_of_support
    prior σ ρ ?_ ?_).mpr h⟩
  · intro n hn a
    simp only [support_prior, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> cases a <;> norm_num [game]
  · intro n _ a
    by_cases hz : n = 0 <;> cases a <;> norm_num [game, hz]

-- Sender value can be bounded locally while unbounded on the whole simplex.
example : ¬ BddAbove (Set.range game.senderValue) ∧
    BddAbove (game.senderValue '' {q | q.weights.support ⊆ prior.weights.support}) :=
  ⟨not_bddAbove_range_senderValue, game.bddAbove_senderValue_of_support _⟩

example {S : Type*} {P : Experiment ℕ S} {q : S → Convexity.StdSimplex ℝ ℕ}
    (hq : Experiment.IsPosterior prior P q) {s : S} (hs : s ∈ (prior.iConvexComb P).weights.support) :
    game.senderValue (q s) ≤ (q s).iConvexComb fun n => if n = 1 then 3 else 0 :=
  senderValue_le (hq.support_subset hs)

example : ∃ P : Experiment ℕ Bool, game.IsOptimalRule prior P id ∧
    game.senderValue prior < game.expectedSenderPayoff prior P id := by
  rw [game.exists_senderValue_lt_iff, senderValue_prior, concaveEnvelope_eq]
  norm_num

-- The explicit report attains the optimum and uses exactly the prior support size.
example : (prior.iConvexComb report).weights.support.card = prior.weights.support.card := by
  have hr := game.isReceiverBestResponse_deterministic_iff.mpr isOptimalRule_report
  have h := two_le_card_of_optimal hr (by
    rw [game.senderPolicyPayoff_deterministic, expectedSenderPayoff_report, concaveEnvelope_eq])
  rw [support_prior]
  simp only [Finset.card_insert_of_notMem (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
    Finset.card_singleton]
  exact le_antisymm (by simpa using Finset.card_le_univ (prior.iConvexComb report).weights.support) h

end LoanApproval

section OffPathAdvice

open GameTheoryLib.Examples.OffPathAdvice SenderReceiverGame

-- Both bits occur. The empty message leaves room for an irrational Nash reply.
example (b : Bool) : none ∉ (prior.iConvexComb (sender b)).weights.support := by
  rw [reached_iff]
  simp

example : game.IsCheapTalkEquilibrium prior (sender false) (receiver none) ∧
    ¬ ∃ q, game.IsWeakPerfectBayesianEquilibrium prior (sender false) (receiver none) q :=
  ⟨isCheapTalkEquilibrium false none, fun ⟨q, h⟩ =>
    not_isWeakPerfectBayesianEquilibrium_receiver prior _ q h⟩

-- No choice of new replies alone works at the old outcome.
example {ρ : Experiment (Option Bool) (Option Bool)}
    (he : outcomeLaw prior (sender false) (receiver none) = outcomeLaw prior (sender false) ρ) :
    ¬ ∃ q, game.IsWeakPerfectBayesianEquilibrium prior (sender false) ρ q :=
  fun ⟨q, h⟩ => not_isWeakPerfectBayesianEquilibrium_sender q he h

-- Either fallback bit works once the null type sends the high bit.
example (i : Bool) : game.IsCheapTalkEquilibrium prior (sender true) (receiver (some i)) ∧
    outcomeLaw prior (sender true) (receiver (some i)) =
      outcomeLaw prior (sender false) (receiver none) :=
  ⟨(isWeakPerfectBayesianEquilibrium i).isCheapTalkEquilibrium, (outcomeLaw_eq i).symm⟩

-- The copied belief in the 11C repair never assigns probability to the null type.
example (i : Bool) :
    game.IsSequentialEquilibrium prior (sender true) (receiver (some i)) (fun _ => prior) :=
  isSequentialEquilibrium_iff.mpr ⟨isWeakPerfectBayesianEquilibrium i, fun _ => Finset.Subset.refl _⟩

end OffPathAdvice

section PartialDisclosure

open GameTheoryLib.Examples.PartialDisclosure

example : (prior.iConvexComb partialReport).weights.support.card = 3 ∧
    (prior.iConvexComb fullReport).weights.support.card = 2 := by
  rw [support_partialReport, support_fullReport]
  norm_num

-- Dropping the neutral message strictly improves receiver welfare.
example : game.IsCheapTalkEquilibrium prior fullReport (.deterministic id) ∧
    game.receiverPolicyPayoff prior partialReport (.deterministic id) <
      game.receiverPolicyPayoff prior fullReport (.deterministic id) := by
  refine ⟨isCheapTalkReduction_fullReport.equilibrium, ?_⟩
  have hp := congrArg Prod.snd payoffs_partialReport
  have hf := congrArg Prod.snd payoffs_fullReport
  dsimp only at hp hf
  rw [hp, hf]
  norm_num

-- The original pair is attainable on three messages and impossible on two.
example : (0, 3 / 4) ∈ game.cheapTalkPayoffs prior (Option Bool) ∧
    (0, 3 / 4) ∉ game.cheapTalkPayoffs prior Bool := by
  refine ⟨⟨partialReport, .deterministic id, isCheapTalkEquilibrium_partialReport,
    payoffs_partialReport⟩, ?_⟩
  rintro ⟨σ, ρ, h, he⟩
  have hcard := three_le_card_of_payoffs h.2 (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hle := hcard.trans (Finset.card_le_univ _)
  norm_num at hle

end PartialDisclosure

section Prosecutor

open GameTheoryLib.Examples.Prosecutor

-- Three of ten accused are guilty, and the judge convicts six of ten.
example (μ : Convexity.StdSimplex ℝ (Fin 2)) (h : μ.weights 1 = 3 / 10) :
    concaveEnvelope game.senderValue μ = 3 / 5 ∧ game.senderValue μ = 0 := by
  rw [concaveEnvelope_eq μ (by rw [h]; norm_num), senderValue_eq, h]
  norm_num

variable (μ : Convexity.StdSimplex ℝ (Fin 2))

-- At the threshold the judge can acquit, destroying the favorable value.
example (h : μ.weights 1 = 1 / 2) :
    game.senderValueFor .pessimistic μ = 0 ∧ game.senderValue μ = 1 := by
  rw [senderValueFor_pessimistic_eq, senderValue_eq, h]
  norm_num

example (h : μ.weights 1 = 3 / 10) :
    game.commitmentValue μ Unit .optimistic = 0 ∧
      game.commitmentValue μ (Fin 2) .optimistic = 3 / 5 := by
  rw [game.commitmentValue_of_subsingleton,
    optimistic_commitmentValue_eq μ (Function.Embedding.refl _) (by rw [h]; norm_num)]
  change game.senderValue μ = 0 ∧ _
  rw [senderValue_eq, h]
  norm_num

example (h : μ.weights 1 ≤ 1 / 2) :
    (game.policyGame μ (Fin 2)).IsStackelbergEquilibrium .optimistic
      (investigation μ h) (.deterministic id) :=
  isStackelbergEquilibrium_investigation μ h

example {t : ℝ} (ht : 0 ≤ t) (h₀ : t < μ.weights 0) (h₁ : t < μ.weights 1)
    {ρ : Experiment (Fin 2) (Fin 2)}
    (hr : game.IsReceiverBestResponse μ (investigationAt μ t ht h₀.le) ρ) :
    game.senderPolicyPayoff μ (investigationAt μ t ht h₀.le) ρ = t + μ.weights 1 := by
  rw [(isReceiverBestResponse_investigationAt_iff μ ht h₀ h₁).mp hr,
    game.senderPolicyPayoff_deterministic]
  exact expectedSenderPayoff_investigationAt μ ht h₀.le

example (h : μ.weights 1 = 3 / 10) :
    (59 / 100 : ℝ) ∈ game.commitmentPayoffs μ ℕ .pessimistic := by
  have hv := add_mem_commitmentPayoffs μ Fin.valEmbedding (by rw [h]; norm_num)
    (t := 29 / 100) (by norm_num) (by rw [h]; norm_num) .pessimistic
  norm_num [h] at hv ⊢
  exact hv

example (h : μ.weights 1 = 3 / 10) :
    game.commitmentValue μ ℕ .pessimistic = 3 / 5 ∧
      ¬ ∃ σ ρ, (game.policyGame μ ℕ).IsStackelbergEquilibrium .pessimistic σ ρ := by
  have hp : 0 < μ.weights 1 := by rw [h]; norm_num
  have hu : μ.weights 1 ≤ 1 / 2 := by rw [h]; norm_num
  refine ⟨?_, not_exists_isStackelbergEquilibrium_pessimistic μ Fin.valEmbedding hp hu⟩
  rw [pessimistic_commitmentValue_eq μ Fin.valEmbedding hp hu, h]
  norm_num

example {M : Type*} (hp : 0 < μ.weights 1) {v : ℝ}
    (hv : v ∈ game.commitmentPayoffs μ M .pessimistic) :
    v < 2 * μ.weights 1 :=
  lt_twice_of_mem_pessimistic μ hp hv

example {M : Type*} {σ : Experiment (Fin 2) M} {ρ : Experiment M (Fin 2)}
    (h : game.IsCheapTalkEquilibrium μ σ ρ) (hp : μ.weights 1 < 1 / 2) :
    game.senderPolicyPayoff μ σ ρ = 0 :=
  senderPolicyPayoff_eq_zero_of_isCheapTalkEquilibrium μ hp h

example (h : μ.weights 1 = 3 / 10) :
    game.commitmentValue μ ℕ .optimistic - game.senderCheapTalkValue μ ℕ = 3 / 5 := by
  rw [commitment_gap_eq μ Fin.valEmbedding (by rw [h]; norm_num), h]
  norm_num

example (a : Fin 2) :
    (μ.iConvexComb fun ω => game.receiverPayoff ω a) = μ.weights a :=
  receiver_eq μ a

end Prosecutor

section RandomizedAdvice

open GameTheoryLib.Examples.RandomizedAdvice

-- A randomized equilibrium produces a payoff no deterministic reply can reproduce.
example : (game.policyGame (.single ()) Bool).toStrategicGame.IsNashEquilibrium
    ((game.policyGame (.single ()) Bool).profile (fun _ => coin) (fun _ => coin)) :=
  (game.isNashEquilibrium_iff_isCheapTalkEquilibrium _ _ _).mpr isCheapTalkEquilibrium_coin

example {M : Type*} {σ : Experiment Unit M} {r : M → Bool}
    (h : game.IsCheapTalkEquilibrium (.single ()) σ (.deterministic r)) :
    game.expectedSenderPayoff (.single ()) σ r ≠
      game.senderPolicyPayoff (.single ()) (fun _ => coin) (fun _ => coin) := by
  rw [senderPolicyPayoff_coin]
  exact expectedSenderPayoff_ne_half h.1

-- Both actions have positive probability, yet direct recommendations fail.
example (a : Bool) :
    (Experiment.postprocess (fun _ : Unit => coin) (fun _ => coin) ()).weights a = 1 / 2 := by
  rw [Experiment.postprocess, Convexity.iConvexComb_const]
  norm_num [coin, Convexity.StdSimplex.weights_barycenter_apply]

example : ¬ game.IsCheapTalkEquilibrium (.single ()) (fun _ => coin) (.deterministic id) :=
  fun h => postprocess_ne_coin h.1 (Experiment.postprocess_id _)

-- Pessimism can leave the sender strictly worse off than even a given Nash pair.
example : game.commitmentValue (.single ()) Bool .pessimistic <
    game.senderPolicyPayoff (.single ()) (fun _ => coin) (fun _ => coin) := by
  rw [senderPolicyPayoff_coin]
  refine lt_of_le_of_lt (b := 0) (le_of_not_gt fun h => ?_) (by norm_num)
  obtain ⟨σ, hs⟩ := game.lt_pessimistic_commitmentValue_iff.mp h
  have hr : game.IsReceiverBestResponse (.single ()) σ (fun _ => .single false) := by
    intro κ
    simp [SenderReceiverGame.receiverPolicyPayoff, game]
  have hpos := hs _ hr
  simp [SenderReceiverGame.senderPolicyPayoff, Experiment.postprocess, game] at hpos

-- Both a completely mixed assessment and one with an unused message are sequential.
example : game.IsSequentialEquilibrium (.single ()) (fun _ => coin) (fun _ => coin)
    (fun _ => .single ()) := by
  apply isCheapTalkEquilibrium_coin.isSequentialEquilibrium_of_isCompletelyMixed
  · simp
  · intro _ m
    norm_num [coin, Convexity.StdSimplex.weights_barycenter_apply]
  · intro m f
    simp

example : game.IsSequentialEquilibrium (.single ()) (fun _ => .single false)
    (fun _ => coin) (fun _ => .single ()) := by
  rw [game.isSequentialEquilibrium_const_iff]
  intro a _ b
  simp [game]

end RandomizedAdvice

section Teams

open GameTheoryLib.Examples TeamEstimation

example (γ : Bool → Bool → ℝ) : 7 ≤ binary.expectedCost γ := by
  rw [← expectedCost_estimate]
  exact isMinOn_iff.mp estimate_isTeamOptimal.2 γ (fun _ => Set.mem_univ _)

example (γ : Bool → Bool → ℝ) (h : binary.IsTeamOptimal γ) (i : Bool) :
    γ i true = 2 := by
  rw [(binary_isTeamOptimal_iff γ).mp h]
  rfl

-- With only the low bit observed, the very same rule remains optimal for
-- a zero target. The high-bit contribution of two is entirely unconstrained.
example : (TeamEstimation.team (Y := fun _ => Bool) (.single ()) (fun _ _ => false)
    (fun _ => 0) 1).IsTeamOptimal estimate := by
  apply (TeamEstimation.isTeamOptimal_iff _ _ _ (fun _ => zero_le_one) estimate).mpr
  intro i y hy
  cases y
  · simp [conditionalMean, estimate]
  · simp [eventWeight, Set.indicator] at hy

example : NonconvexTeam.team.IsPersonByPersonOptimal 0 ∧
    ¬ NonconvexTeam.team.IsTeamOptimal 0 :=
  ⟨NonconvexTeam.zero_isPersonByPersonOptimal, NonconvexTeam.zero_not_isTeamOptimal⟩

example (γ : Bool → Unit → ℝ) (i : Bool) :
    ConvexOn ℝ Set.univ (fun δ => NonconvexTeam.team.expectedCost (Function.update γ i δ)) :=
  NonconvexTeam.convexOn_unilateral γ i

example : ¬ ConvexOn ℝ NonconvexTeam.team.feasible NonconvexTeam.team.expectedCost :=
  NonconvexTeam.not_convexOn_expectedCost

end Teams

section ThresholdAdvice

open Convexity GameTheoryLib.Examples.ThresholdAdvice

-- Both a truthful policy and one-message pooling are equilibria at equality.
example : (binary.policyGame coin (Fin 2)).toStrategicGame.IsNashEquilibrium
    ((binary.policyGame coin (Fin 2)).profile (.deterministic id)
      (.deterministic (fun i => (i : ℝ)))) :=
  (binary.isNashEquilibrium_iff_isCheapTalkEquilibrium _ _ _).mpr isCheapTalkEquilibrium_truth

example : (binary.policyGame coin Unit).toStrategicGame.IsNashEquilibrium
    ((binary.policyGame coin Unit).profile (fun _ => .single ()) (fun _ => .single (1 / 2))) :=
  (binary.isNashEquilibrium_iff_isCheapTalkEquilibrium _ _ _).mpr isCheapTalkEquilibrium_pool

example : binary.receiverPolicyPayoff coin (fun _ => .single ()) (fun _ => .single (1 / 2)) <
    binary.receiverPolicyPayoff coin (.deterministic id) (.deterministic (fun i => (i : ℝ))) := by
  rw [receiverPayoffs_binary.1, receiverPayoffs_binary.2]
  norm_num

-- The two actions at state one attain the theoretical maximum.
example : (report.postprocess (.deterministic reply) 1).weights.support.card = 2 := by
  have he : (report.postprocess (.deterministic reply) 1).weights.support =
      {reply false, reply true} := by
    ext a
    rw [Experiment.postprocess, mem_support_iConvexComb_iff]
    simp [Experiment.deterministic, report, Finsupp.mem_support_iff, StdSimplex.duple,
      Finsupp.single_apply, Bool.exists_bool]
  have hne : reply false ≠ reply true := by norm_num [reply]
  rw [he, Finset.card_pair hne]

example : game.receiverPolicyPayoff prior report (.deterministic reply) = -13 / 60 :=
  receiverPolicyPayoff_report

-- Even on an infinite alphabet a deterministic encoder cannot match the sender payoff.
example {f : Fin 3 → ℕ} {ρ : Experiment ℕ ℝ}
    (h : game.IsCheapTalkEquilibrium prior (.deterministic f) ρ) :
    game.senderPolicyPayoff prior (.deterministic f) ρ ≠
      game.senderPolicyPayoff prior report (.deterministic reply) := by
  have h₁ := h.2
  have h₂ := isCheapTalkEquilibrium_report.2
  unfold game at h₁ h₂ ⊢
  rw [h₁.quadratic_payoff_eq, h₂.quadratic_payoff_eq, ne_eq, sub_left_inj]
  exact receiverPolicyPayoff_ne_report h.2

example {M : Type*} {f : Fin 3 → M} {ρ : Experiment M ℝ}
    (h : game.IsCheapTalkEquilibrium prior (.deterministic f) ρ) :
    game.receiverPolicyPayoff prior (.deterministic f) ρ ∈ ({0, -1 / 6, -2 / 3} : Set ℝ) :=
  receiverPolicyPayoff_deterministic_mem h.2

end ThresholdAdvice

section UniformAdvice

open GameTheoryLib.Examples.UniformAdvice SenderReceiverGame SenderReceiverGame.IntervalPartition

example : bins.encode (1 / 4) = 0 ∧ bins.encode (1 / 2) = 1 := ⟨encode_quarter, encode_half⟩

example : bins.midpoint 0 = 1 / 8 ∧ bins.midpoint 1 = 5 / 8 := replies

example : (quadratic id (1 / 8 : ℝ)).IsKernelCheapTalkEquilibrium uniformPrior bins.encoder
    (decoder bins.midpoint) 0 0 := equilibrium

example : kernelRisk uniformPrior bins.encoder (decoder bins.midpoint) 0
    (quadratic id (1 / 8 : ℝ)).receiverPayoff = ENNReal.ofReal (7 / 192) := receiverRisk_eq

example : kernelRisk uniformPrior bins.encoder (decoder bins.midpoint) 0
    (quadratic id (1 / 8 : ℝ)).senderPayoff = ENNReal.ofReal (5 / 96) := senderRisk_eq

example (P : IntervalPartition 2) (g : Fin 2 → ℝ) :
    ¬ (quadratic id (1 / 4 : ℝ)).IsKernelCheapTalkEquilibrium uniformPrior P.encoder
      (decoder g) 0 0 := fun h => no_two_bins_at_quarter ⟨P, g, h⟩

end UniformAdvice

section UnsharedNews

open GameTheoryLib.Examples.UnsharedNews

-- Not every sender with information to share benefits from persuasion.
example : ¬ ∀ (G : PersuasionGame (Fin 2) (Fin 3)) (μ : Convexity.StdSimplex ℝ (Fin 2)) (a : Fin 3),
    G.IsBestResponse μ a → (μ.iConvexComb fun ω => G.senderPayoff ω a) = G.senderValue μ →
    (∃ ν : Convexity.StdSimplex ℝ (Fin 2),
      (ν.iConvexComb fun ω => G.senderPayoff ω a) < G.senderValue ν) →
    ∃ P : Experiment (Fin 2) (Fin 3), G.IsOptimalRule μ P id ∧
      G.senderValue μ < G.expectedSenderPayoff μ P id := by
  intro H
  obtain ⟨P, hP, h⟩ := H game prior 1 isBestResponse_prior.2
    (by rw [senderValue_prior]; exact Convexity.iConvexComb_const prior _) exists_lt_senderValue
  exact h.not_ge (expectedSenderPayoff_le_senderValue hP)

end UnsharedNews
