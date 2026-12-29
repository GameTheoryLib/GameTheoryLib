import GameTheoryLib.Information
import GameTheoryLib.Dynamic.Observation

open GameTheoryLib

section Channels

open Convexity Experiment

variable {X J Y : Type*} [Finite X] [Nonempty X] [Finite J] [Nonempty J] [Fintype Y]
  (G : JammingGame X J Y)

-- The sender has a law of the input that guarantees the value against every jamming law.
example : ∃ p, ∀ q, G.value ≤ (G.averageChannel q).mutualInfo p := by
  obtain ⟨q, p, h⟩ := G.exists_isSaddlePoint
  exact ⟨p, fun q' => (JammingGame.value_eq_of_isSaddlePoint h).trans_le (h q' p)⟩

-- The jammer has one jamming law that keeps every sender at or below the value.
example : ∃ q, ∀ p, (G.averageChannel q).mutualInfo p ≤ G.value := by
  obtain ⟨q, p, h⟩ := G.exists_isSaddlePoint
  exact ⟨q, fun p' => (h q p').trans_eq (JammingGame.value_eq_of_isSaddlePoint h).symm⟩

example (W : Experiment X Y) (p : StdSimplex ℝ X) : 0 ≤ W.capacity :=
  (W.mutualInfo_nonneg p).trans (W.mutualInfo_le_capacity p)

-- A fixed jamming action is never better for the jammer, for infinite sets of actions too.
example {X J : Type*} (G : JammingGame X J Y) (j : J) : G.value ≤ (G.channel j).capacity :=
  G.value_le_capacity j

end Channels

section Coding

open Coding Convexity Experiment Filter MathlibExtras Real

-- A code for many messages at a rate above the capacity must fail for some message.
example {X Y : Type*} [Fintype Y] (W : Experiment X Y) {R : ℝ} (hR : W.capacity < R) :
    ¬ W.IsChannelRate R := fun h => h.le_capacity.not_gt hR

-- Every possible rate of a source is at least its entropy.
example {X : Type*} (p : StdSimplex ℝ X) {R : ℝ} (h : IsSourceRate p R) : entropy p ≤ R :=
  (isGLB_isSourceRate p).1 h

-- A source with more than one bit of entropy needs words of more than one bit on average.
example {A : Type*} (p : StdSimplex ℝ A) {word : A → List Bool} (hinj : Function.Injective word)
    (h : InformationTheory.IsUniquelyDecodable (Set.range word)) (hp : log 2 < entropy p) :
    1 < p.iConvexComb fun a => ((word a).length : ℝ) := by
  have h := hp.trans_le (entropy_le_iConvexComb_length_mul_log p hinj h)
  rw [Fintype.card_bool, Nat.cast_two] at h
  exact (lt_mul_iff_one_lt_left (log_pos one_lt_two)).mp h

-- Any rate above the entropy is possible, and lower rates fail almost surely for long blocks.
example {X : Type*} (p : StdSimplex ℝ X) : IsSourceRate p (entropy p + 1) :=
  isSourceRate_of_entropy_lt p (lt_add_one _)

example {X : Type*} (p : StdSimplex ℝ X) : ∀ᶠ n : ℕ in atTop,
    ∀ (K : ℕ) (c : SourceCode (Fin n → X) (Fin K)), (K : ℝ) ≤ exp (n * (entropy p - 1)) →
      1 - 1 / 100 ≤ c.errorProb (independentProduct fun _ => p) :=
  eventually_le_errorProb_of_lt_entropy p (sub_one_lt _) (by norm_num)

-- Feinstein's lemma also holds if the set of outputs is infinite.
example (W : Experiment ℕ ℕ) (p : StdSimplex ℝ ℕ) : ∃ c : ChannelCode ℕ ℕ (Fin 2), ∀ k,
    c.errorProb W k ≤ (p.iConvexComb fun a => eventWeight (W a)
      {b | (W a).weights b ≤ 8 * (p.iConvexComb W).weights b}) + (2 : ℕ) / 8 :=
  ChannelCode.exists_errorProb_le W p (by norm_num) 2

-- A law of the input with positive mutual information gives a positive rate.
example {X Y : Type*} [Fintype Y] (W : Experiment X Y) (p : StdSimplex ℝ X)
    (h : 0 < W.mutualInfo p) : ∃ R > 0, W.IsChannelRate R :=
  ⟨_, half_pos h, W.isChannelRate_of_lt_mutualInfo (half_lt_self h)⟩

-- The sender can use every rate below the value, whatever the random jammer does.
example {X J Y : Type*} [Finite X] [Nonempty X] [Finite J] [Nonempty J] [Fintype Y]
    (G : JammingGame X J Y) {R : ℝ} (hR : R < G.value) :
    ∀ q, (G.averageChannel q).IsChannelRate R :=
  G.isChannelRate_of_lt_value hR

end Coding

section Communication

open Convexity Experiment MathlibExtras PersuasionGame

variable {Ω A S M : Type*} [Finite Ω] [Finite A] [Nonempty A] (G : PersuasionGame Ω A)
  (μ : StdSimplex ℝ Ω)

-- An experiment never hurts a sender who can choose it.
example : ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
    G.senderValue μ ≤ G.expectedSenderPayoff μ P id := by
  obtain ⟨P, hP, h, -⟩ := G.exists_expectedSenderPayoff_eq μ
  exact ⟨P, hP, h ▸ le_concaveEnvelope G.bddAbove_range_senderValue μ⟩

-- A linear function above the sender's value bounds their payoff under every experiment.
example {P : Experiment Ω S} {δ : S → A} (hδ : G.IsOptimalRule μ P δ) {a : Ω → ℝ}
    (ha : ∀ q, G.senderValue q ≤ q.iConvexComb a) :
    G.expectedSenderPayoff μ P δ ≤ μ.iConvexComb a :=
  (G.expectedSenderPayoff_le hδ).trans (concaveEnvelope_le_iConvexComb ha μ)

-- Cheap talk with any nonempty set of messages has an equilibrium.
example [Nonempty M] : ∃ (σ : Experiment Ω M) (ρ : Experiment M A),
    G.IsCheapTalkEquilibrium μ σ ρ := by
  obtain ⟨a, ha⟩ := G.exists_isBestResponse μ
  exact ⟨_, _, ha.isCheapTalkEquilibrium (.single (Classical.arbitrary M))⟩

-- The posterior beliefs average to the prior, for infinitely many signals too.
example (P : Experiment Ω S) : ∃ q : S → StdSimplex ℝ Ω, (μ.iConvexComb P).iConvexComb q = μ := by
  obtain ⟨q, hq⟩ := exists_isPosterior μ P
  exact ⟨q, hq.iConvexComb_eq⟩

-- Without a channel, or with a constant one, the sender gets at most the value without information.
example {X Y : Type*} [Fintype Y] (W : Experiment X Y) (hW : W.capacity = 0) {μ : StdSimplex ℝ Ω}
    {n k : ℕ} [NeZero n] (σ : Experiment (Fin n → Ω) (Fin k → X)) {δ : (Fin k → Y) → Fin n → A}
    (hδ : (G.copies n).IsOptimalRule (independentProduct fun _ => μ)
      (σ.postprocess (W.blockChannel k)) δ) :
    (G.copies n).expectedSenderPayoff (independentProduct fun _ => μ)
      (σ.postprocess (W.blockChannel k)) δ ≤ G.limitedValue μ 0 := by
  simpa [hW] using G.expectedSenderPayoff_copies_le W σ hδ

-- A limit on the information never helps the sender.
example (μ : StdSimplex ℝ Ω) : G.limitedValue μ 1 ≤ concaveEnvelope G.senderValue μ :=
  (G.limitedValue_mono zero_le_one one_le_two).trans
    (G.limitedValue_le_concaveEnvelope zero_le_two)

-- If each copy has its own use of the channel, a signal with less entropy than the capacity is enough.
example {X Y : Type*} [Finite S] [Fintype Y] (W : Experiment X Y) {μ : StdSimplex ℝ Ω}
    {P : Experiment Ω S} {δ : S → A}
    (hδ : ∀ s a, a ≠ δ s → (μ.iConvexComb fun ω => (P ω).weights s * G.receiverPayoff ω a) <
      μ.iConvexComb fun ω => (P ω).weights s * G.receiverPayoff ω (δ s))
    (h : entropy (μ.iConvexComb P) < W.capacity) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ σ : Experiment (Fin n → Ω) (Fin n → X), ∀ τ,
      (G.copies n).IsOptimalRule (independentProduct fun _ => μ)
        (σ.postprocess (W.blockChannel n)) τ →
      G.expectedSenderPayoff μ P δ - 1 / 100 ≤ (G.copies n).expectedSenderPayoff
        (independentProduct fun _ => μ) (σ.postprocess (W.blockChannel n)) τ :=
  G.eventually_exists_forall_isOptimalRule hδ W (k := id) (r := 1)
    (tendsto_const_nhds.congr' <| (Filter.eventually_ne_atTop 0).mono fun n hn =>
      (div_self (Nat.cast_ne_zero.mpr hn)).symm) (by rwa [one_mul]) (by norm_num)

end Communication

section Teams

variable {N Ω : Type*} {Y E : N → Type*} (T : StaticTeam N Ω Y E)
  (γ : ∀ i, Y i → E i)

-- A deviation replaces an entire local rule. No finiteness is needed yet.
example [DecidableEq N] (σ : T.policyGame.toStrategicGame.Profile) :
    T.policyGame.toStrategicGame.IsNashEquilibrium σ ↔
      T.IsPersonByPersonOptimal (fun i => (σ i).val) :=
  T.isNashEquilibrium_iff_isPersonByPersonOptimal σ

example [DecidableEq N] (h : T.IsTeamOptimal γ) (i : N) (δ : Y i → E i)
    (hδ : δ ∈ T.admissible i) :
    T.expectedCost γ ≤ T.expectedCost (Function.update γ i δ) :=
  h.isPersonByPersonOptimal.2 i δ hδ

variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

example (hc : ∀ ω ∈ T.prior.weights.support, StrictConvexOn ℝ Set.univ (T.cost ω))
    (hs : ∀ i y, ∃ ω ∈ T.prior.weights.support, T.signal i ω = y) :
    StrictConvexOn ℝ Set.univ T.expectedCost :=
  T.strictConvexOn_expectedCost hc hs

variable [Finite N] [DecidableEq N] [∀ i, Finite (Y i)]

-- At a boundary, a derivative within the feasible set is enough.
example (hc : ConvexOn ℝ T.feasible T.expectedCost)
    (hd : DifferentiableWithinAt ℝ T.expectedCost T.feasible γ) :
    T.IsPersonByPersonOptimal γ ↔ T.IsTeamOptimal γ :=
  T.isPersonByPersonOptimal_iff_isTeamOptimal hc hd

-- Check only supported states and the actions realized at the candidate.
example (hs : ∀ i, Convex ℝ (T.admissible i))
    (hc : ∀ ω ∈ T.prior.weights.support, ConvexOn ℝ Set.univ (T.cost ω))
    (hd : ∀ ω ∈ T.prior.weights.support, DifferentiableAt ℝ (T.cost ω) (T.actionsAt γ ω))
    (hp : T.IsPersonByPersonOptimal γ) (δ : ∀ i, Y i → E i) (hδ : δ ∈ T.feasible) :
    T.expectedCost γ ≤ T.expectedCost δ := by
  have h := T.isPersonByPersonOptimal_iff_isTeamOptimal
    ((T.convexOn_expectedCost hc).subset (Set.subset_univ _) (T.convex_feasible hs))
    (T.differentiableAt_expectedCost hd).differentiableWithinAt
  exact isMinOn_iff.mp (h.mp hp).2 δ hδ

end Teams

section Experiments

open Convexity Experiment

-- States, signals and actions can all be infinite.
variable {Θ Y Z W A : Type*} (P : Experiment Θ Y) (K : Experiment Y Z)
  (δ : Experiment Z A) (loss : Θ → A → ℝ) (π : StdSimplex ℝ Θ)

example (y : Y) (a : A) :
    (K.postprocess δ y).weights a = (K y).iConvexComb fun z => (δ z).weights a :=
  K.weights_postprocess δ y a

example : (P.postprocess (deterministic id)).postprocess K = P.postprocess K := by
  simp

example (θ : Θ) : P.postprocess (K.postprocess δ) θ = (P.postprocess K).postprocess δ θ :=
  congrFun (P.postprocess_assoc K δ) θ

example (θ : Θ) : P.risk loss (K.postprocess δ) θ =
    (P.postprocess K θ).iConvexComb fun z => (δ z).iConvexComb (loss θ) := by
  rw [risk_postprocess, risk_eq]

example : P.IsGarblingOf P := IsGarblingOf.refl P

variable {Q : Experiment Θ Z} {R : Experiment Θ W}

example (h : Q.IsGarblingOf P) (g : R.IsGarblingOf Q) (τ : Experiment W A) :
    ∃ γ, P.risk loss γ = R.risk loss τ := by
  obtain ⟨L, rfl⟩ := g.trans h
  exact ⟨_, P.risk_postprocess L _ _⟩

example (h : Q.IsGarblingOf P) : ∃ γ, P.risk loss γ = Q.risk loss δ :=
  h.riskSet_subset loss (Set.mem_range_self δ)

example (h : Q.IsGarblingOf P) (F : (Θ → ℝ) → EReal) :
    (⨅ γ, F (P.risk loss γ)) ≤ ⨅ γ, F (Q.risk loss γ) :=
  h.iInf_le loss F

example (h : Q.IsGarblingOf P) : P.bayesRisk loss π ≤ Q.bayesRisk loss π :=
  h.bayesRisk_le loss π

example (h : Q.IsGarblingOf P) : P.minimaxRisk loss ≤ Q.minimaxRisk loss :=
  h.minimaxRisk_le loss

example : P.bayesRisk loss π ≤ P.minimaxRisk loss := P.bayesRisk_le_minimaxRisk loss π

end Experiments

section Refinement

open Convexity DynamicGame Experiment

-- Specialize to a single time of a 3A refinement, with histories as states.
variable {T : ℕ} {X A U : Type*} {Y Z : Fin T → Type*}
  {fine : Observation X A Y} {coarse : Observation X A Z}
  (r : Refinement fine coarse) (t : Fin T)

include r in
example : (deterministic (coarse t)).IsGarblingOf (deterministic (fine t)) :=
  isGarblingOf_of_decode (r.decode t) (r.decode_observe t)

example (p : Policy Z (StdSimplex ℝ U)) :
    (deterministic (r.decode t)).postprocess (p t) = r.lift p t :=
  deterministic_postprocess _ _

end Refinement
