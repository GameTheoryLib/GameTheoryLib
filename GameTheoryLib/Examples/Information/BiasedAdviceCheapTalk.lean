module

public import GameTheoryLib.Examples.Information.BiasedAdvice
public import GameTheoryLib.Information.Communication.CheapTalkSupport

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# All cheap-talk payoffs in biased advice

The sender wants the state plus `3/5`. The receiver rounds the posterior mean
to the nearest half integer. We distinguish action indices in `Fin 5` from the
actions themselves. In particular index 3 means action `3/2`.

Even on an infinite alphabet with both players randomizing, only three equilibrium
payoff pairs occur. The two-message advice partition is best for both players.
The intermediate equilibrium splits state zero and randomizes the high reply.
-/

namespace GameTheoryLib.Examples.BiasedAdvice

public section

open Convexity MathlibExtras SenderReceiverGame

variable {M : Type*} {σ : Experiment (Fin 3) M} {ρ : Experiment M (Fin 5)}
  {m n : M} {i : Fin 3} {a : Fin 5}

private def mass (σ : Experiment (Fin 3) M) (m : M) : ℝ :=
  (σ 0).weights m + (σ 1).weights m + (σ 2).weights m

private theorem mass_pos (hm : m ∈ (σ i).weights.support) : 0 < mass σ m := by
  have hp := ((σ i).weights_nonneg m).lt_of_ne' (Finsupp.mem_support_iff.mp hm)
  unfold mass
  fin_cases i <;> norm_num at hp <;> linarith [(σ 0).weights_nonneg m, (σ 1).weights_nonneg m,
    (σ 2).weights_nonneg m]

-- Compare the chosen action with its two neighbors. Multiplication by the message
-- mass lets both inequalities hold even off path.
private theorem bounds (hr : game.IsReceiverBestResponse prior σ ρ)
    (ha : (ρ m).weights a ≠ 0) :
    (2 * (a : ℝ) - 1) * mass σ m ≤ 4 * ((σ 1).weights m + 2 * (σ 2).weights m) ∧
    4 * ((σ 1).weights m + 2 * (σ 2).weights m) ≤ (2 * (a : ℝ) + 1) * mass σ m := by
  have h := game.isReceiverBestResponse_iff.mp hr m a (Finsupp.mem_support_iff.mpr ha)
  have hl := h (a - 1)
  have hu := h (a + 1)
  simp only [iConvexComb_prior] at hl hu
  fin_cases a <;> norm_num [game, mass] at hl hu ⊢ <;> constructor <;>
    linarith [(σ 0).weights_nonneg m, (σ 1).weights_nonneg m, (σ 2).weights_nonneg m]

private theorem total (p : StdSimplex ℝ (Fin 5)) :
    p.weights 0 + p.weights 1 + p.weights 2 + p.weights 3 + p.weights 4 = 1 := by
  simpa only [Fin.sum_univ_five] using p.total_of_fintype

private theorem prefer (hs : game.IsSenderBestResponse prior σ ρ)
    (hm : m ∈ (σ i).weights.support) (n : M) :
    (ρ n).iConvexComb (game.senderPayoff i) ≤ (ρ m).iConvexComb (game.senderPayoff i) :=
  game.isSenderBestResponse_iff.mp hs i (mem_support_prior i) m hm n

-- A message answered with positive probability of action 3/2 or 2 must be
-- used in state 2. Such a reply can use only the top three actions.
private theorem high (hr : game.IsReceiverBestResponse prior σ ρ)
    (hm : 0 < mass σ m) (ha : (ρ m).weights a ≠ 0) (h : 3 ≤ a.val) :
    m ∈ (σ 2).weights.support ∧ ∀ c : Fin 5, c.val + 1 < a.val → (ρ m).weights c = 0 := by
  have hl := (bounds hr ha).1
  constructor
  · rw [Finsupp.mem_support_iff]
    intro he
    have ht : (3 : ℝ) ≤ a.val := by exact_mod_cast h
    have hb := mul_le_mul_of_nonneg_right ht hm.le
    unfold mass at hm hl hb
    linarith [(σ 0).weights_nonneg m]
  · intro c hc
    by_contra hn
    have hu := (bounds hr hn).2
    have ht : (c.val : ℝ) + 1 < a.val := by exact_mod_cast hc
    linarith [mul_lt_mul_of_pos_right ht hm]

-- If any reached reply used action 2, the middle type would reject every
-- reply supported below 3/2. Find a message used at least as often in state
-- 1 as in state 2. It cannot induce 2, so type 2 would have a deviation.
private theorem no_top (h : game.IsCheapTalkEquilibrium prior σ ρ)
    (hm : 0 < mass σ m) : (ρ m).weights 4 = 0 := by
  by_contra h4
  have hz := (high h.2 hm h4 (by decide)).2
  obtain ⟨n, hn, hle⟩ := exists_mem_support_weights_le (σ 1) (σ 2)
  have hp := mass_pos hn
  have hn4 : (ρ n).weights 4 = 0 := by
    by_contra ha
    have hb := (bounds h.2 ha).1
    norm_num [mass] at hp hb
    linarith [(σ 0).weights_nonneg n, (σ 1).weights_nonneg n]
  have hn3 : (ρ n).weights 3 ≠ 0 := by
    intro he
    have hs := prefer h.1 hn m
    simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_five] at hs
    norm_num [game] at hs
    linarith [hz 0 (by decide), hz 1 (by decide),
      hz 2 (by decide), total (ρ m), total (ρ n), (ρ m).weights_nonneg 3,
      (ρ n).weights_nonneg 0, (ρ n).weights_nonneg 1]
  have hs := prefer h.1 (high h.2 hp hn3 (by decide)).1 m
  simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_five] at hs
  norm_num [game] at hs
  have hpos := ((ρ m).weights_nonneg 4).lt_of_ne' h4
  linarith [hz 0 (by decide), hz 1 (by decide),
    hz 2 (by decide), total (ρ m), total (ρ n), (ρ n).weights_nonneg 0,
    (ρ n).weights_nonneg 1, (ρ n).weights_nonneg 2]

private theorem only_zero (hr : game.IsReceiverBestResponse prior σ ρ)
    (hm : 0 < mass σ m) (h₁ : m ∉ (σ 1).weights.support) (h₂ : m ∉ (σ 2).weights.support) :
    ρ m = .single 0 := by
  refine eq_single_iff_forall_mem_support.mpr fun a ha => ?_
  have hl := (bounds hr (Finsupp.mem_support_iff.mp ha)).1
  rw [Finsupp.notMem_support_iff.mp h₁, Finsupp.notMem_support_iff.mp h₂] at hl
  fin_cases a <;> norm_num at hl ⊢ <;> linarith

-- With all reached actions below 3/2, a message at least as likely at 2 as at 0
-- induces action 1. Both upper types demand this reply. A reply of zero
-- at a remaining message would be strictly worse even for type zero.
private theorem pooling (h : game.IsCheapTalkEquilibrium prior σ ρ)
    (h₃ : ∀ m, 0 < mass σ m → (ρ m).weights 3 = 0) :
    ∀ i, σ.postprocess ρ i = .single 2 := by
  obtain ⟨m, hm, hle⟩ := exists_mem_support_weights_le (σ 2) (σ 0)
  have hp := mass_pos hm
  have he : ρ m = .single 2 := by
    refine eq_single_iff_forall_mem_support.mpr fun a ha => ?_
    have hn := Finsupp.mem_support_iff.mp ha
    have hu := (bounds h.2 hn).2
    have h3 := h₃ m hp
    have h4 := no_top h hp
    unfold mass at hu hp
    fin_cases a <;> norm_num at hu hn ⊢ <;> first | contradiction | linarith
  have upper (i : Fin 3) (hi : i ≠ 0) (n : M) (hn : n ∈ (σ i).weights.support) :
      ρ n = .single 2 := by
    have hs := prefer h.1 hn m
    rw [he, iConvexComb_single, iConvexComb_eq_univ_sum, Fin.sum_univ_five] at hs
    have h3 := h₃ n (mass_pos hn)
    have h4 := no_top h (mass_pos hn)
    have hz : (ρ n).weights 0 + (ρ n).weights 1 = 0 := by
      fin_cases i <;> simp at hi <;> norm_num [game] at hs <;>
        linarith [total (ρ n), (ρ n).weights_nonneg 0, (ρ n).weights_nonneg 1]
    ext a
    fin_cases a <;> norm_num <;>
      linarith [total (ρ n), (ρ n).weights_nonneg 0, (ρ n).weights_nonneg 1]
  intro i
  refine (iConvexComb_congr fun n hn => ?_).trans (iConvexComb_const (σ i) _)
  by_cases h₁ : n ∈ (σ 1).weights.support
  · exact upper 1 (by decide) n h₁
  by_cases h₂ : n ∈ (σ 2).weights.support
  · exact upper 2 (by decide) n h₂
  have hn' := Finsupp.mem_support_iff.mpr hn
  have hs := prefer h.1 hn' m
  rw [he, only_zero h.2 (mass_pos hn') h₁ h₂, iConvexComb_single, iConvexComb_single] at hs
  fin_cases i <;> norm_num [game] at hs

-- Once action 3/2 occurs, both upper types prefer its lottery to any
-- lower reply. Every such message attracts type 2, whose indifference
-- fixes the probability of 3/2 across all of them.
private theorem same_reply (h : game.IsCheapTalkEquilibrium prior σ ρ) (hm : 0 < mass σ m)
    (h3 : (ρ m).weights 3 ≠ 0) (hi : i ≠ 0) (hn : n ∈ (σ i).weights.support) :
    ρ n = ρ m := by
  obtain ⟨hm₂, hzm⟩ := high h.2 hm h3 (by decide)
  have h4m := no_top h hm
  have h4n := no_top h (mass_pos hn)
  have hn3 : (ρ n).weights 3 ≠ 0 := by
    intro he
    have hs := prefer h.1 hn m
    have hp := ((ρ m).weights_nonneg 3).lt_of_ne' h3
    simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_five] at hs
    fin_cases i <;> simp at hi <;> norm_num [game] at hs <;>
      linarith [hzm 0 (by decide), hzm 1 (by decide), total (ρ m), total (ρ n),
        (ρ n).weights_nonneg 0, (ρ n).weights_nonneg 1]
  obtain ⟨hn₂, hzn⟩ := high h.2 (mass_pos hn) hn3 (by decide)
  have he := (prefer h.1 hm₂ n).antisymm (prefer h.1 hn₂ m)
  simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_five] at he
  norm_num [game] at he
  ext a
  fin_cases a <;> norm_num <;>
    linarith [hzm 0 (by decide), hzm 1 (by decide), hzn 0 (by decide), hzn 1 (by decide),
      total (ρ m), total (ρ n)]

/-- Type zero sends the high report with probability two fifths. The other
two types always send it. -/
@[expose]
noncomputable def mixedAdvice : Experiment (Fin 3) (Fin 2) :=
  ![.duple 0 1 (s := 3 / 5) (t := 2 / 5) (by norm_num) (by norm_num) (by norm_num),
    .single 1, .single 1]

/-- At the high report the mean is `5/4`. Mixing the two nearest actions
with these weights keeps type zero indifferent. -/
@[expose]
noncomputable def mixedReply : Experiment (Fin 2) (Fin 5) :=
  ![.single 0, .duple 2 3 (s := 9 / 13) (t := 4 / 13) (by norm_num) (by norm_num) (by norm_num)]

/-- Both sides randomize in the intermediate equilibrium. -/
theorem isCheapTalkEquilibrium_mixedAdvice :
    game.IsCheapTalkEquilibrium prior mixedAdvice mixedReply := by
  rw [game.isCheapTalkEquilibrium_iff]
  constructor
  · intro i _ m hm n
    fin_cases i <;> fin_cases m <;> simp [mixedAdvice] at hm <;> fin_cases n <;>
      simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_five] <;>
      norm_num [mixedReply, StdSimplex.duple, Finsupp.single_apply, game]
  · intro m a ha c
    rw [iConvexComb_prior, iConvexComb_prior]
    fin_cases m <;> fin_cases a <;>
      norm_num [mixedReply, Finsupp.mem_support_iff, StdSimplex.duple, Finsupp.single_apply] at ha
    all_goals fin_cases c <;> norm_num [mixedAdvice, StdSimplex.duple, Finsupp.single_apply, game]

/-- The equilibrium with a mixed high reply improves both payoffs over babbling. -/
theorem payoffs_mixedAdvice :
    (game.senderPolicyPayoff prior mixedAdvice mixedReply,
      game.receiverPolicyPayoff prior mixedAdvice mixedReply) = (-896 / 975, -7 / 15) := by
  simp only [senderPolicyPayoff, receiverPolicyPayoff, iConvexComb_prior, Experiment.postprocess,
    ← iConvexComb_assoc]
  simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_two, Fin.sum_univ_five]
  norm_num [mixedAdvice, mixedReply, StdSimplex.duple, Finsupp.single_apply, game]

-- At least one type-zero message is answered by zero. No upper type
-- can use it, as its posterior mean is at most one.
private theorem low_reply (h : game.IsCheapTalkEquilibrium prior σ ρ)
    (hm : 0 < mass σ m) (h3 : (ρ m).weights 3 ≠ 0) :
    ∃ n ∈ (σ 0).weights.support, ρ n = .single 0 := by
  obtain ⟨n, hn, hle⟩ := exists_mem_support_weights_le (σ 0) (σ 2)
  have he : ρ n ≠ ρ m := by
    intro he
    have hl := (bounds h.2 (m := n) (a := 3) (he.symm ▸ h3)).1
    have hp := mass_pos hn
    norm_num [mass] at hl hp
    linarith
  exact ⟨n, hn, only_zero h.2 (mass_pos hn)
    (fun h₁ => he (same_reply h hm h3 (by decide : (1 : Fin 3) ≠ 0) h₁))
    (fun h₂ => he (same_reply h hm h3 (by decide : (2 : Fin 3) ≠ 0) h₂))⟩

private theorem reply_cases (h : game.IsCheapTalkEquilibrium prior σ ρ)
    (hm : 0 < mass σ m) (h3 : (ρ m).weights 3 ≠ 0) (hn : n ∈ (σ 0).weights.support) :
    ρ n = .single 0 ∨ ρ n = ρ m := by
  by_cases h₁ : n ∈ (σ 1).weights.support
  · exact .inr (same_reply h hm h3 (by decide) h₁)
  by_cases h₂ : n ∈ (σ 2).weights.support
  · exact .inr (same_reply h hm h3 (by decide) h₂)
  exact .inl (only_zero h.2 (mass_pos hn) h₁ h₂)

private theorem postprocess_upper (h : game.IsCheapTalkEquilibrium prior σ ρ)
    (hm : 0 < mass σ m) (h3 : (ρ m).weights 3 ≠ 0) (hi : i ≠ 0) :
    σ.postprocess ρ i = ρ m :=
  (iConvexComb_congr fun _ hn =>
    same_reply h hm h3 hi (Finsupp.mem_support_iff.mpr hn)).trans (iConvexComb_const _ _)

-- If type zero never shares the upper types' reply, their mean is 3/2.
-- The receiver cannot put any weight on action 1 at that mean.
private theorem separate (h : game.IsCheapTalkEquilibrium prior σ ρ)
    (hm : 0 < mass σ m) (h3 : (ρ m).weights 3 ≠ 0)
    (hs : ∀ n ∈ (σ 0).weights.support, ρ n ≠ ρ m) :
    σ.postprocess ρ = advice.postprocess (.deterministic reply) := by
  have he₀ : σ.postprocess ρ 0 = .single 0 := by
    refine (iConvexComb_congr fun n hn => ?_).trans (iConvexComb_const (σ 0) _)
    have hn' := Finsupp.mem_support_iff.mpr hn
    exact (reply_cases h hm h3 hn').resolve_right (hs n hn')
  have he₁ := postprocess_upper h hm h3 (by decide : (1 : Fin 3) ≠ 0)
  have he₂ := postprocess_upper h hm h3 (by decide : (2 : Fin 3) ≠ 0)
  have he : ρ m = .single 3 := by
    have hr := h.isOptimalRule 2 3
    rw [iConvexComb_prior, iConvexComb_prior, he₀, he₁, he₂] at hr
    norm_num [game] at hr
    have hz := (high h.2 hm h3 (by decide)).2
    ext a
    fin_cases a <;> norm_num <;>
      linarith [hz 0 (by decide), hz 1 (by decide), no_top h hm, total (ρ m),
        (ρ m).weights_nonneg 2]
  funext i
  rw [he] at he₁ he₂
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, he₀, he₁, he₂] <;>
    simp [advice, Experiment.postprocess, Experiment.deterministic, reply]

-- Type zero uses both replies. Its indifference fixes the high lottery.
-- Obedience of the two neighboring actions then determines how often type
-- zero receives each action, without choosing names for the messages.
private theorem shared (h : game.IsCheapTalkEquilibrium prior σ ρ)
    (hm : 0 < mass σ m) (h3 : (ρ m).weights 3 ≠ 0)
    (hn : n ∈ (σ 0).weights.support) (hn' : ρ n = ρ m) :
    σ.postprocess ρ = mixedAdvice.postprocess mixedReply := by
  obtain ⟨l, hl, he⟩ := low_reply h hm h3
  have hs := h.1.payoff_eq (mem_support_prior 0) hl
  rw [he, iConvexComb_single] at hs
  have hr : ρ m = mixedReply 1 := by
    have hu := h.1.payoff_eq (mem_support_prior 0) hn
    rw [hn', ← hs, iConvexComb_eq_univ_sum, Fin.sum_univ_five] at hu
    norm_num [game] at hu
    have hz := (high h.2 hm h3 (by decide)).2
    ext a
    fin_cases a <;> norm_num [mixedReply, StdSimplex.duple, Finsupp.single_apply] <;>
      linarith [hz 0 (by decide), hz 1 (by decide), no_top h hm, total (ρ m)]
  have he₁ := (postprocess_upper h hm h3 (by decide : (1 : Fin 3) ≠ 0)).trans hr
  have he₂ := (postprocess_upper h hm h3 (by decide : (2 : Fin 3) ≠ 0)).trans hr
  have he₀ : σ.postprocess ρ 0 = mixedAdvice.postprocess mixedReply 0 := by
    have hz (a : Fin 5) (ha : a ≠ 0) (ha' : (mixedReply 1).weights a = 0) :
        (σ.postprocess ρ 0).weights a = 0 := by
      rw [Experiment.weights_postprocess]
      refine (iConvexComb_congr fun k hk => ?_).trans (iConvexComb_const (σ 0) 0)
      rcases reply_cases h hm h3 (Finsupp.mem_support_iff.mpr hk) with he' | he'
      · simp [he', Ne.symm ha]
      · rw [he', hr, ha']
    have hz₁ := hz 1 (by decide) (by simp [mixedReply, StdSimplex.duple])
    have hz₄ := hz 4 (by decide) (by simp [mixedReply, StdSimplex.duple])
    have h₂ := h.isOptimalRule 2 3
    have h₃ := h.isOptimalRule 3 2
    rw [iConvexComb_prior, iConvexComb_prior, he₁, he₂] at h₂ h₃
    rw [iConvexComb_eq_univ_sum, Fin.sum_univ_five] at hs
    generalize σ.postprocess ρ 0 = p at hz₁ hz₄ h₂ h₃ hs ⊢
    norm_num [game, mixedReply, StdSimplex.duple, Finsupp.single_apply] at h₂ h₃ hs
    ext a
    rw [Experiment.weights_postprocess, iConvexComb_eq_univ_sum, Fin.sum_univ_two]
    fin_cases a <;> norm_num [mixedAdvice, mixedReply, StdSimplex.duple, Finsupp.single_apply] <;>
      linarith [total p]
  funext i
  fin_cases i
  · exact he₀
  · exact he₁.trans (by simp [mixedAdvice, Experiment.postprocess])
  · exact he₂.trans (by simp [mixedAdvice, Experiment.postprocess])

/-- Every equilibrium induces one of three conditional action laws. This allows
arbitrary message alphabets, duplicate labels, unused labels and randomization
by either player. A constant action need not mean that the messages are independent
of the state. -/
theorem postprocess_cases (h : game.IsCheapTalkEquilibrium prior σ ρ) :
    σ.postprocess ρ = (fun _ => .single 2) ∨
    σ.postprocess ρ = advice.postprocess (.deterministic reply) ∨
    σ.postprocess ρ = mixedAdvice.postprocess mixedReply := by
  by_cases h₃ : ∀ m, 0 < mass σ m → (ρ m).weights 3 = 0
  · exact .inl (funext (pooling h h₃))
  push Not at h₃
  obtain ⟨m, hm, h3⟩ := h₃
  right
  by_cases hs : ∀ n ∈ (σ 0).weights.support, ρ n ≠ ρ m
  · exact .inl (separate h hm h3 hs)
  push Not at hs
  obtain ⟨n, hn, he⟩ := hs
  exact .inr (shared h hm h3 hn he)

private theorem payoffs_pool (he : σ.postprocess ρ = fun _ => .single 2) :
    (game.senderPolicyPayoff prior σ ρ, game.receiverPolicyPayoff prior σ ρ) =
      (-77 / 75, -2 / 3) := by
  simp only [senderPolicyPayoff, receiverPolicyPayoff, he, iConvexComb_single,
    sender_payoffs.2, receiver_payoffs.2]

private theorem payoffs_advice :
    (game.senderPolicyPayoff prior advice (.deterministic reply),
      game.receiverPolicyPayoff prior advice (.deterministic reply)) = (-79 / 150, -1 / 6) := by
  rw [senderPolicyPayoff_deterministic, receiverPolicyPayoff_deterministic]
  exact Prod.ext sender_payoffs.1 receiver_payoffs.1

/-- On every alphabet the equilibrium payoffs belong to this three-point set.
The coordinates are the sender payoff followed by the receiver payoff. -/
theorem payoffs_mem (h : game.IsCheapTalkEquilibrium prior σ ρ) :
    (game.senderPolicyPayoff prior σ ρ, game.receiverPolicyPayoff prior σ ρ) ∈
      ({(-77 / 75, -2 / 3), (-79 / 150, -1 / 6), (-896 / 975, -7 / 15)} : Set (ℝ × ℝ)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases postprocess_cases h with he | he | he
  · exact .inl (payoffs_pool he)
  · right
    left
    simpa only [senderPolicyPayoff, receiverPolicyPayoff, ← he] using payoffs_advice
  · right
    right
    simpa only [senderPolicyPayoff, receiverPolicyPayoff, ← he] using payoffs_mixedAdvice

/-- No cheap-talk equilibrium earns the sender more than the advice partition. -/
theorem senderPolicyPayoff_le (h : game.IsCheapTalkEquilibrium prior σ ρ) :
    game.senderPolicyPayoff prior σ ρ ≤ -79 / 150 := by
  have hp := payoffs_mem h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp
  rcases hp with h' | h' | h' <;> rw [h'.1] <;> norm_num

/-- The same advice partition is also optimal for the receiver. -/
theorem receiverPolicyPayoff_le (h : game.IsCheapTalkEquilibrium prior σ ρ) :
    game.receiverPolicyPayoff prior σ ρ ≤ -1 / 6 := by
  have hp := payoffs_mem h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp
  rcases hp with h' | h' | h' <;> rw [h'.2] <;> norm_num

private theorem pool_mem (m : M) : (-77 / 75, -2 / 3) ∈ game.cheapTalkPayoffs prior M :=
  ⟨_, _, isBestResponse_prior.isCheapTalkEquilibrium (.single m),
    payoffs_pool (by funext i; simp [Experiment.postprocess])⟩

/-- One message permits only the prior action. -/
theorem cheapTalkPayoffs_eq_singleton (M : Type*) [Nonempty M] [Subsingleton M] :
    game.cheapTalkPayoffs prior M = {(-77 / 75, -2 / 3)} := by
  obtain ⟨m⟩ := ‹Nonempty M›
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (pool_mem m))
  rintro _ ⟨σ, ρ, h, rfl⟩
  apply payoffs_pool
  have hc : σ.postprocess ρ 0 = σ.postprocess ρ 1 := by
    unfold Experiment.postprocess
    rw [Subsingleton.elim (σ 0) (σ 1)]
  rcases postprocess_cases h with he | he | he
  · exact he
  · rw [he] at hc
    simp [advice, reply, Experiment.postprocess, Experiment.deterministic,
      StdSimplex.single_injective.eq_iff] at hc
  · rw [he] at hc
    have := congrArg (fun p => p.weights 0) hc
    simp only [Experiment.weights_postprocess, iConvexComb_eq_univ_sum, Fin.sum_univ_two] at this
    norm_num [mixedAdvice, mixedReply, StdSimplex.duple, Finsupp.single_apply] at this

/-- Two messages realize every equilibrium payoff pair attainable on any alphabet. -/
theorem cheapTalkPayoffs_eq (e : Fin 2 ↪ M) :
    game.cheapTalkPayoffs prior M =
      {(-77 / 75, -2 / 3), (-79 / 150, -1 / 6), (-896 / 975, -7 / 15)} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨σ, ρ, h, rfl⟩
    exact payoffs_mem h
  · refine Set.insert_subset (pool_mem (e 0)) ?_
    apply Set.Subset.trans _ (game.cheapTalkPayoffs_mono prior e)
    exact Set.insert_subset ⟨_, _, isCheapTalkEquilibrium_advice, payoffs_advice⟩
      (Set.singleton_subset_iff.mpr ⟨_, _, isCheapTalkEquilibrium_mixedAdvice, payoffs_mixedAdvice⟩)

end

end GameTheoryLib.Examples.BiasedAdvice
