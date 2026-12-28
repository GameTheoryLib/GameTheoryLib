module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.InformationTheory.Coding.UniquelyDecodable

import GameTheoryLib.MathlibExtras.LawOfLargeNumbers
import GameTheoryLib.MathlibExtras.RelativeEntropy
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shannon's source coding theorem

A source draws letters independently from a law `p`. An encoder maps a block of `n` letters to one
of `K` messages, and a decoder tries to recover the block. For large `n`, about `exp (n H)` messages
are enough for a small probability of error, where `H` is the entropy of `p`. With fewer messages,
the probability of error goes to one.

Codes without errors use words of different lengths. Their average length is at least the entropy,
divided by the logarithm of the size of the alphabet.

Logarithms are natural, so entropies and rates are in nats.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras Real Filter Topology

/-- The entropy in nats of a finitely supported law.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §1.1. -/
@[expose] noncomputable def entropy {A : Type*} (p : StdSimplex ℝ A) : ℝ :=
  p.iConvexComb fun a => -log (p.weights a)

/-- Entropy is not negative. -/
theorem entropy_nonneg {A : Type*} (p : StdSimplex ℝ A) : 0 ≤ entropy p := by
  rw [entropy, ← iConvexComb_const p (0 : ℝ)]
  exact iConvexComb_mono fun a _ =>
    neg_nonneg.mpr (log_nonpos (p.weights_nonneg a) (p.weights_apply_le_one a))

/-- **The entropy bound for lossless codes.** Give each value a word over the alphabet `D`, so that
sequences of words can be read in only one way. Then the average length of the word, times the
logarithm of the size of the alphabet, is at least the entropy.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), §§5.3 and 5.5. -/
theorem entropy_le_iConvexComb_length_mul_log {A D : Type*} [Fintype D] [Nonempty D]
    (p : StdSimplex ℝ A) {word : A → List D} (hinj : Function.Injective word)
    (hword : InformationTheory.IsUniquelyDecodable (Set.range word)) :
    entropy p ≤ (p.iConvexComb fun a => ((word a).length : ℝ)) * log (Fintype.card D) := by
  classical
  have hD : (0 : ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  have hpos (a : A) : 0 < (1 / Fintype.card D : ℝ) ^ (word a).length := by positivity
  have hkraft : ∑ a ∈ p.weights.support, (1 / Fintype.card D : ℝ) ^ (word a).length ≤ 1 := by
    rw [← Finset.sum_image (f := fun w : List D => (1 / Fintype.card D : ℝ) ^ w.length)
      hinj.injOn]
    refine InformationTheory.IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one
      fun L₁ L₂ h₁ h₂ => hword L₁ L₂ (fun w hw => ?_) fun w hw => ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (h₁ w hw)
      exact ⟨a, rfl⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (h₂ w hw)
      exact ⟨a, rfl⟩
  have h := sum_mul_log_sum_div_sum_le p.weights.support (a := p.weights)
    (fun a _ => p.weights_nonneg a) (fun a _ => (hpos a).le) fun a _ _ => hpos a
  have htotal : ∑ a ∈ p.weights.support, p.weights a = 1 := p.total
  have hsum : 0 < ∑ a ∈ p.weights.support, (1 / Fintype.card D : ℝ) ^ (word a).length :=
    Finset.sum_pos (fun a _ => hpos a) (p.weights.support_nonempty_iff.mpr p.weights_ne_zero)
  rw [htotal, one_mul] at h
  have h₀ := (log_nonneg ((one_le_div hsum).mpr hkraft)).trans h
  have heq : (p.iConvexComb fun a => ((word a).length : ℝ) * log (Fintype.card D)) - entropy p =
      ∑ a ∈ p.weights.support, p.weights a *
        log (p.weights a / (1 / Fintype.card D : ℝ) ^ (word a).length) := by
    rw [entropy, ← iConvexComb_sub, iConvexComb_eq_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [log_div (Finsupp.mem_support_iff.mp ha) (hpos a).ne', log_pow, one_div, log_inv,
      smul_eq_mul]
    ring
  rw [← heq] at h₀
  simp only [mul_comm _ (log (Fintype.card D : ℝ)), iConvexComb_const_mul] at h₀ ⊢
  exact sub_nonneg.mp h₀

/-- An encoder and a decoder for the values of a source, with messages in `K`. -/
structure SourceCode (A K : Type*) where
  /-- The message for each value. -/
  encode : A → K
  /-- The value that the decoder returns for each message. -/
  decode : K → A

namespace SourceCode

variable {A : Type*} (p : StdSimplex ℝ A)

/-- The probability that the decoder does not return the value of the source. -/
@[expose] noncomputable def errorProb {K : Type*} (c : SourceCode A K) : ℝ :=
  eventWeight p {a | c.decode (c.encode a) ≠ a}

/-- For each `γ ≥ 0`, at most `exp γ` messages are enough to recover all values with probability
at least `exp (-γ)`.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §11.1. -/
theorem exists_errorProb_le {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ (K : ℕ) (c : SourceCode A (Fin K)), (K : ℝ) ≤ exp γ ∧
      c.errorProb p ≤ eventWeight p {a | p.weights a < exp (-γ)} := by
  classical
  let T := p.weights.support.filter fun a => exp (-γ) ≤ p.weights a
  have hT : (T.card : ℝ) ≤ exp γ := by
    have h : T.card * exp (-γ) ≤ 1 := by
      rw [← p.total, Finsupp.sum, ← nsmul_eq_mul]
      exact (Finset.card_nsmul_le_sum T _ _ fun a ha => (Finset.mem_filter.mp ha).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ =>
          p.weights_nonneg a)
    rwa [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos γ)] at h
  obtain ⟨a₀⟩ := p.nonempty
  have hK : 0 < max T.card 1 := lt_max_of_lt_right one_pos
  let e := T.equivFin
  refine ⟨max T.card 1,
    ⟨fun a => if h : a ∈ T then (e ⟨a, h⟩).castLE (le_max_left _ _) else ⟨0, hK⟩,
      fun k => if h : k.val < T.card then e.symm ⟨k, h⟩ else a₀⟩, ?_, ?_⟩
  · rw [Nat.cast_max, Nat.cast_one]
    exact max_le hT (one_le_exp hγ)
  · refine eventWeight_mono fun a ha h => ?_
    by_contra hlt
    have haT : a ∈ T := Finset.mem_filter.mpr ⟨ha, not_lt.mp hlt⟩
    exact h (by simp [haT])

/-- A code with few messages recovers only few values. So it succeeds with a probability of at most
`K exp (-γ)`, plus the probability of the values with weight more than `exp (-γ)`.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §11.1. -/
theorem one_sub_le_errorProb {K : ℕ} (c : SourceCode A (Fin K)) (γ : ℝ) :
    1 - (eventWeight p {a | exp (-γ) < p.weights a} + K * exp (-γ)) ≤ c.errorProb p := by
  classical
  let S : Set A := {a | c.decode (c.encode a) = a}
  have hS : c.errorProb p = 1 - eventWeight p S := eventWeight_compl p S
  have hcover : S ⊆ {a | exp (-γ) < p.weights a} ∪ {a | a ∈ S ∧ p.weights a ≤ exp (-γ)} :=
    fun a ha => (lt_or_ge (exp (-γ)) (p.weights a)).imp id fun h => ⟨ha, h⟩
  have hsmall : eventWeight p {a | a ∈ S ∧ p.weights a ≤ exp (-γ)} ≤ K * exp (-γ) := by
    have h := iConvexComb_indicator p {a | a ∈ S ∧ p.weights a ≤ exp (-γ)} fun _ => 1
    rw [eventWeight, h]
    simp only [mul_one]
    refine (Finset.sum_le_card_nsmul _ _ _ fun a ha => (Finset.mem_filter.mp ha).2.2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (exp_pos _).le
    refine (Finset.card_le_card_of_injOn c.encode (fun _ _ => Finset.mem_univ _)
      fun a ha b hb hab => ?_).trans_eq (Finset.card_fin K)
    have ha := (Finset.mem_filter.mp ha).2.1
    have hb := (Finset.mem_filter.mp hb).2.1
    change c.decode (c.encode a) = a at ha
    change c.decode (c.encode b) = b at hb
    rw [← ha, hab, hb]
  rw [hS]
  linarith [eventWeight_le_add p hcover]

end SourceCode

variable {X : Type*} (p : StdSimplex ℝ X)

/-- A source has the rate `R` if for all large `n`, blocks of `n` letters have codes with at most
`exp (n R)` messages and an arbitrarily small probability of error. -/
@[expose] def IsSourceRate (R : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ (K : ℕ) (c : SourceCode (Fin n → X) (Fin K)),
    (K : ℝ) ≤ exp (n * R) ∧ c.errorProb (independentProduct fun _ => p) ≤ ε

private theorem log_weights_independentProduct {n : ℕ} {x : Fin n → X}
    (hx : x ∈ (independentProduct fun _ => p).weights.support) :
    -log ((independentProduct fun _ => p).weights x) = ∑ i, -log (p.weights (x i)) := by
  replace hx := Finsupp.mem_support_iff.mp hx
  rw [independentProduct_weights] at hx ⊢
  rw [log_prod fun i _ => Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i),
    Finset.sum_neg_distrib]

private theorem weights_pos {A : Type*} {p : StdSimplex ℝ A} {a : A} (ha : a ∈ p.weights.support) :
    0 < p.weights a := (p.weights_nonneg a).lt_of_ne' (Finsupp.mem_support_iff.mp ha)

/-- **Source coding, direct part.** Every rate above the entropy is possible.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §11.1. -/
theorem isSourceRate_of_entropy_lt {R : ℝ} (hR : entropy p < R) : IsSourceRate p R := by
  intro ε hε
  have h := (tendsto_eventWeight_le_sum p (fun x => -log (p.weights x)) hR).eventually
    (eventually_lt_nhds hε)
  refine h.mono fun n hn => ?_
  obtain ⟨K, c, hK, hc⟩ := SourceCode.exists_errorProb_le (independentProduct fun _ : Fin n => p)
    (mul_nonneg n.cast_nonneg ((entropy_nonneg p).trans hR.le))
  refine ⟨K, c, hK, hc.trans ((eventWeight_mono fun x hx h => ?_).trans hn.le)⟩
  rw [Set.mem_ofPred_eq] at h ⊢
  rw [← log_weights_independentProduct p hx]
  linarith [(log_lt_iff_lt_exp (weights_pos hx)).mpr h]

/-- **Source coding, strong converse.** Below the entropy, the probability of error of every
sequence of codes goes to one.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §11.1. -/
theorem eventually_le_errorProb_of_lt_entropy {R : ℝ} (hR : R < entropy p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : ℕ) (c : SourceCode (Fin n → X) (Fin K)), (K : ℝ) ≤ exp (n * R) →
      1 - ε ≤ c.errorProb (independentProduct fun _ => p) := by
  obtain ⟨r, hr, hr'⟩ := exists_between hR
  have h₁ := (tendsto_eventWeight_sum_le p (fun x => -log (p.weights x)) hr').eventually
    (eventually_lt_nhds (half_pos hε))
  have h₂ : Tendsto (fun n : ℕ => exp (n * (R - r))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.mpr hr))
  filter_upwards [h₁, h₂.eventually (eventually_lt_nhds (half_pos hε))] with n h₁ h₂ K c hK
  have h := c.one_sub_le_errorProb (independentProduct fun _ => p) (n * r)
  have hset : eventWeight (independentProduct fun _ : Fin n => p)
      {x | exp (-(n * r)) < (independentProduct fun _ => p).weights x} ≤ ε / 2 := by
    refine (eventWeight_mono fun x hx h => ?_).trans h₁.le
    rw [Set.mem_ofPred_eq] at h ⊢
    rw [← log_weights_independentProduct p hx]
    linarith [(lt_log_iff_exp_lt (weights_pos hx)).mpr h]
  have hcard : K * exp (-(n * r)) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_right hK (exp_pos _).le).trans (le_trans (le_of_eq ?_) h₂.le)
    rw [← exp_add]
    ring_nf
  linarith

/-- **Shannon's source coding theorem.** The entropy is the least rate at which blocks of
independent letters can be compressed with an arbitrarily small probability of error.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §11.1. -/
theorem isGLB_isSourceRate : IsGLB {R | IsSourceRate p R} (entropy p) := by
  refine ⟨fun R hR => ?_, fun b hb => ?_⟩
  · by_contra! hlt
    obtain ⟨n, ⟨K, c, hK, hc⟩, h⟩ := ((hR (1 / 4) (by norm_num)).and
      (eventually_le_errorProb_of_lt_entropy p hlt (ε := 1 / 4) (by norm_num))).exists
    linarith [h K c hK]
  · exact le_of_forall_gt_imp_ge_of_dense fun R hR => hb (isSourceRate_of_entropy_lt p hR)

end

end GameTheoryLib
