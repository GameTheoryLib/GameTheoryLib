module

public import GameTheoryLib.MathlibExtras.MutualInformation
public import GameTheoryLib.MathlibExtras.StdSimplex

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import GameTheoryLib.MathlibExtras.LawOfLargeNumbers
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shannon's channel coding theorem

A sender wants to transmit one of `K` messages over a noisy channel. The encoder gives each message
an input, and the decoder guesses the message from the output. If the channel can be used `n` times
with independent noise, then about `exp (n C)` messages can be sent reliably, where `C` is the
capacity of the channel.

For the direct part, input words are added one by one as long as the decoder can still recognize
them. For the converse, the relative entropy between the outputs of a code and a fixed law
bounds the number of messages.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Real Filter Topology

/-- An encoder and a decoder for messages in `K`, over a channel from `A` to `B`. -/
structure ChannelCode (A B K : Type*) where
  /-- The input word for each message. -/
  encode : K → A
  /-- The message that the decoder returns for each output. -/
  decode : B → K

namespace ChannelCode

variable {A B K : Type*}

/-- The probability that the decoder does not return the message `k`, if `k` is sent. -/
@[expose] noncomputable def errorProb (c : ChannelCode A B K) (W : A → StdSimplex ℝ B)
    (k : K) : ℝ :=
  eventWeight (W (c.encode k)) {b | c.decode b ≠ k}

/-- **Feinstein's lemma.** Let `t` be a threshold for the likelihood ratio between the channel and
the law of the output. There is a code for `K` messages whose probability of error, for each
message, is at most the probability that the ratio does not exceed `t`, plus `K / t`.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §18.4. -/
theorem exists_errorProb_le (W : A → StdSimplex ℝ B) (p : StdSimplex ℝ A) {t : ℝ} (ht : 0 < t)
    (K : ℕ) [NeZero K] :
    ∃ c : ChannelCode A B (Fin K), ∀ k, c.errorProb W k ≤
      (p.iConvexComb fun a =>
        eventWeight (W a) {b | (W a).weights b ≤ t * (p.iConvexComb W).weights b}) + K / t := by
  classical
  let q := p.iConvexComb W
  let good (a : A) : Set B := {b | t * q.weights b < (W a).weights b}
  let ε := (p.iConvexComb fun a => eventWeight (W a) (good a)ᶜ) + K / t
  -- Add the input words one by one, with disjoint sets of outputs.
  have key (m : ℕ) (hm : m ≤ K) : ∃ (w : Fin m → A) (D : Fin m → Set B),
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧ (∀ i, D i ⊆ good (w i)) ∧
        ∀ i, 1 - ε ≤ eventWeight (W (w i)) (D i) := by
    induction m with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨w, D, hD, hgood, hw⟩ := ih (Nat.le_of_succ_le hm)
      let U : Set B := ⋃ i, D i
      have hq (i : Fin m) : eventWeight q (D i) ≤ 1 / t := by
        have hsum := iConvexComb_indicator q (D i) fun _ => 1
        simp only [mul_one] at hsum
        rw [eventWeight, hsum, le_div_iff₀ ht, Finset.sum_mul]
        have hlt {b : B} (hb : b ∈ q.weights.support.filter (· ∈ D i)) :
            t * q.weights b < (W (w i)).weights b := hgood i (Finset.mem_filter.mp hb).2
        refine (Finset.sum_le_sum fun b hb => (mul_comm _ _).trans_le (hlt hb).le).trans ?_
        refine (Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun b _ _ =>
          (W (w i)).weights_nonneg b).trans_eq (W (w i)).total
        exact Finsupp.mem_support_iff.mpr
          ((mul_nonneg ht.le (q.weights_nonneg b)).trans_lt (hlt hb)).ne'
      have hU : eventWeight q U ≤ K / t := by
        have h : eventWeight q U ≤ ∑ i, eventWeight q (D i) := by
          simp only [eventWeight]
          rw [← iConvexComb_finsetSum]
          refine iConvexComb_mono fun b _ => ?_
          have h₀ (i : Fin m) : 0 ≤ (D i).indicator (fun _ => (1 : ℝ)) b :=
            Set.indicator_nonneg (fun _ _ => zero_le_one) b
          by_cases hb : b ∈ U
          · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
            rw [Set.indicator_of_mem hb]
            exact (Set.indicator_of_mem hi fun _ => (1 : ℝ)).ge.trans
              (Finset.single_le_sum (f := fun i => (D i).indicator (fun _ => (1 : ℝ)) b)
                (fun i _ => h₀ i) (Finset.mem_univ i))
          · rw [Set.indicator_of_notMem hb]
            exact Finset.sum_nonneg fun i _ => h₀ i
        refine h.trans ((Finset.sum_le_sum fun i _ => hq i).trans ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_succ_le hm)) ht.le
      obtain ⟨a, ha⟩ : ∃ a, 1 - ε ≤ eventWeight (W a) (good a \ U) := by
        by_contra! h
        obtain ⟨a₀, ha₀⟩ := p.weights.support_nonempty_iff.mpr p.weights_ne_zero
        have h₁ (a : A) : ε < eventWeight (W a) (good a)ᶜ + eventWeight (W a) U := by
          have hc := eventWeight_compl (W a) (good a \ U)
          have := eventWeight_le_add (W a) (s := (good a \ U)ᶜ) (t := (good a)ᶜ) (u := U)
            fun b hb => by
              by_cases hbU : b ∈ U
              · exact .inr hbU
              · exact .inl fun hg => hb ⟨hg, hbU⟩
          linarith [h a]
        have h₂ : (p.iConvexComb fun a => eventWeight (W a) (good a)ᶜ + eventWeight (W a) U) ≤
            ε := by
          rw [show (fun a => eventWeight (W a) (good a)ᶜ + eventWeight (W a) U) =
            fun a => eventWeight (W a) (good a)ᶜ - -1 * eventWeight (W a) U from
              funext fun a => by ring, iConvexComb_sub, iConvexComb_const_mul,
            ← eventWeight_iConvexComb]
          linarith
        have h₃ : ε < p.iConvexComb fun a =>
            eventWeight (W a) (good a)ᶜ + eventWeight (W a) U := by
          rw [← iConvexComb_const p ε, iConvexComb_eq_sum, iConvexComb_eq_sum]
          exact Finset.sum_lt_sum_of_nonempty ⟨a₀, ha₀⟩ fun a ha =>
            mul_lt_mul_of_pos_left (h₁ a)
              ((p.weights_nonneg a).lt_of_ne' (Finsupp.mem_support_iff.mp ha))
        exact absurd h₂ (not_le.mpr h₃)
      have hdisj (i : Fin m) : Disjoint (good a \ U) (D i) :=
        Set.disjoint_left.mpr fun b hb hi => hb.2 (Set.mem_iUnion.mpr ⟨i, hi⟩)
      refine ⟨Fin.cons a w, Fin.cons (good a \ U) D, fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
      · cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j => simpa using hdisj j
        | succ i =>
          cases j using Fin.cases with
          | zero => simpa using (hdisj i).symm
          | succ j => simpa using hD i j fun h => hij (congrArg _ h)
      · cases i using Fin.cases with
        | zero => simp
        | succ i => simpa using hgood i
      · cases i using Fin.cases with
        | zero => simpa using ha
        | succ i => simpa using hw i
  obtain ⟨w, D, hD, -, hw⟩ := key K le_rfl
  refine ⟨⟨w, fun b => if h : ∃ k, b ∈ D k then h.choose else 0⟩, fun k => ?_⟩
  have hdec (b : B) (hb : b ∈ D k) : (if h : ∃ k, b ∈ D k then h.choose else 0) = k := by
    have h : ∃ k, b ∈ D k := ⟨k, hb⟩
    rw [dite_eq_left h]
    by_contra hne
    exact Set.disjoint_left.mp (hD _ _ hne) h.choose_spec hb
  have h₁ : errorProb ⟨w, fun b => if h : ∃ k, b ∈ D k then h.choose else 0⟩ W k ≤
      eventWeight (W (w k)) (D k)ᶜ :=
    eventWeight_mono fun b _ (hb : _ ≠ k) hbD => hb (hdec b hbD)
  have h₂ : (fun a => eventWeight (W a) (good a)ᶜ) = fun a =>
      eventWeight (W a) {b | (W a).weights b ≤ t * (p.iConvexComb W).weights b} := by
    funext a
    congr 1
    ext b
    change ¬ t * q.weights b < (W a).weights b ↔ _
    exact not_lt
  rw [← h₂]
  rw [eventWeight_compl] at h₁
  linarith [hw k]

/-- **The converse for a single use.** Let all messages be equally likely. The number of messages is
limited by the average probability of error and by the average relative entropy of the outputs with
respect to any law `v`. This is a form of Fano's inequality.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §17.4. -/
theorem one_sub_mul_log_card_le [Fintype B] [Fintype K] [Nonempty K] (c : ChannelCode A B K)
    (W : A → StdSimplex ℝ B) {v : StdSimplex ℝ B}
    (hv : ∀ k b, 0 < (W (c.encode k)).weights b → 0 < v.weights b) :
    (1 - (∑ k, c.errorProb W k) / Fintype.card K) * log (Fintype.card K) ≤
      (∑ k, relEntropy (W (c.encode k)) v) / Fintype.card K + log 2 := by
  classical
  let N : ℝ := Fintype.card K
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let P (z : K × B) : ℝ := (W (c.encode z.1)).weights z.2 / N
  let Q (z : K × B) : ℝ := v.weights z.2 / N
  let S : Finset (K × B) := {z | c.decode z.2 = z.1}
  have hP (z : K × B) : 0 ≤ P z := div_nonneg ((W _).weights_nonneg _) hN.le
  have hQ (z : K × B) : 0 ≤ Q z := div_nonneg (v.weights_nonneg _) hN.le
  have hPQ (z : K × B) (h : 0 < P z) : 0 < Q z :=
    div_pos (hv z.1 z.2 ((div_pos_iff_of_pos_right hN).mp h)) hN
  let s := ∑ z ∈ S, P z
  have hPtotal : ∑ z, P z = 1 := by
    simp only [P, ← Finset.sum_div, Fintype.sum_prod_type, StdSimplex.total_of_fintype,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hN.ne'
  have hQtotal : ∑ z, Q z = 1 := by
    simp only [Q, ← Finset.sum_div, Fintype.sum_prod_type, StdSimplex.total_of_fintype,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hN.ne'
  have hs : s = 1 - (∑ k, c.errorProb W k) / N := by
    have h (k : K) : c.errorProb W k =
        1 - ∑ b with c.decode b = k, (W (c.encode k)).weights b := by
      have := eventWeight_compl (W (c.encode k)) {b | c.decode b = k}
      rw [eventWeight_eq_sum _ {b | c.decode b = k}] at this
      change eventWeight (W (c.encode k)) {b | c.decode b = k}ᶜ = _
      simpa only [Set.mem_ofPred_eq] using this
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, sub_div]
    rw [div_self hN.ne', sub_sub_cancel]
    simp only [s, S, P, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_div,
      ite_div, zero_div]
  have hsc : ∑ z ∈ Sᶜ, P z = 1 - s := by rw [← hPtotal, ← Finset.sum_add_sum_compl S P]; ring
  have hQS : ∑ z ∈ S, Q z = 1 / N := by
    simp only [S, Q, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [← Finset.sum_div, StdSimplex.total_of_fintype]
  have hs₀ : 0 ≤ s := Finset.sum_nonneg fun z _ => hP z
  have hs₁ : 0 ≤ 1 - s := hsc ▸ Finset.sum_nonneg fun z _ => hP z
  have h₁ : s * log s + s * log N ≤ ∑ z ∈ S, P z * log (P z / Q z) := by
    refine le_of_eq_of_le ?_ (sum_mul_log_sum_div_sum_le S (fun z _ => hP z) (fun z _ => hQ z)
      fun z _ => hPQ z)
    rw [hQS, div_div_eq_mul_div, div_one]
    rcases hs₀.eq_or_lt with h | h
    · simp [← h, s]
    · rw [log_mul h.ne' hN.ne', mul_add]
  have h₂ : (1 - s) * log (1 - s) ≤ ∑ z ∈ Sᶜ, P z * log (P z / Q z) := by
    refine le_trans ?_ (sum_mul_log_sum_div_sum_le Sᶜ (fun z _ => hP z) (fun z _ => hQ z)
      fun z _ => hPQ z)
    rw [hsc]
    rcases hs₁.eq_or_lt with h | h
    · simp [← h]
    refine mul_le_mul_of_nonneg_left (log_le_log h ?_) h.le
    have hpos : 0 < ∑ z ∈ Sᶜ, Q z := by
      obtain ⟨z, hz, hz'⟩ := Finset.exists_lt_of_sum_lt (s := Sᶜ) (f := fun _ => (0 : ℝ))
        (g := P) (by simpa [hsc] using h)
      exact Finset.sum_pos' (fun z _ => hQ z) ⟨z, hz, hPQ z hz'⟩
    rw [le_div_iff₀ hpos]
    refine mul_le_of_le_one_right h.le ?_
    rw [← hQtotal]
    exact Finset.sum_le_univ_sum_of_nonneg hQ
  have hD : ∑ z, P z * log (P z / Q z) = (∑ k, relEntropy (W (c.encode k)) v) / N := by
    simp only [P, Q, div_div_div_cancel_right₀ hN.ne', Fintype.sum_prod_type, relEntropy,
      div_mul_eq_mul_div, ← Finset.sum_div]
  have h₃ := binEntropy_le_log_two (p := s)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog] at h₃
  rw [← hs, ← hD, ← Finset.sum_add_sum_compl S]
  linarith

end ChannelCode

variable {X Y : Type*}

/-- Use a channel `n` times. Given the input word, the outputs are independent. -/
@[expose] noncomputable def blockChannel (W : X → StdSimplex ℝ Y) (n : ℕ) :
    (Fin n → X) → StdSimplex ℝ (Fin n → Y) :=
  fun x => independentProduct fun i => W (x i)

/-- A channel has the rate `R` if for all large `n`, some code sends at least `exp (n R)` messages
with `n` uses of the channel, and the probability of error is arbitrarily small for each message. -/
@[expose] def IsChannelRate (W : X → StdSimplex ℝ Y) (R : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ (K : ℕ) (c : ChannelCode (Fin n → X) (Fin n → Y) (Fin K)),
    exp (n * R) ≤ K ∧ ∀ k, c.errorProb (blockChannel W n) k ≤ ε

/-- If the letters of the input word are independent draws from `p`, then the letters of the output
are independent draws from the law of a single output. -/
theorem iConvexComb_blockChannel (W : X → StdSimplex ℝ Y) (p : StdSimplex ℝ X) (n : ℕ) :
    (independentProduct fun _ : Fin n => p).iConvexComb (blockChannel W n) =
      independentProduct fun _ => p.iConvexComb W :=
  iConvexComb_independentProduct_kernel (fun _ => p) fun _ => W

variable [Fintype Y] (W : X → StdSimplex ℝ Y)

/-- With `n` uses of a channel, the capacity is at most `n` times as large.

Reference: Cover & Thomas, *Elements of Information Theory* (2nd ed., 2006), Lemma 7.9.2. -/
theorem capacity_blockChannel_le (n : ℕ) : capacity (blockChannel W n) ≤ n * capacity W := by
  refine Real.iSup_le (fun p => ?_) (mul_nonneg n.cast_nonneg (capacity_nonneg W))
  let m (i : Fin n) : StdSimplex ℝ X := p.map fun x => x i
  have hm {x : Fin n → X} (hx : x ∈ p.weights.support) (i : Fin n) (y : Y)
      (h : 0 < (W (x i)).weights y) : 0 < ((m i).iConvexComb W).weights y := by
    rw [show (m i).iConvexComb W = p.iConvexComb fun x => W (x i) from iConvexComb_map _ _ _]
    exact weights_iConvexComb_pos (f := fun x : Fin n → X => W (x i)) hx h
  calc mutualInfo (blockChannel W n) p
      ≤ p.iConvexComb fun x => relEntropy (blockChannel W n x)
          (independentProduct fun i => (m i).iConvexComb W) := by
        refine mutualInfo_le_iConvexComb_relEntropy _ p fun y hy => ?_
        rw [independentProduct_weights]
        obtain ⟨x, hx, hxy⟩ : ∃ x ∈ p.weights.support, 0 < (blockChannel W n x).weights y := by
          by_contra! h
          rw [weights_iConvexComb_apply] at hy
          exact absurd ((iConvexComb_mono h).trans_eq (iConvexComb_const p 0)) (not_le.mpr hy)
        rw [blockChannel, independentProduct_weights] at hxy
        exact Finset.prod_pos fun i _ => hm hx i _ (((W _).weights_nonneg _).lt_of_ne'
          (Finset.prod_ne_zero_iff.mp hxy.ne' i (Finset.mem_univ i)))
    _ = ∑ i, mutualInfo W (m i) := by
        simp only [mutualInfo]
        have (i : Fin n) : ((m i).iConvexComb fun x => relEntropy (W x) ((m i).iConvexComb W)) =
            p.iConvexComb fun x => relEntropy (W (x i)) ((m i).iConvexComb W) :=
          iConvexComb_map _ _ _
        simp only [this]
        rw [← iConvexComb_finsetSum]
        refine iConvexComb_congr fun x hx => ?_
        exact relEntropy_independentProduct (hm (Finsupp.mem_support_iff.mpr hx))
    _ ≤ ∑ _ : Fin n, capacity W := Finset.sum_le_sum fun i _ => mutualInfo_le_capacity W _
    _ = n * capacity W := by simp

/-- **Channel coding, weak converse.** For `n` uses of a channel with capacity `C`, a code for `K`
messages with an average probability of error `ε` satisfies `(1 - ε) log K ≤ n C + log 2`.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §17.4. -/
theorem one_sub_mul_log_card_le_capacity {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (c : ChannelCode (Fin n → X) (Fin n → Y) K) :
    (1 - (∑ k, c.errorProb (blockChannel W n) k) / Fintype.card K) * log (Fintype.card K) ≤
      n * capacity W + log 2 := by
  let p (i : Fin n) : StdSimplex ℝ X := empiricalLaw fun k => c.encode k i
  have hx (k : K) (i : Fin n) : c.encode k i ∈ (p i).weights.support := by
    classical
    rw [Finsupp.mem_support_iff, ← iConvexComb_weights_single, iConvexComb_empiricalLaw]
    refine (div_pos (Finset.sum_pos' (fun j _ => StdSimplex.weights_nonneg _)
      ⟨k, Finset.mem_univ k, ?_⟩) (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    simp
  have hpos (k : K) (i : Fin n) (y : Y) (h : 0 < (W (c.encode k i)).weights y) :
      0 < ((p i).iConvexComb W).weights y := weights_iConvexComb_pos (hx k i) h
  refine (c.one_sub_mul_log_card_le (blockChannel W n)
    (v := independentProduct fun i => (p i).iConvexComb W) fun k y h => ?_).trans ?_
  · rw [blockChannel, independentProduct_weights] at h
    rw [independentProduct_weights]
    exact Finset.prod_pos fun i _ => hpos k i _ (((W _).weights_nonneg _).lt_of_ne'
      (Finset.prod_ne_zero_iff.mp h.ne' i (Finset.mem_univ i)))
  refine add_le_add_left ?_ _
  simp only [blockChannel, relEntropy_independentProduct (hpos _)]
  rw [Finset.sum_comm, Finset.sum_div]
  calc ∑ i, (∑ k, relEntropy (W (c.encode k i)) ((p i).iConvexComb W)) / Fintype.card K
      = ∑ i, mutualInfo W (p i) := Finset.sum_congr rfl fun i _ => by
        rw [mutualInfo, iConvexComb_empiricalLaw]
    _ ≤ ∑ _ : Fin n, capacity W := Finset.sum_le_sum fun i _ => mutualInfo_le_capacity W _
    _ = n * capacity W := by simp

/-- **Channel coding, direct part.** Every rate below the mutual information of some law of the
input is possible.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §19.2. -/
theorem isChannelRate_of_lt_mutualInfo {p : StdSimplex ℝ X} {R : ℝ} (hR : R < mutualInfo W p) :
    IsChannelRate W R := by
  intro ε hε
  -- For a rate that is not positive, a single message is enough.
  rcases le_or_gt R 0 with hR₀ | hR₀
  · obtain ⟨x⟩ := p.nonempty
    refine .of_forall fun n => ⟨1, ⟨fun _ _ => x, fun _ => 0⟩, ?_, fun k => ?_⟩
    · rw [Nat.cast_one, exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hR₀
    · refine le_trans (le_of_eq ?_) hε.le
      simp [ChannelCode.errorProb, eventWeight, Subsingleton.elim _ k]
  obtain ⟨r, hr, hr'⟩ := exists_between hR
  let q := p.iConvexComb W
  -- The joint law of an input and its output.
  let J : StdSimplex ℝ (X × Y) := p.iConvexComb fun x => (W x).map (Prod.mk x)
  let f (z : X × Y) : ℝ := log ((W z.1).weights z.2 / q.weights z.2)
  have hJ : J.iConvexComb f = mutualInfo W p := by
    rw [← iConvexComb_assoc]
    simp only [iConvexComb_map]
    exact iConvexComb_congr fun x _ => iConvexComb_eq_univ_sum (W x) _
  have h₁ := (tendsto_eventWeight_sum_le J f (hJ.symm ▸ hr')).eventually
    (eventually_lt_nhds (half_pos hε))
  have h₂ : Tendsto (fun n : ℕ => 2 * exp (n * (R - r))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg
      (sub_neg.mpr hr))).const_mul 2
  filter_upwards [h₁, h₂.eventually (eventually_lt_nhds (half_pos hε))] with n h₁ h₂
  have hone : 1 ≤ exp (n * R) := one_le_exp (mul_nonneg n.cast_nonneg hR₀.le)
  have : NeZero ⌈exp (n * R)⌉₊ := ⟨(Nat.ceil_pos.mpr (exp_pos _)).ne'⟩
  obtain ⟨c, hc⟩ := ChannelCode.exists_errorProb_le (blockChannel W n)
    (independentProduct fun _ => p) (exp_pos (n * r)) ⌈exp (n * R)⌉₊
  refine ⟨_, c, Nat.le_ceil _, fun k => (hc k).trans ?_⟩
  have hcard : (⌈exp (n * R)⌉₊ : ℝ) / exp (n * r) ≤ ε / 2 := by
    refine le_trans ?_ h₂.le
    rw [div_le_iff₀ (exp_pos _), mul_assoc, ← exp_add, mul_sub, sub_add_cancel]
    linarith [Nat.ceil_lt_add_one (exp_pos (n * R)).le]
  have hJn : (independentProduct fun _ : Fin n => J) =
      (independentProduct fun _ : Fin n => p).iConvexComb fun x =>
        (blockChannel W n x).map fun y i => (x i, y i) := by
    rw [← iConvexComb_independentProduct_kernel (fun _ : Fin n => p) fun _ x =>
      (W x).map (Prod.mk x)]
    congr 1
    funext x
    exact (map_independentProduct (fun i => W (x i)) fun i => Prod.mk (x i)).symm
  have hbad : ((independentProduct fun _ : Fin n => p).iConvexComb fun x =>
      eventWeight (blockChannel W n x) {y | (blockChannel W n x).weights y ≤ exp (n * r) *
        ((independentProduct fun _ => p).iConvexComb (blockChannel W n)).weights y}) ≤ ε / 2 := by
    refine le_trans ?_ h₁.le
    rw [hJn, eventWeight_iConvexComb, iConvexComb_blockChannel]
    refine iConvexComb_mono fun x hx => ?_
    rw [eventWeight_map]
    refine eventWeight_mono fun y hy h => ?_
    rw [Set.mem_ofPred_eq, blockChannel, independentProduct_weights,
      independentProduct_weights] at h
    replace hx := Finsupp.mem_support_iff.mp hx
    replace hy := Finsupp.mem_support_iff.mp hy
    rw [independentProduct_weights] at hx
    rw [blockChannel, independentProduct_weights] at hy
    have hy (i : Fin n) : 0 < (W (x i)).weights (y i) :=
      ((W _).weights_nonneg _).lt_of_ne' (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i))
    have hq (i : Fin n) : 0 < q.weights (y i) := weights_iConvexComb_pos
      (Finsupp.mem_support_iff.mpr (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i))) (hy i)
    change ∑ i, log ((W (x i)).weights (y i) / q.weights (y i)) ≤ n * r
    rw [← log_prod fun i _ => (div_pos (hy i) (hq i)).ne', Finset.prod_div_distrib,
      log_le_iff_le_exp (div_pos (Finset.prod_pos fun i _ => hy i)
        (Finset.prod_pos fun i _ => hq i)), div_le_iff₀ (Finset.prod_pos fun i _ => hq i)]
    exact h
  linarith

/-- **Channel coding, converse.** No rate exceeds the capacity. -/
theorem IsChannelRate.le_capacity {W : X → StdSimplex ℝ Y} {R : ℝ}
    (h : IsChannelRate W R) : R ≤ capacity W := by
  by_contra! hlt
  have hC := capacity_nonneg W
  have hR : 0 < R := hC.trans_lt hlt
  have hδ : 0 < (R - capacity W) / 2 := half_pos (sub_pos.mpr hlt)
  obtain ⟨n, ⟨K, c, hK, hc⟩, hn⟩ := ((h _ (div_pos hδ hR)).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hδ).eventually
      (eventually_gt_atTop (log 2)))).exists
  have hK₀ : (0 : ℝ) < K := (exp_pos _).trans_le hK
  have : Nonempty (Fin K) := ⟨⟨0, Nat.cast_pos.mp hK₀⟩⟩
  have hconv := one_sub_mul_log_card_le_capacity W c
  rw [Fintype.card_fin] at hconv
  have hlog : n * R ≤ log K := (le_log_iff_exp_le hK₀).mpr hK
  have hmean : (∑ k, c.errorProb (blockChannel W n) k) / K ≤ (R - capacity W) / 2 / R := by
    rw [div_le_iff₀ hK₀]
    refine (Finset.sum_le_sum fun k _ => hc k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hone : 0 ≤ 1 - (R - capacity W) / 2 / R := by
    rw [sub_nonneg, div_le_one hR]
    linarith
  have h₁ : (1 - (R - capacity W) / 2 / R) * (n * R) ≤ n * capacity W + log 2 :=
    ((mul_le_mul_of_nonneg_left hlog hone).trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left hmean 1) ((mul_nonneg n.cast_nonneg hR.le).trans hlog))).trans hconv
  have h₂ : (1 - (R - capacity W) / 2 / R) * (n * R) = n * capacity W +
      n * ((R - capacity W) / 2) := by
    field_simp
    ring
  linarith

/-- **Shannon's channel coding theorem.** The capacity, which is the largest mutual information of a
single use, is the largest rate at which messages can be sent with an arbitrarily small probability
of error.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §19.2. -/
theorem isLUB_isChannelRate [Nonempty X] : IsLUB {R | IsChannelRate W R} (capacity W) := by
  refine ⟨fun R hR => IsChannelRate.le_capacity hR, fun b hb => ?_⟩
  have : Nonempty (StdSimplex ℝ X) := ⟨.single (Classical.arbitrary X)⟩
  refine le_of_forall_lt_imp_le_of_dense fun R hR => ?_
  obtain ⟨p, hp⟩ := (lt_ciSup_iff (bddAbove_range_mutualInfo W)).mp hR
  exact hb (isChannelRate_of_lt_mutualInfo W hp)

end

end GameTheoryLib.MathlibExtras
