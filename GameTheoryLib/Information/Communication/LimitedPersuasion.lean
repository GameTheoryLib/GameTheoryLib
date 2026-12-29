module

public import GameTheoryLib.Information.Coding.Channel
public import GameTheoryLib.Information.Coding.Source
public import GameTheoryLib.Information.Communication.Persuasion
public import GameTheoryLib.Information.Experiments.Posterior

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import GameTheoryLib.MathlibExtras.LawOfLargeNumbers
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Persuasion over a noisy channel

A sender and a receiver play `n` independent copies of a persuasion game. The sender sees all the
states, but can only use a noisy channel `k` times. The receiver sees the outputs, forms beliefs and
chooses an action in each copy.

No strategy gives the sender more per copy than the best splitting of the prior that reveals at most
`k / n` times the capacity of the channel. This bound holds for every `n` and `k`.

Shannon's coding theorems say what the sender can reach. If the entropy of the signals of an
experiment is less than the capacity per copy, the sender can compress the signals and send them
reliably. The receiver does not have to believe the decoder. They only maximize their own payoff,
and the payoff that the decoder offers them forces them to follow it in almost all copies.

Reference: Le Treust & Tomala, *Persuasion with limited communication capacity* (2019). They prove
more: for large `n`, the sender reaches the upper bound itself. This needs lossy source coding,
which is not in the library.
-/

namespace GameTheoryLib.PersuasionGame

public section

open Convexity MathlibExtras Real Filter Topology

variable {Ω A S X Y : Type*} (G : PersuasionGame Ω A)

/-- Play `n` copies of the game at once. Payoffs are averages over the copies.

Reference: Le Treust & Tomala, *Persuasion with limited communication capacity* (2019), §2.1. -/
@[expose] noncomputable def copies (n : ℕ) : PersuasionGame (Fin n → Ω) (Fin n → A) where
  senderPayoff ω a := (∑ t, G.senderPayoff (ω t) (a t)) / n
  receiverPayoff ω a := (∑ t, G.receiverPayoff (ω t) (a t)) / n

/-- The best payoff of the sender over all splittings of the prior `μ` into beliefs, if the entropy
may fall by at most `c` on average.

Reference: Le Treust & Tomala, *Persuasion with limited communication capacity* (2019),
Definition 2.4. The receiver breaks ties in favor of the sender here, and against them there. -/
@[expose] noncomputable def limitedValue (μ : StdSimplex ℝ Ω) (c : ℝ) : ℝ :=
  ⨆ τ : {τ : StdSimplex ℝ (StdSimplex ℝ Ω) //
    τ.sConvexComb = μ ∧ entropy μ - τ.iConvexComb entropy ≤ c}, τ.1.iConvexComb G.senderValue

section Value

variable [Finite Ω] [Finite A] [Nonempty A] {μ : StdSimplex ℝ Ω} {c : ℝ}

private theorem bddAbove_limited (μ : StdSimplex ℝ Ω) (c : ℝ) :
    BddAbove (Set.range fun τ : {τ : StdSimplex ℝ (StdSimplex ℝ Ω) //
      τ.sConvexComb = μ ∧ entropy μ - τ.iConvexComb entropy ≤ c} =>
        τ.1.iConvexComb G.senderValue) := by
  refine ⟨concaveEnvelope G.senderValue μ, ?_⟩
  rintro _ ⟨⟨τ, rfl, -⟩, rfl⟩
  exact iConvexComb_le_concaveEnvelope G.bddAbove_range_senderValue τ

/-- A splitting that reveals at most `c` gives the sender at most the limited value. -/
theorem iConvexComb_le_limitedValue {τ : StdSimplex ℝ (StdSimplex ℝ Ω)} (hτ : τ.sConvexComb = μ)
    (hc : entropy μ - τ.iConvexComb entropy ≤ c) :
    τ.iConvexComb G.senderValue ≤ G.limitedValue μ c :=
  le_ciSup (G.bddAbove_limited μ c) ⟨τ, hτ, hc⟩

omit [Finite Ω] [Finite A] [Nonempty A] in
/-- To bound the limited value, bound the payoff of every splitting that reveals at most `c`. -/
theorem limitedValue_le (hc : 0 ≤ c) {v : ℝ} (h : ∀ τ : StdSimplex ℝ (StdSimplex ℝ Ω),
    τ.sConvexComb = μ → entropy μ - τ.iConvexComb entropy ≤ c → τ.iConvexComb G.senderValue ≤ v) :
    G.limitedValue μ c ≤ v :=
  have : Nonempty {τ : StdSimplex ℝ (StdSimplex ℝ Ω) //
      τ.sConvexComb = μ ∧ entropy μ - τ.iConvexComb entropy ≤ c} :=
    ⟨⟨.single μ, sConvexComb_single μ, by simpa using hc⟩⟩
  ciSup_le fun τ => h τ.1 τ.2.1 τ.2.2

/-- With more capacity, the sender can only gain. -/
theorem limitedValue_mono (hc : 0 ≤ c) {d : ℝ} (hcd : c ≤ d) :
    G.limitedValue μ c ≤ G.limitedValue μ d :=
  G.limitedValue_le hc fun _ h₁ h₂ => G.iConvexComb_le_limitedValue h₁ (h₂.trans hcd)

/-- A limit on the information never helps the sender. -/
theorem limitedValue_le_concaveEnvelope (hc : 0 ≤ c) :
    G.limitedValue μ c ≤ concaveEnvelope G.senderValue μ :=
  G.limitedValue_le hc fun τ h _ =>
    h ▸ iConvexComb_le_concaveEnvelope G.bddAbove_range_senderValue τ

end Value

/-- The fall in entropy of a splitting is the average relative entropy of the beliefs with respect
to any law `v`, minus the relative entropy of the prior. For `v = μ`, it is the mutual information
between the belief and the state. -/
theorem entropy_sub_iConvexComb_entropy [Fintype Ω] {μ v : StdSimplex ℝ Ω}
    {τ : StdSimplex ℝ (StdSimplex ℝ Ω)} (hτ : τ.sConvexComb = μ)
    (hv : ∀ ω, 0 < μ.weights ω → 0 < v.weights ω) :
    entropy μ - τ.iConvexComb entropy = (τ.iConvexComb fun ν => relEntropy ν v) -
      relEntropy μ v := by
  have h : τ.iConvexComb (id : Experiment (StdSimplex ℝ Ω) Ω) = μ := by
    rw [iConvexComb, StdSimplex.map_id, hτ]
  have h₁ := Experiment.iConvexComb_relEntropy_eq (id : Experiment (StdSimplex ℝ Ω) Ω) τ
    (v := v) (by rwa [h])
  rw [Experiment.mutualInfo_eq_sub, h] at h₁
  simp only [id] at h₁
  have h₂ (ν : StdSimplex ℝ Ω) : ∑ ω, ν.weights ω * log (ν.weights ω) = -entropy ν := by
    simp [entropy_eq_univ_sum, negMulLog]
  simp only [h₂] at h₁
  have h₃ : (τ.iConvexComb fun ν => -entropy ν) = -τ.iConvexComb entropy := by
    simpa only [neg_one_mul] using iConvexComb_const_mul τ (-1) entropy
  rw [h₃] at h₁
  linarith

/-- **An experiment on many copies.** The sender reveals information about all the states with one
experiment. The average payoff per copy is at most the limited value at the information per copy.

Reference: Le Treust & Tomala, *Persuasion with limited communication capacity* (2019), Appendix
A.3. -/
theorem expectedSenderPayoff_copies_le_mutualInfo [Finite Ω] [Finite A] [Nonempty A] [Fintype S]
    {μ : StdSimplex ℝ Ω} {n : ℕ} [NeZero n] {P : Experiment (Fin n → Ω) S}
    {δ : S → Fin n → A} (hδ : (G.copies n).IsOptimalRule (independentProduct fun _ => μ) P δ) :
    (G.copies n).expectedSenderPayoff (independentProduct fun _ => μ) P δ ≤
      G.limitedValue μ (P.mutualInfo (independentProduct fun _ => μ) / n) := by
  classical
  let := Fintype.ofFinite Ω
  let ξ : StdSimplex ℝ (Fin n → Ω) := independentProduct fun _ => μ
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior ξ P
  let r := ξ.iConvexComb P
  -- The belief about the state of copy `t` after the signal `s`.
  let m (s : S) (t : Fin n) : StdSimplex ℝ Ω := (q s).map fun ω => ω t
  let τ : StdSimplex ℝ (StdSimplex ℝ Ω) := r.iConvexComb fun s => empiricalLaw (m s)
  have hm (s : S) (t : Fin n) (f : Ω → ℝ) :
      (m s t).iConvexComb f = (q s).iConvexComb fun ω => f (ω t) := iConvexComb_map _ _ _
  have hτ (f : StdSimplex ℝ Ω → ℝ) :
      τ.iConvexComb f = r.iConvexComb fun s => (∑ t, f (m s t)) / n := by
    rw [← iConvexComb_assoc]
    simp only [iConvexComb_empiricalLaw, Fintype.card_fin]
  have hbar : τ.sConvexComb = μ := by
    refine StdSimplex.weights_inj.mp (Finsupp.ext fun ω => ?_)
    have h₁ : τ.sConvexComb.weights ω = τ.iConvexComb fun ν => ν.weights ω := by
      rw [← weights_iConvexComb_apply]
      exact congrArg (fun ν : StdSimplex ℝ Ω => ν.weights ω)
        (congrArg sConvexComb τ.map_id).symm
    have h₂ (s : S) (t : Fin n) : (m s t).weights ω =
        (q s).iConvexComb fun x => if x t = ω then (1 : ℝ) else 0 := by
      rw [← hm s t fun x => if x = ω then (1 : ℝ) else 0, iConvexComb_ite, mul_one]
    have h₃ (t : Fin n) : (r.iConvexComb fun s => (m s t).weights ω) = μ.weights ω := by
      simp only [h₂]
      rw [hq.iConvexComb_iConvexComb fun x _ => if x t = ω then (1 : ℝ) else 0]
      simp only [iConvexComb_const]
      rw [iConvexComb_independentProduct_apply (fun _ : Fin n => μ) t
        fun x => if x = ω then (1 : ℝ) else 0, iConvexComb_ite, mul_one]
    rw [h₁, hτ]
    simp only [div_eq_inv_mul, iConvexComb_const_mul]
    rw [iConvexComb_finsetSum]
    simp only [h₃, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hpos {s : S} (hs : s ∈ r.weights.support) {ω : Fin n → Ω} (hω : 0 < (q s).weights ω)
      (t : Fin n) : 0 < μ.weights (ω t) := by
    have h := weights_iConvexComb_pos hs hω
    rw [show r.iConvexComb q = ξ from hq.iConvexComb_eq, independentProduct_weights] at h
    exact (μ.weights_nonneg _).lt_of_ne'
      (Finset.prod_ne_zero_iff.mp h.ne' t (Finset.mem_univ t))
  have hinfo : (r.iConvexComb fun s => relEntropy (q s) ξ) = P.mutualInfo ξ := by
    have h₁ (s : S) : relEntropy (q s) ξ =
        (q s).iConvexComb fun ω => log ((q s).weights ω / ξ.weights ω) :=
      (iConvexComb_eq_univ_sum (q s) _).symm
    have h₂ (ω : Fin n → Ω) : relEntropy (P ω) r =
        (P ω).iConvexComb fun s => log ((P ω).weights s / r.weights s) :=
      (iConvexComb_eq_univ_sum (P ω) _).symm
    simp only [Experiment.mutualInfo, h₁]
    rw [hq.iConvexComb_iConvexComb fun ω s => log ((q s).weights ω / ξ.weights ω)]
    refine iConvexComb_congr fun ω hω => ?_
    change _ = relEntropy (P ω) r
    rw [h₂]
    refine iConvexComb_congr fun s hs => ?_
    have hr : r.weights s ≠ 0 := (weights_iConvexComb_pos (Finsupp.mem_support_iff.mpr hω)
      (((P ω).weights_nonneg s).lt_of_ne' hs)).ne'
    have h := hq s fun x => if x = ω then 1 else 0
    rw [iConvexComb_ite, mul_one] at h
    have h₃ : (ξ.iConvexComb fun x => (P x).weights s * if x = ω then 1 else 0) =
        ξ.weights ω * (P ω).weights s := by
      rw [← iConvexComb_ite]
      refine iConvexComb_congr fun x _ => ?_
      split_ifs with hx <;> simp [hx]
    rw [h₃] at h
    congr 1
    rw [div_eq_div_iff hω hr, mul_comm _ (r.weights s), h, mul_comm]
  have hcost : entropy μ - τ.iConvexComb entropy ≤ P.mutualInfo ξ / n := by
    rw [entropy_sub_iConvexComb_entropy hbar fun _ h => h, relEntropy_self, sub_zero, hτ,
      div_eq_inv_mul, ← hinfo, ← iConvexComb_const_mul]
    refine iConvexComb_mono fun s hs => ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (sum_relEntropy_map_le_relEntropy (q s) fun ω hω => hpos hs hω) (inv_nonneg.mpr hn.le)
  refine le_trans ?_ (G.iConvexComb_le_limitedValue hbar hcost)
  rw [expectedSenderPayoff, ← hq.iConvexComb_iConvexComb fun ω s =>
    (G.copies n).senderPayoff ω (δ s), hτ]
  refine iConvexComb_mono fun s hs => ?_
  have hsum (u : Ω → A → ℝ) (a : Fin n → A) :
      ((q s).iConvexComb fun ω => (∑ t, u (ω t) (a t)) / n) =
        (∑ t, (m s t).iConvexComb fun ω => u ω (a t)) / n := by
    simp only [div_eq_inv_mul, iConvexComb_const_mul]
    rw [iConvexComb_finsetSum]
    simp only [hm]
  simp only [copies]
  rw [hsum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => ?_) hn.le
  refine G.iConvexComb_le_senderValue fun b => ?_
  have hs' : 0 < r.weights s := (r.weights_nonneg s).lt_of_ne' (Finsupp.mem_support_iff.mp hs)
  have h := hδ s (Function.update (δ s) t b)
  rw [← hq, ← hq] at h
  replace h := le_of_mul_le_mul_left h hs'
  simp only [copies] at h
  rw [hsum, hsum, div_le_div_iff_of_pos_right hn, ← Finset.add_sum_erase _ _ (Finset.mem_univ t),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ t), Function.update_self] at h
  rw [Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]] at h
  linarith

/-- **The capacity limits persuasion.** The sender encodes `n` states with the kernel `σ` and uses
the channel `W` `k` times. If the receiver best responds to the outputs, the average payoff of the
sender is at most the limited value at `k / n` times the capacity.

Reference: Le Treust & Tomala, *Persuasion with limited communication capacity* (2019), Theorem 3.1,
point 1. -/
theorem expectedSenderPayoff_copies_le [Finite Ω] [Finite A] [Nonempty A] [Fintype Y]
    {μ : StdSimplex ℝ Ω} (W : Experiment X Y) {n k : ℕ} [NeZero n]
    (σ : Experiment (Fin n → Ω) (Fin k → X)) {δ : (Fin k → Y) → Fin n → A}
    (hδ : (G.copies n).IsOptimalRule (independentProduct fun _ => μ)
      (σ.postprocess (W.blockChannel k)) δ) :
    (G.copies n).expectedSenderPayoff (independentProduct fun _ => μ)
      (σ.postprocess (W.blockChannel k)) δ ≤ G.limitedValue μ (k / n * W.capacity) := by
  refine (G.expectedSenderPayoff_copies_le_mutualInfo hδ).trans
    (G.limitedValue_mono (div_nonneg (Experiment.mutualInfo_nonneg _ _) n.cast_nonneg) ?_)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (((W.blockChannel k).mutualInfo_postprocess_le σ _).trans
    (((W.blockChannel k).mutualInfo_le_capacity _).trans (W.capacity_blockChannel_le k)))
    n.cast_nonneg

/-- **The receiver follows a good decoder.** The receiver only sees a noisy version of the signal of
`P`, through the channel `Z`. Let `q` be the beliefs after the signals of `P`. Assume that the
sender loses at most `C` times as much as the receiver when the receiver does not follow `δ`. If
some decoder recovers the signal with a small probability of error, then every best response of the
receiver gives the sender almost the payoff of `P` and `δ`. -/
theorem expectedSenderPayoff_sub_le {μ : StdSimplex ℝ Ω} {P : Experiment Ω S}
    {q : S → StdSimplex ℝ Ω} (hq : Experiment.IsPosterior μ P q) {δ : S → A} {C M : ℝ} (hC : 0 ≤ C)
    (hloss : ∀ s ∈ (μ.iConvexComb P).weights.support, ∀ a,
      ((q s).iConvexComb fun ω => G.senderPayoff ω (δ s) - G.senderPayoff ω a) ≤
        C * (q s).iConvexComb fun ω => G.receiverPayoff ω (δ s) - G.receiverPayoff ω a)
    (hM : ∀ ω a b, G.receiverPayoff ω a - G.receiverPayoff ω b ≤ M)
    (Z : Experiment S Y) (dec : Y → S) {τ : Y → A} (hτ : G.IsOptimalRule μ (P.postprocess Z) τ) :
    G.expectedSenderPayoff μ P δ - G.expectedSenderPayoff μ (P.postprocess Z) τ ≤
      C * (M * (μ.iConvexComb P).iConvexComb fun s => eventWeight (Z s) {y | dec y ≠ s}) := by
  classical
  let r := μ.iConvexComb P
  -- Average over the signal, the output, and then the belief after the signal.
  have havg (f : Ω → S → Y → ℝ) :
      (μ.iConvexComb fun ω => (P ω).iConvexComb fun s => (Z s).iConvexComb fun y => f ω s y) =
        r.iConvexComb fun s => (Z s).iConvexComb fun y => (q s).iConvexComb fun ω => f ω s y := by
    rw [← hq.iConvexComb_iConvexComb fun ω s => (Z s).iConvexComb fun y => f ω s y]
    exact iConvexComb_congr fun s _ => iConvexComb_comm _ _ _
  have hpost (u : Ω → A → ℝ) (ρ : Y → A) :
      (μ.iConvexComb fun ω => (P.postprocess Z ω).iConvexComb fun y => u ω (ρ y)) =
        r.iConvexComb fun s => (Z s).iConvexComb fun y => (q s).iConvexComb fun ω => u ω (ρ y) := by
    rw [← havg fun ω _ y => u ω (ρ y)]
    exact iConvexComb_congr fun ω _ => (iConvexComb_assoc (P ω) Z _).symm
  have hopt : (r.iConvexComb fun s => (Z s).iConvexComb fun y =>
      (q s).iConvexComb fun ω => G.receiverPayoff ω (δ (dec y))) ≤
        r.iConvexComb fun s => (Z s).iConvexComb fun y =>
          (q s).iConvexComb fun ω => G.receiverPayoff ω (τ y) := by
    rw [← hpost G.receiverPayoff fun y => δ (dec y), ← hpost G.receiverPayoff τ,
      Experiment.iConvexComb_iConvexComb_eq_sum, Experiment.iConvexComb_iConvexComb_eq_sum]
    exact Finset.sum_le_sum fun y _ => hτ y (δ (dec y))
  have hsender : G.expectedSenderPayoff μ P δ - G.expectedSenderPayoff μ (P.postprocess Z) τ =
      r.iConvexComb fun s => (Z s).iConvexComb fun y =>
        (q s).iConvexComb fun ω => G.senderPayoff ω (δ s) - G.senderPayoff ω (τ y) := by
    rw [expectedSenderPayoff, expectedSenderPayoff, hpost G.senderPayoff τ]
    have := havg fun ω s _ => G.senderPayoff ω (δ s)
    simp only [iConvexComb_const] at this
    rw [this]
    simp only [iConvexComb_sub, iConvexComb_const]
  have herr : (r.iConvexComb fun s => (Z s).iConvexComb fun y =>
      (q s).iConvexComb fun ω => G.receiverPayoff ω (δ s) - G.receiverPayoff ω (δ (dec y))) ≤
        M * r.iConvexComb fun s => eventWeight (Z s) {y | dec y ≠ s} := by
    rw [← iConvexComb_const_mul]
    refine iConvexComb_mono fun s _ => ?_
    rw [eventWeight, ← iConvexComb_const_mul]
    refine iConvexComb_mono fun y _ => ?_
    by_cases h : dec y = s
    · simp [h]
    · rw [Set.indicator_of_mem (show y ∈ {y | dec y ≠ s} from h), mul_one,
        ← iConvexComb_const (q s) M]
      exact iConvexComb_mono fun ω _ => hM ω _ _
  rw [hsender]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left herr hC)
  rw [← iConvexComb_const_mul]
  have hstep : (r.iConvexComb fun s => (Z s).iConvexComb fun y =>
      (q s).iConvexComb fun ω => G.senderPayoff ω (δ s) - G.senderPayoff ω (τ y)) ≤
        C * r.iConvexComb fun s => (Z s).iConvexComb fun y =>
          (q s).iConvexComb fun ω => G.receiverPayoff ω (δ s) - G.receiverPayoff ω (τ y) := by
    simp only [← iConvexComb_const_mul r, ← iConvexComb_const_mul (Z _)]
    exact iConvexComb_mono fun s hs => iConvexComb_mono fun y _ => hloss s hs (τ y)
  rw [iConvexComb_const_mul]
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hC)
  simp only [iConvexComb_sub]
  exact sub_le_sub_left hopt _

/-- Beliefs about independent copies are independent. -/
private theorem isPosterior_blockChannel [Finite Ω] {μ : StdSimplex ℝ Ω} {P : Experiment Ω S}
    {q : S → StdSimplex ℝ Ω} (hq : Experiment.IsPosterior μ P q) (n : ℕ) :
    Experiment.IsPosterior (independentProduct fun _ : Fin n => μ) (P.blockChannel n)
      fun s => independentProduct fun i => q (s i) := by
  classical
  let := Fintype.ofFinite Ω
  intro s f
  have h (s : S) (ω : Ω) :
      (μ.iConvexComb P).weights s * (q s).weights ω = μ.weights ω * (P ω).weights s := by
    have h := hq s fun x => if x = ω then 1 else 0
    rw [iConvexComb_ite, mul_one] at h
    rw [h, ← iConvexComb_ite]
    refine iConvexComb_congr fun x _ => ?_
    split_ifs with hx <;> simp [hx]
  rw [Experiment.iConvexComb_blockChannel, iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Experiment.blockChannel, independentProduct_weights]
  rw [← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [h]

/-- **The coding theorems make persuasion possible.** In one copy, the experiment `P` and the
receiver's rule `δ` give the sender some payoff, and after each signal the action of `δ` is the only
best one. In `n` copies, the sender uses the channel `W` about `r * n` times. If the entropy of the
signal is less than `r` times the capacity, then for large `n` some strategy gives the sender almost
the same payoff per copy, whichever best response the receiver chooses.

The signals of `P` are compressed and then sent with an error-correcting code.

Reference: Le Treust & Tomala, *Persuasion with limited communication capacity* (2019), Theorem 3.1,
point 2. The paper only needs the mutual information between the state and the signal to be less
than `r` times the capacity. -/
theorem eventually_exists_forall_isOptimalRule [Finite Ω] [Finite A] [Finite S] [Fintype Y]
    {μ : StdSimplex ℝ Ω} {P : Experiment Ω S} {δ : S → A}
    (hδ : ∀ s a, a ≠ δ s → (μ.iConvexComb fun ω => (P ω).weights s * G.receiverPayoff ω a) <
      μ.iConvexComb fun ω => (P ω).weights s * G.receiverPayoff ω (δ s))
    (W : Experiment X Y) {k : ℕ → ℕ} {r : ℝ}
    (hk : Tendsto (fun n => (k n / n : ℝ)) atTop (𝓝 r))
    (hr : entropy (μ.iConvexComb P) < r * W.capacity) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ σ : Experiment (Fin n → Ω) (Fin (k n) → X),
      ∀ τ : (Fin (k n) → Y) → Fin n → A,
      (G.copies n).IsOptimalRule (independentProduct fun _ => μ)
        (σ.postprocess (W.blockChannel (k n))) τ →
      G.expectedSenderPayoff μ P δ - ε ≤ (G.copies n).expectedSenderPayoff
        (independentProduct fun _ => μ) (σ.postprocess (W.blockChannel (k n))) τ := by
  classical
  let := Fintype.ofFinite Ω
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ P
  -- The rate of the channel code exceeds the rate of the source code.
  have hr₀ : 0 ≤ r := ge_of_tendsto' hk fun n => by positivity
  have hrW : 0 < r * W.capacity := (entropy_nonneg _).trans_lt hr
  have hrpos : 0 < r := hr₀.lt_of_ne' (left_ne_zero_of_mul hrW.ne')
  obtain ⟨R, hRW, hR⟩ : ∃ R, W.IsChannelRate R ∧ entropy (μ.iConvexComb P) < r * R := by
    have hcap : entropy (μ.iConvexComb P) / r < W.capacity := (div_lt_iff₀' hrpos).mpr hr
    have hX : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : IsEmpty (StdSimplex ℝ X) := ⟨fun p => p.nonempty.elim h.false⟩
      exact (pos_of_mul_pos_right hrW hr₀).ne' (Real.iSup_of_isEmpty _)
    obtain ⟨R, hR, h, -⟩ := W.isLUB_isChannelRate.exists_between hcap
    exact ⟨R, hR, (div_lt_iff₀' hrpos).mp h⟩
  obtain ⟨R', hR', hR'R⟩ := exists_between hR
  -- If the receiver deviates, they lose a fixed amount, and the sender loses a bounded amount.
  obtain ⟨M, hM₀, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ ω a b, |G.senderPayoff ω a - G.senderPayoff ω b| ≤ M ∧
      |G.receiverPayoff ω a - G.receiverPayoff ω b| ≤ M := by
    obtain ⟨M₁, h₁⟩ := (Set.finite_range fun x : Ω × A × A =>
      |G.senderPayoff x.1 x.2.1 - G.senderPayoff x.1 x.2.2|).bddAbove
    obtain ⟨M₂, h₂⟩ := (Set.finite_range fun x : Ω × A × A =>
      |G.receiverPayoff x.1 x.2.1 - G.receiverPayoff x.1 x.2.2|).bddAbove
    exact ⟨max 0 (max M₁ M₂), le_max_left _ _, fun ω a b =>
      ⟨(h₁ ⟨(ω, a, b), rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (h₂ ⟨(ω, a, b), rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  have hgap (s : S) (hs : s ∈ (μ.iConvexComb P).weights.support) (a : A) (ha : a ≠ δ s) :
      0 < (q s).iConvexComb fun ω => G.receiverPayoff ω (δ s) - G.receiverPayoff ω a := by
    have h := hδ s a ha
    rw [← hq, ← hq] at h
    rw [iConvexComb_sub, sub_pos]
    exact lt_of_mul_lt_mul_left h (StdSimplex.weights_nonneg _)
  obtain ⟨C, hC₀, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ (μ.iConvexComb P).weights.support, ∀ a,
      ((q s).iConvexComb fun ω => G.senderPayoff ω (δ s) - G.senderPayoff ω a) ≤
        C * (q s).iConvexComb fun ω => G.receiverPayoff ω (δ s) - G.receiverPayoff ω a := by
    obtain ⟨C, h⟩ := (Set.finite_range fun x : S × A =>
      ((q x.1).iConvexComb fun ω => G.senderPayoff ω (δ x.1) - G.senderPayoff ω x.2) /
        (q x.1).iConvexComb fun ω => G.receiverPayoff ω (δ x.1) - G.receiverPayoff ω x.2).bddAbove
    refine ⟨max 0 C, le_max_left _ _, fun s hs a => ?_⟩
    by_cases ha : a = δ s
    · simp [ha]
    · exact (div_le_iff₀ (hgap s hs a ha)).mp ((h ⟨(s, a), rfl⟩).trans (le_max_right _ _))
  let η := ε / (2 * (C * M + 1))
  have hCM : 0 < 2 * (C * M + 1) := by positivity
  have hη : 0 < η := div_pos hε hCM
  have hkn : Tendsto k atTop atTop := by
    have h : Tendsto (fun n : ℕ => (n : ℝ) * (k n / n)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_pos hrpos hk
    refine tendsto_natCast_atTop_iff.mp (h.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  filter_upwards [Coding.isSourceRate_of_entropy_lt _ hR' η hη, hkn.eventually (hRW η hη),
    (hk.mul_const R).eventually (eventually_gt_nhds hR'R), eventually_gt_atTop 0]
    with n ⟨K₁, c₁, hK₁, hc₁⟩ ⟨K₂, c₂, hK₂, hc₂⟩ hrate hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK : K₁ ≤ K₂ := by
    refine Nat.cast_le.mp (hK₁.trans ((exp_le_exp.mpr ?_).trans hK₂))
    have h := mul_le_mul_of_nonneg_left hrate.le hn'.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hn'.ne'] at h
  obtain ⟨s₀⟩ := (μ.iConvexComb P).nonempty
  have : Nonempty (Fin K₁) := ⟨c₁.encode fun _ => s₀⟩
  let j : Fin K₁ → Fin K₂ := Fin.castLE hK
  have hj : Function.Injective j := Fin.castLE_injective hK
  let enc (s : Fin n → S) : Fin (k n) → X := c₂.encode (j (c₁.encode s))
  let dec (y : Fin (k n) → Y) : Fin n → S := c₁.decode (Function.invFun j (c₂.decode y))
  let Z : Experiment (Fin n → S) (Fin (k n) → Y) := fun s => W.blockChannel (k n) (enc s)
  refine ⟨(P.blockChannel n).postprocess (.deterministic enc), fun τ hτ => ?_⟩
  have hZ : ((P.blockChannel n).postprocess (.deterministic enc)).postprocess
      (W.blockChannel (k n)) = (P.blockChannel n).postprocess Z := by
    funext ω
    simp only [Experiment.postprocess]
    rw [← iConvexComb_assoc]
    simp only [Experiment.deterministic, iConvexComb_single, Z]
  rw [hZ] at hτ ⊢
  have hqn := isPosterior_blockChannel hq n
  have hblock := P.iConvexComb_blockChannel μ n
  -- Each coordinate of a possible word of signals is a possible signal.
  have hsupp (s : Fin n → S) (hs : s ∈ ((independentProduct fun _ : Fin n => μ).iConvexComb
      (P.blockChannel n)).weights.support) (t : Fin n) :
      s t ∈ (μ.iConvexComb P).weights.support := by
    rw [hblock, Finsupp.mem_support_iff, independentProduct_weights] at hs
    exact Finsupp.mem_support_iff.mpr (Finset.prod_ne_zero_iff.mp hs t (Finset.mem_univ t))
  have hsum (u : Ω → A → ℝ) (s : Fin n → S) (a b : Fin n → A) :
      ((independentProduct fun i => q (s i)).iConvexComb fun ω =>
        (∑ t, u (ω t) (a t)) / n - (∑ t, u (ω t) (b t)) / n) =
          (∑ t, (q (s t)).iConvexComb fun ω => u ω (a t) - u ω (b t)) / n := by
    have h (ω : Fin n → Ω) : (∑ t, u (ω t) (a t)) / n - (∑ t, u (ω t) (b t)) / n =
        (n : ℝ)⁻¹ * ∑ t, (u (ω t) (a t) - u (ω t) (b t)) := by
      rw [Finset.sum_sub_distrib]
      ring
    simp only [h, iConvexComb_const_mul]
    rw [iConvexComb_finsetSum, div_eq_inv_mul]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    exact iConvexComb_independentProduct_apply (fun i => q (s i)) t fun ω => u ω (a t) - u ω (b t)
  have hbound := (G.copies n).expectedSenderPayoff_sub_le hqn (δ := fun s t => δ (s t)) hC₀
    (fun s hs a => by
      simp only [copies]
      rw [hsum, hsum, ← mul_div_assoc, Finset.mul_sum]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun t _ => hC (s t) (hsupp s hs t) (a t)) hn'.le)
    (M := M) (fun ω a b => by
      simp only [copies]
      rw [← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ hn']
      refine (Finset.sum_le_card_nsmul _ _ M fun t _ => (le_abs_self _).trans (hM _ _ _).2).trans ?_
      simp [mul_comm]) Z dec hτ
  have hfull : (G.copies n).expectedSenderPayoff (independentProduct fun _ => μ)
      (P.blockChannel n) (fun s t => δ (s t)) = G.expectedSenderPayoff μ P δ := by
    simp only [expectedSenderPayoff, copies, div_eq_inv_mul, iConvexComb_const_mul]
    simp only [iConvexComb_finsetSum]
    have h (t : Fin n) : ((independentProduct fun _ : Fin n => μ).iConvexComb fun ω =>
        (P.blockChannel n ω).iConvexComb fun s => G.senderPayoff (ω t) (δ (s t))) =
          μ.iConvexComb fun ω => (P ω).iConvexComb fun s => G.senderPayoff ω (δ s) := by
      rw [← iConvexComb_independentProduct_apply (fun _ : Fin n => μ) t
        fun ω => (P ω).iConvexComb fun s => G.senderPayoff ω (δ s)]
      exact iConvexComb_congr fun ω _ => iConvexComb_independentProduct_apply
        (fun i => P (ω i)) t fun s => G.senderPayoff (ω t) (δ s)
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
  -- The decoder fails only if one of the two codes fails.
  have herr : (((independentProduct fun _ : Fin n => μ).iConvexComb
      (P.blockChannel n)).iConvexComb fun s => eventWeight (Z s) {y | dec y ≠ s}) ≤ η + η := by
    rw [hblock]
    refine le_trans (iConvexComb_mono (g := fun s =>
      Set.indicator {s | c₁.decode (c₁.encode s) ≠ s} (fun _ => 1) s + η) fun s _ => ?_) ?_
    · have h₂ := hc₂ (j (c₁.encode s))
      by_cases hs : c₁.decode (c₁.encode s) = s
      · rw [Set.indicator_of_notMem (by simpa using hs), zero_add]
        refine (eventWeight_mono fun y _ (hy : dec y ≠ s) h => hy ?_).trans h₂
        change c₁.decode (Function.invFun j (c₂.decode y)) = s
        rw [h, Function.leftInverse_invFun hj, hs]
      · rw [Set.indicator_of_mem (show s ∈ {s | c₁.decode (c₁.encode s) ≠ s} from hs)]
        linarith [eventWeight_le_one (Z s) {y | dec y ≠ s}]
    · rw [iConvexComb_add_const]
      exact add_le_add_left hc₁ η
  rw [hfull] at hbound
  have h₁ : C * (M * (η + η)) ≤ ε := by
    have : C * (M * (η + η)) = C * M / (C * M + 1) * ε := by
      simp only [η]
      field_simp
      ring
    rw [this]
    exact mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).mpr (by linarith))
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr hM₀) hC₀
  linarith

end

end GameTheoryLib.PersuasionGame
