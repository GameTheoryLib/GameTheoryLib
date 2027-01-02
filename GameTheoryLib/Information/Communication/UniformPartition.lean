module

public import GameTheoryLib.Information.Communication.Quadratic

import GameTheoryLib.Information.Communication.ScalarCheapTalk

import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered intervals in the uniform quadratic model

For the uniform source the decoder uses bin midpoints. Matching neighboring
sender incentives then determines every cut. With sender ideal point `x + b`
the widths increase by `4 * b`, reversing the bias sign in Yüksel & Başar.
-/

namespace GameTheoryLib.SenderReceiverGame

public section

open Set

/-- An ordered partition of the unit interval into `n` bins of positive length.
Only the values of `cut` at indices from zero through `n` are used. -/
structure IntervalPartition (n : ℕ) where
  /-- Endpoints, in increasing order on the relevant indices. -/
  cut : ℕ → ℝ
  /-- The leftmost endpoint. -/
  zero : cut 0 = 0
  /-- The rightmost endpoint. -/
  one : cut n = 1
  /-- Every bin has positive length. -/
  step : ∀ i, i < n → cut i < cut (i + 1)

/-- Candidate boundaries for `n` bins and sender ideal point `x + b`. -/
@[expose]
noncomputable def uniformCut (b : ℝ) (n i : ℕ) : ℝ :=
  (i : ℝ) / n + 2 * b * i * (i - (n : ℝ))

namespace IntervalPartition

variable {n : ℕ} (P : IntervalPartition n) {b : ℝ}

include P in
/-- A partition of a nondegenerate interval has at least one bin. -/
theorem pos : 0 < n := by
  by_contra! h
  have hn := Nat.eq_zero_of_le_zero h
  exact zero_ne_one (P.zero.symm.trans (hn ▸ P.one : P.cut 0 = 1))

/-- The on-path action of a quadratic receiver facing uniform bins. -/
@[expose]
noncomputable def midpoint (i : Fin n) : ℝ := (P.cut i + P.cut (i.val + 1)) / 2

/-- Indifference between adjacent midpoint actions at their common boundary.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, equations (18.4)–(18.5), with opposite bias. -/
@[expose]
def HasIndifferentCuts (b : ℝ) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < n), P.cut (i + 1) + b =
    (P.midpoint ⟨i, by omega⟩ + P.midpoint ⟨i + 1, hi⟩) / 2

/-- Strict ordering of the bin boundaries on the source support. -/
theorem strictMonoOn_cut : StrictMonoOn P.cut (Iic n) :=
  strictMonoOn_Iic_of_lt_succ P.step

/-- The receiver actions are strictly increasing in the bin index. -/
theorem strictMono_midpoint : StrictMono P.midpoint := by
  intro i j hij
  have h := P.strictMonoOn_cut.monotoneOn (show i.val + 1 ∈ Iic n from i.isLt)
    (show j.val ∈ Iic n from j.isLt.le) (show i.val + 1 ≤ j.val from hij)
  unfold midpoint
  linarith [P.step _ i.isLt, P.step _ j.isLt]

/-- At each boundary indifference forces the next width to be the previous width
plus four times the sender bias. -/
theorem hasIndifferentCuts_iff_width :
    P.HasIndifferentCuts b ↔ ∀ i, i + 1 < n →
      P.cut (i + 2) - P.cut (i + 1) = P.cut (i + 1) - P.cut i + 4 * b := by
  simp only [HasIndifferentCuts, midpoint]
  exact forall_congr' fun i => forall_congr' fun _ => by constructor <;> intro h <;> linarith

/-- The common boundary equations have a unique solution at every physical cut.

Reference: Yüksel & Başar, *Stochastic Teams, Games, and Control under Information Constraints*
(2024), §18.2.1, Theorem 18.2.13, ordered boundaries. -/
theorem hasIndifferentCuts_iff_cut :
    P.HasIndifferentCuts b ↔ ∀ i ≤ n, P.cut i = uniformCut b n i := by
  rw [P.hasIndifferentCuts_iff_width]
  constructor
  · intro h
    have hc : ∀ i ≤ n, P.cut i = (i : ℝ) * P.cut 1 + 2 * b * i * (i - (1 : ℝ)) := by
      intro i
      induction i using Nat.twoStepInduction with
      | zero => simp [P.zero]
      | one => simp
      | more k hk hk' =>
        intro hkn
        have hwidth := h k hkn
        specialize hk (by omega)
        specialize hk' (by omega)
        push_cast at hk' ⊢
        linarith
    have hend := hc n le_rfl
    rw [P.one] at hend
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
    intro i hi
    rw [hc i hi, uniformCut]
    field_simp
    linear_combination -(i : ℝ) * hend
  · intro h i hi
    rw [h _ hi, h _ (by omega), h _ (by omega)]
    unfold uniformCut
    push_cast
    ring

/-- The sender prefers the assigned midpoint throughout each closed bin exactly when
the two replies at every internal boundary tie. This tests all pairs of messages. -/
theorem hasIndifferentCuts_iff_prefer :
    P.HasIndifferentCuts b ↔ ∀ (i : Fin n) (x : ℝ), x ∈ Icc (P.cut i) (P.cut (i.val + 1)) →
      ∀ j, (quadratic id b).senderPayoff x (P.midpoint j) ≤
        (quadratic id b).senderPayoff x (P.midpoint i) := by
  constructor
  · intro h i x hx j
    rcases lt_trichotomy i j with hij | rfl | hji
    · apply (quadratic_prefer_lower_iff (P.strictMono_midpoint hij)).mpr
      have hi : i.val + 1 < n := by omega
      have hle := P.strictMono_midpoint.monotone (show (⟨i.val + 1, hi⟩ : Fin n) ≤ j from hij)
      simp only [id_eq]
      linarith [hx.2, h i hi]
    · exact le_rfl
    · apply (quadratic_prefer_upper_iff (P.strictMono_midpoint hji)).mpr
      obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
      have hi : k + 1 < n := by omega
      have hle := P.strictMono_midpoint.monotone
        (show j ≤ (⟨k, by omega⟩ : Fin n) from (show j.val ≤ k by omega))
      have heq : (⟨k + 1, hi⟩ : Fin n) = i := Fin.ext hk.symm
      have hcut := h k hi
      rw [heq, ← hk] at hcut
      simp only [id_eq]
      linarith [hx.1]
  · intro h i hi
    let j : Fin n := ⟨i, by omega⟩
    let k : Fin n := ⟨i + 1, hi⟩
    have hjk := P.strictMono_midpoint (show j < k from Nat.lt_succ_self i)
    exact le_antisymm
      ((quadratic_prefer_lower_iff hjk).mp (h j _ ⟨(P.step _ j.isLt).le, le_rfl⟩ k))
      ((quadratic_prefer_upper_iff hjk).mp (h k _ ⟨le_rfl, (P.step _ k.isLt).le⟩ j))

end IntervalPartition

/-- Positivity of every candidate bin is equivalent to the strict bias bound.
At equality one extreme bin has zero length. -/
theorem uniformCut_strict_iff {n : ℕ} (hn : 0 < n) (b : ℝ) :
    (∀ i, i < n → uniformCut b n i < uniformCut b n (i + 1)) ↔
      2 * |b| * n * ((n : ℝ) - 1) < 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hw (i : ℕ) :
      uniformCut b n i < uniformCut b n (i + 1) ↔
        0 < 1 + 2 * b * n * (2 * (i : ℝ) + 1 - n) := by
    rw [← sub_pos, ← mul_pos_iff_of_pos_left hn']
    have h : (n : ℝ) * (uniformCut b n (i + 1) - uniformCut b n i) =
        1 + 2 * b * n * (2 * (i : ℝ) + 1 - n) := by
      unfold uniformCut
      push_cast
      field_simp
      ring
    rw [h]
  simp_rw [hw]
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    constructor
    · intro h
      have hz := h 0 hn
      rw [Nat.cast_zero] at hz
      linarith
    · intro h i _
      linarith [show 0 ≤ b * n * (i : ℝ) by positivity]
  · rw [abs_of_nonpos hb]
    constructor
    · intro h
      have he := h (n - 1) (by omega)
      rw [Nat.cast_sub hn, Nat.cast_one] at he
      linarith
    · intro h i hi
      have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      linarith [mul_nonneg (mul_nonneg (neg_nonneg.mpr hb) hn'.le) (sub_nonneg.mpr hi')]

/-- The canonical positive-length partition, including the aligned case. -/
@[expose]
noncomputable def uniformPartition {n : ℕ} (hn : 0 < n) {b : ℝ}
    (hb : 2 * |b| * n * ((n : ℝ) - 1) < 1) : IntervalPartition n where
  cut := uniformCut b n
  zero := by simp [uniformCut]
  one := by simp [uniformCut, (show (n : ℝ) ≠ 0 by positivity)]
  step := (uniformCut_strict_iff hn b).mpr hb

end

end GameTheoryLib.SenderReceiverGame
