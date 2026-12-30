module

public import GameTheoryLib.MathlibExtras.OrthantDrift
public import GameTheoryLib.NormalForm.MixedStrategy

import GameTheoryLib.MathlibExtras.StationaryLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regret matching

A strategic game is played again and again, and all actions are observed. The regret of a player
for an action is the payoff that they would have gained in total by this action, if the others had
played the same. Regret matching chooses actions with probabilities proportional to the positive
regrets. Then the average regrets vanish, whatever the other players do.

The switching regret for a pair of actions `a` and `b` only counts the rounds in which `a` was
played. A player can also avoid these regrets. They choose a mixture for which the flow of switching
regret into every action is equal to the flow out of it.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter Function MathlibExtras MeasureTheory Trajectory
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] (G : StrategicGame N ℝ)

/-- A strategy of player `i` for repeated play. The mixture can depend on all past actions. -/
abbrev PlayStrategy (i : N) := (n : ℕ) → (Fin n → G.Profile) → MixedStrategy (G.strategy i)

/-- The gain of player `i` from the action `b` instead of their own action in `s`. -/
@[expose]
def gain (i : N) (s : G.Profile) (b : G.strategy i) : ℝ := G.payoff (deviate s i b) i - G.payoff s i

/-- The gain from `b` instead of `a`, if player `i` plays `a` in `s`. Otherwise it is zero. -/
@[expose]
noncomputable def switchGain (i : N) (s : G.Profile) (c : G.strategy i × G.strategy i) : ℝ :=
  {s : G.Profile | s i = c.1}.indicator (fun s => G.gain i s c.2) s

variable [∀ i, Finite (G.strategy i)] [∀ i, MeasurableSpace (G.strategy i)]
  [∀ i, MeasurableSingletonClass (G.strategy i)]

/-- The law of the infinite sequence of profiles. The players randomize independently in each
round. -/
@[expose]
noncomputable def playLaw (σ : ∀ i, G.PlayStrategy i) : Measure (ℕ → G.Profile) :=
  law fun n h => independentProduct fun i => σ i n h

instance (σ : ∀ i, G.PlayStrategy i) : IsProbabilityMeasure (G.playLaw σ) := by
  unfold playLaw
  infer_instance

omit [∀ i, Finite (G.strategy i)] [∀ i, MeasurableSpace (G.strategy i)]
  [∀ i, MeasurableSingletonClass (G.strategy i)]

omit [Fintype N] in
@[simp]
private theorem gain_update (i : N) (s : G.Profile) (a b : G.strategy i) :
    G.gain i (update s i a) b = G.payoff (update s i b) i - G.payoff (update s i a) i := by
  simp [gain, deviate]

variable (i : N) [Fintype (G.strategy i)]

/-- An average that vanishes for every fixed play of the others vanishes. -/
private theorem average_nonpos {p : ∀ i, MixedStrategy (G.strategy i)} {f : G.Profile → ℝ}
    (hf : ∀ s, ∑ a, (p i).weights a * f (update s i a) = 0) :
    (independentProduct p).iConvexComb f ≤ 0 := by
  rw [← iConvexComb_independentProduct_resample p i f, iConvexComb_eq_univ_sum]
  simp only [← iConvexComb_const_mul, ← iConvexComb_finsetSum, hf, iConvexComb_const, le_refl]

/-! ### External regret -/

/-- The mixture of player `i` is proportional to the positive parts of their regrets. If no regret
is positive, every mixture is allowed.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), proof of Theorem 14.45. -/
@[expose]
def IsRegretMatching (σ : G.PlayStrategy i) : Prop :=
  ∀ n h b, (σ n h).weights b * ∑ c, (OrthantDrift.total (G.gain i) h c)⁺ =
    (OrthantDrift.total (G.gain i) h b)⁺

/-- For every action `b`, the flow of positive switching regret into `b` is equal to the flow out of
`b`, if every action is weighted by its probability.

Reference: Hart & Mas-Colell, *A Simple Adaptive Procedure Leading to Correlated Equilibrium*
(2000), Section 3. -/
@[expose]
def IsSwitchRegretMatching (σ : G.PlayStrategy i) : Prop :=
  ∀ n h b, ∑ a, (σ n h).weights a * (OrthantDrift.total (G.switchGain i) h (a, b))⁺ =
    (σ n h).weights b * ∑ c, (OrthantDrift.total (G.switchGain i) h (b, c))⁺

omit [Fintype N] in
/-- A player can balance the flows of switching regret. -/
theorem exists_isSwitchRegretMatching [Nonempty (G.strategy i)] :
    ∃ σ, G.IsSwitchRegretMatching i σ := by
  choose p hp using fun (n : ℕ) (h : Fin n → G.Profile) => exists_sum_mul_eq_mul_sum
    (r := fun a b => (OrthantDrift.total (G.switchGain i) h (a, b))⁺) fun _ _ => posPart_nonneg _
  exact ⟨p, hp⟩

omit [Fintype N] in
/-- Regret matching is possible. -/
theorem exists_isRegretMatching [Nonempty (G.strategy i)] : ∃ σ, G.IsRegretMatching i σ := by
  have key (r : G.strategy i → ℝ) (hr : ∀ b, 0 ≤ r b) :
      ∃ p : MixedStrategy (G.strategy i), ∀ b, p.weights b * ∑ c, r c = r b := by
    rcases (Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => hr b).eq_or_lt with h | h
    · refine ⟨.single (Classical.arbitrary _), fun b => ?_⟩
      rw [← h, mul_zero]
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => hr b).mp h.symm b
        (Finset.mem_univ b)).symm
    · refine ⟨⟨Finsupp.equivFunOnFinite.symm fun b => r b / ∑ c, r c, fun b => ?_, ?_⟩, fun b => ?_⟩
      · exact div_nonneg (hr b) h.le
      · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        simp [← Finset.sum_div, h.ne']
      · exact div_mul_cancel₀ _ h.ne'
  choose p hp using key
  exact ⟨fun n h => p (fun b => (OrthantDrift.total (G.gain i) h b)⁺) fun _ => posPart_nonneg _,
    fun n h b => hp _ _ b⟩

omit [Fintype N] [Fintype (G.strategy i)] in
/-- In a finite game, the gains are bounded. -/
theorem exists_abs_gain_le [Finite N] [∀ i, Finite (G.strategy i)] :
    ∃ B, ∀ s b, |G.gain i s b| ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun c : G.Profile × G.strategy i =>
    |G.gain i c.1 c.2|).bddAbove
  exact ⟨B, fun s b => hB ⟨(s, b), rfl⟩⟩

private theorem rate_of_linear {e L : ℝ} {n : ℕ} (hn : 0 < n) (h : e ≤ n * L) :
    e / n ^ 2 ≤ L * n ^ (-1 : ℝ) := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg_one, div_le_iff₀ (by positivity)]
  refine h.trans_eq ?_
  field_simp

variable {G i} [∀ i, Finite (G.strategy i)] [∀ i, MeasurableSpace (G.strategy i)]
  [∀ i, MeasurableSingletonClass (G.strategy i)]

omit [∀ i, Finite (G.strategy i)] [∀ i, MeasurableSpace (G.strategy i)]
  [∀ i, MeasurableSingletonClass (G.strategy i)] [Fintype N] in
private theorem sum_sq_gain_le {B : ℝ} (hB : ∀ s b, |G.gain i s b| ≤ B) (s : G.Profile) :
    ∑ b, G.gain i s b ^ 2 ≤ Fintype.card (G.strategy i) * B ^ 2 := by
  simpa using Finset.sum_le_card_nsmul Finset.univ _ (B ^ 2) fun b _ =>
    sq_le_sq' (neg_le_of_abs_le (hB s b)) (le_of_abs_le (hB s b))

/-- **Regret matching has no regret, with a rate.** The mean square of the positive part of the
average regret is at most `|A| B² / n` after `n` rounds, whatever the other players do. Here `B`
bounds the gains.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 14.45 and Lemma 14.15.
There, the other players are Nature. -/
theorem IsRegretMatching.integral_energy_le {σ : ∀ i, G.PlayStrategy i}
    (h : G.IsRegretMatching i (σ i)) {B : ℝ} (hB : ∀ s b, |G.gain i s b| ≤ B) (n : ℕ) :
    ∫ x, OrthantDrift.energy (G.gain i) (past n x) ∂G.playLaw σ ≤
      n * (Fintype.card (G.strategy i) * B ^ 2) := by
  refine OrthantDrift.integral_energy_le (sum_sq_gain_le hB)
    (fun n h' => average_nonpos G i fun s => ?_) n
  have hp := h n h'
  set r := fun c => (OrthantDrift.total (G.gain i) h' c)⁺
  change ∀ b, (σ i n h').weights b * ∑ c, r c = r b at hp
  change ∑ a, (σ i n h').weights a * ∑ b, r b * G.gain i (update s i a) b = 0
  have h₁ : ∑ a, (σ i n h').weights a = 1 := StdSimplex.total_of_fintype _
  simp only [gain_update, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h₁, one_mul]
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hp a]
  ring

/-- **Regret matching has no regret.** Almost surely, the average regrets for all actions are at
most zero in the limit, whatever the other players do.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 14.44. There, the other
players are Nature. -/
theorem IsRegretMatching.ae_tendsto {σ : ∀ i, G.PlayStrategy i} (h : G.IsRegretMatching i (σ i)) :
    ∀ᵐ x ∂G.playLaw σ, ∀ b, Tendsto
      (fun n : ℕ => (OrthantDrift.total (G.gain i) (past n x) b)⁺ / n) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_abs_gain_le G i
  exact OrthantDrift.ae_tendsto_of_integral_energy_le one_pos fun n hn =>
    rate_of_linear hn (h.integral_energy_le hB n)

/-! ### Switching regret -/

omit [∀ i, Finite (G.strategy i)] [∀ i, MeasurableSpace (G.strategy i)]
  [∀ i, MeasurableSingletonClass (G.strategy i)] [Fintype N] in
/-- The squares of all switching gains in a round add up to at most `|A| B²`. -/
theorem sum_sq_switchGain_le {B : ℝ} (hB : ∀ s b, |G.gain i s b| ≤ B) (s : G.Profile) :
    ∑ c, G.switchGain i s c ^ 2 ≤ Fintype.card (G.strategy i) * B ^ 2 := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (s i)]
  · simpa [switchGain] using sum_sq_gain_le hB s
  · intro a _ ha
    simp [switchGain, ha.symm]
  · simp

/-- **Switching regrets vanish, with a rate.** The mean square of the vector of positive average
switching regrets is at most `|A| B² / n` after `n` rounds, whatever the other players do. Here `B`
bounds the gains. -/
theorem IsSwitchRegretMatching.integral_energy_le {σ : ∀ i, G.PlayStrategy i}
    (h : G.IsSwitchRegretMatching i (σ i)) {B : ℝ} (hB : ∀ s b, |G.gain i s b| ≤ B) (n : ℕ) :
    ∫ x, OrthantDrift.energy (G.switchGain i) (past n x) ∂G.playLaw σ ≤
      n * (Fintype.card (G.strategy i) * B ^ 2) := by
  classical
  refine OrthantDrift.integral_energy_le (sum_sq_switchGain_le hB)
    (fun n h' => average_nonpos G i fun s => ?_) n
  have hp := h n h'
  set r := fun a b => (OrthantDrift.total (G.switchGain i) h' (a, b))⁺
  change ∀ b, ∑ a, (σ i n h').weights a * r a b = (σ i n h').weights b * ∑ c, r b c at hp
  change ∑ a, (σ i n h').weights a * ∑ c : _ × _, r c.1 c.2 * G.switchGain i (update s i a) c = 0
  have h₁ (a : G.strategy i) : ∑ c : _ × _, r c.1 c.2 * G.switchGain i (update s i a) c =
      ∑ b, r a b * (G.payoff (update s i b) i - G.payoff (update s i a) i) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [switchGain]
    · intro a' _ ha
      simp [switchGain, ha.symm]
    · simp
  simp only [h₁, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, sub_eq_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, hp b]

/-- **Switching regrets vanish.** Almost surely, the average switching regrets are at most zero in
the limit, whatever the other players do. -/
theorem IsSwitchRegretMatching.ae_tendsto {σ : ∀ i, G.PlayStrategy i}
    (h : G.IsSwitchRegretMatching i (σ i)) :
    ∀ᵐ x ∂G.playLaw σ, ∀ c, Tendsto
      (fun n : ℕ => (OrthantDrift.total (G.switchGain i) (past n x) c)⁺ / n) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_abs_gain_le G i
  exact OrthantDrift.ae_tendsto_of_integral_energy_le one_pos fun n hn =>
    rate_of_linear hn (h.integral_energy_le hB n)

end

end GameTheoryLib.StrategicGame
