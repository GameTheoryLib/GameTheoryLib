module

public import GameTheoryLib.Repeated.NoRegret.CorrelatedPlay

import GameTheoryLib.MathlibExtras.LazyProduct
import GameTheoryLib.MathlibExtras.ProductLaw
import GameTheoryLib.MathlibExtras.StationaryLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regret matching with inertia

In this procedure, a player compares every other action only with their last action. The probability
of a switch is proportional to the positive average regret for this switch. With the remaining
probability, the player repeats the last action. No system of equations has to be solved.

If all players follow the procedure, the average switching regrets vanish almost surely. Then the
empirical law of play converges to the set of correlated equilibria. One player alone does not have
this guarantee against arbitrary play of the others.

The proof splits time into blocks. In a short block, the regrets hardly change, so play is close to
independent Markov chains with fixed transitions. The chain of every player is lazy. So one more
step of one player's own chain hardly changes the law of play. But this step is the drift of the
regrets.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter Function MathlibExtras MeasureTheory Trajectory
open scoped Topology

variable {N : Type*} [DecidableEq N] (G : StrategicGame N ℝ) (i : N)

/-- After the first round, player `i` switches from their last action to another action `b` with
probability `R⁺ / μ`. Here `R` is the average regret for this switch. The first mixture is
arbitrary.

Reference: Hart & Mas-Colell, *A Simple Adaptive Procedure Leading to Correlated Equilibrium*
(2000), Section 2, and Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Section 6.5. -/
@[expose]
def IsInertialMatching (μ : ℝ) (σ : G.PlayStrategy i) : Prop :=
  ∀ (n : ℕ) (h : Fin (n + 1) → G.Profile) (b : G.strategy i), b ≠ h (Fin.last n) i →
    (σ (n + 1) h).weights b =
      (OrthantDrift.total (G.switchGain i) h (h (Fin.last n) i, b))⁺ / (μ * (n + 1 : ℕ))

/-! ### Jump rates -/

/-- The probability of a switch from `a` to `b` after the prefix `h`. -/
private noncomputable def jumpRate (μ : ℝ) {n : ℕ} (h : Fin n → G.Profile)
    (a b : G.strategy i) : ℝ :=
  (OrthantDrift.total (G.switchGain i) h (a, b))⁺ / (μ * n)

variable {G i} {μ B : ℝ}

private theorem jumpRate_nonneg (hμ : 0 < μ) {n : ℕ} (h : Fin n → G.Profile) (a b : G.strategy i) :
    0 ≤ G.jumpRate i μ h a b := div_nonneg (posPart_nonneg _) (by positivity)

private theorem jumpRate_self {n : ℕ} (h : Fin n → G.Profile) (a : G.strategy i) :
    G.jumpRate i μ h a a = 0 := by
  have h₁ (s : G.Profile) : G.switchGain i s (a, a) = 0 := by
    refine Set.indicator_apply_eq_zero.mpr fun hs => ?_
    change s i = a at hs
    simp [gain, deviate, ← hs]
  simp [jumpRate, OrthantDrift.total, h₁]

private theorem abs_switchGain_le (hB₀ : 0 ≤ B) (hB : ∀ s b, |G.gain i s b| ≤ B) (s : G.Profile)
    (c : G.strategy i × G.strategy i) : |G.switchGain i s c| ≤ B := by
  classical
  rw [switchGain, Set.indicator_apply]
  split_ifs
  · exact hB s c.2
  · simpa using hB₀

private theorem abs_total_le (hB₀ : 0 ≤ B) (hB : ∀ s b, |G.gain i s b| ≤ B) {n : ℕ}
    (h : Fin n → G.Profile) (c : G.strategy i × G.strategy i) :
    |OrthantDrift.total (G.switchGain i) h c| ≤ n * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun t _ => abs_switchGain_le hB₀ hB (h t) c

private theorem posPart_total_le (hB₀ : 0 ≤ B) (hB : ∀ s b, |G.gain i s b| ≤ B) {n : ℕ}
    (h : Fin n → G.Profile) (c : G.strategy i × G.strategy i) :
    (OrthantDrift.total (G.switchGain i) h c)⁺ ≤ n * B := by
  rw [posPart_def]
  exact sup_le ((le_abs_self _).trans (abs_total_le hB₀ hB h c)) (by positivity)

private theorem jumpRate_le (hμ : 0 < μ) (hB₀ : 0 ≤ B) (hB : ∀ s b, |G.gain i s b| ≤ B) {n : ℕ}
    (h : Fin n → G.Profile) (a b : G.strategy i) : G.jumpRate i μ h a b ≤ B / μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [jumpRate, Nat.cast_zero, mul_zero, div_zero]
    positivity
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine (div_le_div_of_nonneg_right (posPart_total_le hB₀ hB h (a, b))
      (by positivity)).trans_eq ?_
    field_simp

private theorem sum_jumpRate_le [Fintype (G.strategy i)] (hμ : 0 < μ) (hB₀ : 0 ≤ B)
    (hB : ∀ s b, |G.gain i s b| ≤ B) {n : ℕ} (h : Fin n → G.Profile) (a : G.strategy i) :
    ∑ b, G.jumpRate i μ h a b ≤ (Fintype.card (G.strategy i) - 1) * B / μ := by
  classical
  rw [← Finset.sum_erase _ (jumpRate_self h a)]
  refine (Finset.sum_le_card_nsmul _ _ (B / μ) fun b _ => jumpRate_le hμ hB₀ hB h a b).trans_eq ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨a⟩), Nat.cast_one, mul_div_assoc]

/-- In `j` rounds, the jump rates change by at most a multiple of `j / n`. -/
private theorem abs_jumpRate_sub_le (hμ : 0 < μ) (hB₀ : 0 ≤ B) (hB : ∀ s b, |G.gain i s b| ≤ B)
    {n : ℕ} (hn : 0 < n) (j : ℕ) (x : ℕ → G.Profile) (a b : G.strategy i) :
    |G.jumpRate i μ (past (n + j) x) a b - G.jumpRate i μ (past n x) a b| ≤
      2 * B / μ * (j / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  let T (m : ℕ) : ℝ := (OrthantDrift.total (G.switchGain i) (past m x) (a, b))⁺
  have h₀ : 0 ≤ T n := posPart_nonneg _
  have h₁ : T n ≤ n * B := posPart_total_le hB₀ hB _ _
  have h₂ : |T (n + j) - T n| ≤ j * B := by
    refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
    rw [OrthantDrift.total_past_add, add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul (Finset.range j) _ B fun t _ =>
      abs_switchGain_le hB₀ hB (x (n + t)) (a, b)
  have h₃ : G.jumpRate i μ (past (n + j) x) a b - G.jumpRate i μ (past n x) a b =
      ((T (n + j) - T n) - T n / n * j) / (μ * (n + j)) := by
    simp only [jumpRate, Nat.cast_add, T]
    field_simp
    ring
  have h₄ : |T n / n * j| ≤ j * B := by
    rw [abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hn').mpr h₁) hj
  rw [h₃, abs_div, abs_of_pos (by positivity : 0 < μ * (n + j : ℝ))]
  calc |T (n + j) - T n - T n / n * j| / (μ * (n + j)) ≤ (j * B + j * B) / (μ * n) := by
        gcongr
        · exact (abs_sub _ _).trans (add_le_add h₂ h₄)
        · linarith
    _ = 2 * B / μ * (j / n) := by
        field_simp
        ring

/-- The row for the action `a`: jump with the given rates, and stay otherwise. -/
private def IsRow [Fintype (G.strategy i)] [DecidableEq (G.strategy i)] (μ : ℝ) {n : ℕ}
    (h : Fin n → G.Profile) (a : G.strategy i) (p : MixedStrategy (G.strategy i)) : Prop :=
  ∀ b, p.weights b = G.jumpRate i μ h a b + if b = a then 1 - ∑ c, G.jumpRate i μ h a c else 0

section Row

variable [Fintype (G.strategy i)] [DecidableEq (G.strategy i)]

private theorem exists_isRow (hB₀ : 0 ≤ B) (hB : ∀ s b, |G.gain i s b| ≤ B) (hμ : 0 < μ)
    (hBμ : (Fintype.card (G.strategy i) - 1) * B ≤ μ) {n : ℕ} (h : Fin n → G.Profile)
    (a : G.strategy i) : ∃ p, IsRow (i := i) μ h a p :=
  exists_weights_eq_add_ite (jumpRate_nonneg hμ h a)
    ((sum_jumpRate_le hμ hB₀ hB h a).trans ((div_le_one hμ).mpr hBμ)) a

private theorem IsRow.l1Dist_le {n m : ℕ} {h : Fin n → G.Profile} {h' : Fin m → G.Profile}
    {a : G.strategy i} {p p' : MixedStrategy (G.strategy i)} (hp : IsRow μ h a p)
    (hp' : IsRow μ h' a p') {D : ℝ}
    (hD : ∀ b, |G.jumpRate i μ h a b - G.jumpRate i μ h' a b| ≤ D) :
    l1Dist p p' ≤ 2 * Fintype.card (G.strategy i) * D := by
  have h₁ : ∑ b, |G.jumpRate i μ h a b - G.jumpRate i μ h' a b| ≤
      Fintype.card (G.strategy i) * D := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ D fun b _ => hD b
  have h₂ (b : G.strategy i) : |p.weights b - p'.weights b| ≤
      |G.jumpRate i μ h a b - G.jumpRate i μ h' a b| +
        if b = a then ∑ c, |G.jumpRate i μ h a c - G.jumpRate i μ h' a c| else 0 := by
    rw [hp b, hp' b, add_sub_add_comm]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    split_ifs
    · rw [sub_sub_sub_cancel_left, abs_sub_comm, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    · simp
  refine (Finset.sum_le_sum fun b _ => h₂ b).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a]
  simp only [Finset.mem_univ, ite_true]
  linarith

/-- The drift of the energy is the change of the own payoff in one step of the own chain. -/
private theorem IsRow.sum_total_mul (hμ : 0 < μ) {n : ℕ} (hn : 0 < n) {h : Fin n → G.Profile}
    {s : G.Profile} {p : MixedStrategy (G.strategy i)} (hp : IsRow μ h (s i) p) :
    ∑ c, (OrthantDrift.total (G.switchGain i) h c)⁺ * G.switchGain i s c =
      μ * n * (p.iConvexComb (fun a => G.payoff (update s i a) i) - G.payoff s i) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h₁ : ∑ b, p.weights b = 1 := StdSimplex.total_of_fintype _
  have h₂ : p.iConvexComb (fun a => G.payoff (update s i a) i) - G.payoff s i =
      ∑ b, G.jumpRate i μ h (s i) b * G.gain i s b := by
    calc _ = ∑ b, p.weights b * G.gain i s b := by
          simp only [gain, deviate, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h₁, one_mul]
          rw [iConvexComb_eq_univ_sum]
      _ = _ := Finset.sum_congr rfl fun b _ => by
          rw [hp b, add_mul]
          split_ifs with hb
          · simp [hb, gain, deviate]
          · simp
  rw [h₂, Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_eq_single (s i)]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [switchGain, jumpRate, Set.mem_ofPred_eq, Set.indicator_of_mem]
    field_simp
  · intro a _ ha
    simp [switchGain, ha.symm]
  · simp

end Row

/-- The procedure is possible if `μ` is large enough. Here `B` bounds the gains. -/
theorem exists_isInertialMatching [Fintype (G.strategy i)] [Nonempty (G.strategy i)]
    (hB : ∀ s b, |G.gain i s b| ≤ B) (hμ : 0 < μ)
    (hBμ : (Fintype.card (G.strategy i) - 1) * B ≤ μ) : ∃ σ, G.IsInertialMatching i μ σ := by
  classical
  have key (n : ℕ) (h : Fin n → G.Profile) : ∃ p : MixedStrategy (G.strategy i),
      ∀ hn : 0 < n, IsRow μ h (h ⟨n - 1, by omega⟩ i) p := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨.single (Classical.arbitrary _), fun hn => absurd hn (lt_irrefl 0)⟩
    · have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB (h ⟨0, hn⟩) (h ⟨0, hn⟩ i))
      obtain ⟨p, hp⟩ := exists_isRow hB₀ hB hμ hBμ h (h ⟨n - 1, by omega⟩ i)
      exact ⟨p, fun _ => hp⟩
  choose σ hσ using key
  refine ⟨σ, fun n h b hb => ?_⟩
  have h₁ : IsRow μ h (h (Fin.last n) i) (σ (n + 1) h) := hσ (n + 1) h n.succ_pos
  rw [h₁ b, ite_eq_right_iff.mpr fun h' => absurd h' hb, add_zero]
  rfl

private theorem IsInertialMatching.isRow [Fintype (G.strategy i)] [DecidableEq (G.strategy i)]
    {σ : G.PlayStrategy i} (hσ : G.IsInertialMatching i μ σ) {n m : ℕ} (hn : n = m + 1)
    (x : ℕ → G.Profile) : IsRow μ (past n x) (x m i) (σ n (past n x)) := by
  subst hn
  have h₁ (b : G.strategy i) (hb : b ≠ x m i) :
      (σ (m + 1) (past (m + 1) x)).weights b = G.jumpRate i μ (past (m + 1) x) (x m i) b :=
    hσ m _ b hb
  intro b
  split_ifs with hb
  · have h₂ : ∑ b, (σ (m + 1) (past (m + 1) x)).weights b = 1 := StdSimplex.total_of_fintype _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x m i)),
      Finset.sum_congr rfl fun b hb => h₁ b (Finset.ne_of_mem_erase hb)] at h₂
    rw [hb, ← Finset.sum_erase Finset.univ (jumpRate_self (μ := μ) (past (m + 1) x) (x m i)),
      jumpRate_self]
    linarith
  · rw [h₁ b hb, add_zero]

/-! ### Convergence -/

variable [Fintype N] [∀ i, Fintype (G.strategy i)] [∀ i, MeasurableSpace (G.strategy i)]
  [∀ i, MeasurableSingletonClass (G.strategy i)]

/-- **A rate for regret matching with inertia.** Let all players follow the procedure. Then the mean
square of the vector of positive average switching regrets is at most of order `n ^ (-1/5)` after
`n` rounds. -/
theorem exists_integral_energy_le_of_isInertialMatching {σ : ∀ i, G.PlayStrategy i} {μ B : N → ℝ}
    (hB : ∀ i s b, |G.gain i s b| ≤ B i) (hμ : ∀ i, (Fintype.card (G.strategy i) - 1) * B i < μ i)
    (h : ∀ i, G.IsInertialMatching i (μ i) (σ i)) (i : N) : ∃ K, ∀ n : ℕ, 0 < n →
      (∫ x, OrthantDrift.energy (G.switchGain i) (past n x) ∂G.playLaw σ) / n ^ 2 ≤
        K * n ^ (-(1 / 5 : ℝ)) := by
  classical
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (G.playLaw σ)
  have hB₀ (i : N) : 0 ≤ B i := (abs_nonneg _).trans (hB i (x₀ 0) (x₀ 0 i))
  have hcard (i : N) : (1 : ℝ) ≤ Fintype.card (G.strategy i) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨x₀ 0 i⟩
  have hμ₀ (i : N) : 0 < μ i :=
    (mul_nonneg (sub_nonneg.mpr (hcard i)) (hB₀ i)).trans_lt (hμ i)
  choose row hrow using fun (i : N) (n : ℕ) (h : Fin n → G.Profile) (a : G.strategy i) =>
    exists_isRow (hB₀ i) (hB i) (hμ₀ i) (hμ i).le h a
  let T (n : ℕ) (h : Fin n → G.Profile) := productOp fun i => row i n h
  let q (n : ℕ) (h : Fin n → G.Profile) := independentProduct fun i => σ i n h
  -- The chance that player `i` repeats the last action is bounded from below.
  let δ : ℝ := (1 - (Fintype.card (G.strategy i) - 1) * B i / μ i) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr ((div_lt_one (hμ₀ i)).mpr (hμ i)))
  have hδ₁ : δ < 1 := by
    have : 0 ≤ (Fintype.card (G.strategy i) - 1) * B i / μ i :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr (hcard i)) (hB₀ i)) (hμ₀ i).le
    simp only [δ]
    linarith
  have hstay (n : ℕ) (h : Fin n → G.Profile) (a : G.strategy i) :
      δ ≤ (row i n h a).weights a := by
    rw [hrow i n h a a, jumpRate_self]
    have := sum_jumpRate_le (hμ₀ i) (hB₀ i) (hB i) h a
    simp only [ite_true, δ] at hδ ⊢
    linarith
  -- The rows change slowly.
  let C : ℝ := ∑ j, 2 * Fintype.card (G.strategy j) * (2 * B j / μ j)
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => by have := hB₀ j; have := hμ₀ j; positivity
  have hslow (m j : ℕ) (x : ℕ → G.Profile) (g : G.Profile → ℝ) :
      |(q (m + 1 + j) (past (m + 1 + j) x)).iConvexComb g - T _ (past (m + 1) x) g (x (m + j))| ≤
        C / (m + 1 : ℕ) * j * ‖g‖ := by
    refine (abs_iConvexComb_independentProduct_sub_le (fun s => norm_le_pi_norm g s) _
      (fun k => row k _ (past (m + 1) x) (x (m + j) k))).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (Finset.sum_le_sum fun k _ =>
      ((h k).isRow (m := m + j) (by omega) x).l1Dist_le (hrow k _ _ _) fun b =>
        abs_jumpRate_sub_le (hμ₀ k) (hB₀ k) (hB k) m.succ_pos j x _ b).trans_eq ?_
    simp only [C, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- The drift of the energy, as a function of the current profile.
  let f (n : ℕ) (h : Fin n → G.Profile) (s : G.Profile) : ℝ :=
    ∑ c, (OrthantDrift.total (G.switchGain i) h c)⁺ * G.switchGain i s c
  let F : ℝ := Fintype.card (G.strategy i × G.strategy i) * (B i * B i)
  have hF : 0 ≤ F := by have := hB₀ i; positivity
  have hf (n : ℕ) (h : Fin n → G.Profile) : ‖f n h‖ ≤ n * F := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s => ?_
    refine (norm_sum_le_of_le (f := fun c => (OrthantDrift.total (G.switchGain i) h c)⁺ *
      G.switchGain i s c) _ (n := fun _ => n * B i * B i) fun c _ => ?_).trans_eq ?_
    · rw [norm_mul, Real.norm_of_nonneg (posPart_nonneg _)]
      exact mul_le_mul (posPart_total_le (hB₀ i) (hB i) h c) (abs_switchGain_le (hB₀ i) (hB i) s c)
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg n) (hB₀ i))
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, F]
      ring
  let u (s : G.Profile) : ℝ := G.payoff s i
  have hfrozen (m w : ℕ) (h : Fin (m + 1) → G.Profile) (s : G.Profile) :
      (T _ h ^ (w + 1)) (f _ h) s ≤ μ i * (m + 1 : ℕ) * ‖u‖ * (1 / √δ) * (1 / √((w : ℝ) + 1)) := by
    have h₁ : f _ h = (μ i * (m + 1 : ℕ)) • fun s =>
        ((row i _ h (s i)).iConvexComb fun a => u (update s i a)) - u s := by
      funext s
      exact (hrow i _ h (s i)).sum_total_mul (hμ₀ i) m.succ_pos
    have h₂ := norm_productOp_pow_le (fun i => row i _ h) i hδ hδ₁ (hstay _ h) u (w + 1)
    have h₃ : √((1 - δ) / (δ * ((w + 1 : ℕ) + 1))) ≤ 1 / √δ * (1 / √((w : ℝ) + 1)) := by
      rw [one_div_mul_one_div, ← Real.sqrt_mul hδ.le, ← Real.sqrt_one, ← Real.sqrt_div zero_le_one,
        Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      push_cast
      gcongr <;> linarith
    have hμn : 0 ≤ μ i * (m + 1 : ℕ) := mul_nonneg (hμ₀ i).le (Nat.cast_nonneg _)
    rw [h₁, map_smul, Pi.smul_apply, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (((le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ s))).trans
      (h₂.trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg u)))) hμn).trans_eq (by ring)
  -- One block.
  let L : ℝ := Fintype.card (G.strategy i) * B i ^ 2
  have hL : 0 ≤ L := by positivity
  let a : ℝ := 4 * μ i * ‖u‖ * (1 / √δ)
  have ha : 0 ≤ a := by have := hμ₀ i; positivity
  let b : ℝ := 2 * (C * F) + L
  have hb : 0 ≤ b := by positivity
  refine ⟨a + 8 * b, fun n hn => OrthantDrift.div_sq_le_of_block_recurrence
    (e := fun n => ∫ x, OrthantDrift.energy (G.switchGain i) (past n x) ∂G.playLaw σ) ha hb
    (by simp [OrthantDrift.energy, OrthantDrift.total]) (fun n v hv => ?_) hn⟩
  have h₀ := OrthantDrift.integral_energy_add_le (μ := G.playLaw σ)
    (sum_sq_switchGain_le (hB i)) n v
  have hv₁ : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hv₂ : (v : ℝ) ^ 2 * L ≤ v ^ 3 * L := by gcongr; norm_num
  rcases n with - | m
  · simp only [OrthantDrift.total, Finset.univ_eq_empty, Finset.sum_empty, posPart_zero, zero_mul,
      Finset.sum_const_zero, integral_zero, mul_zero, add_zero, Nat.cast_zero] at h₀ ⊢
    refine h₀.trans ?_
    have : 0 ≤ 2 * (C * F) * v ^ 3 := by positivity
    simp only [b]
    linarith
  have hw (w : ℕ) (hw : w ∈ Finset.range v) :
      ∫ x, f _ (past (m + 1) x) (x (m + 1 + w)) ∂G.playLaw σ ≤
        μ i * (m + 1 : ℕ) * ‖u‖ * (1 / √δ) * (1 / √((w : ℝ) + 1)) + C * F * v ^ 2 := by
    have h₁ := abs_integral_sub_frozen_le (q := q) (T := T (m + 1))
      (fun h => norm_transitionOp_le _) (c := C / (m + 1 : ℕ)) (by positivity) (hslow m)
      (hf (m + 1)) (w + 1)
    have h₂ : ∫ x, (T _ (past (m + 1) x) ^ (w + 1)) (f _ (past (m + 1) x)) (x m) ∂G.playLaw σ ≤
        μ i * (m + 1 : ℕ) * ‖u‖ * (1 / √δ) * (1 / √((w : ℝ) + 1)) := by
      refine (integral_mono (integrable_past (m + 1) fun h =>
        (T _ h ^ (w + 1)) (f _ h) (h (Fin.last m))) (integrable_const _)
          fun x => hfrozen m w _ _).trans_eq (by simp)
    have h₃ : C / (m + 1 : ℕ) * ((m + 1 : ℕ) * F) * ((w + 1 : ℕ) : ℝ) ^ 2 ≤ C * F * v ^ 2 := by
      have : ((w + 1 : ℕ) : ℝ) ≤ v := by exact_mod_cast Finset.mem_range.mp hw
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc _ = C * F * ((w + 1 : ℕ) : ℝ) ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    have h₄ := (le_abs_self _).trans h₁
    rw [show m + 1 + w = m + (w + 1) by ring]
    change ∫ x, f _ (past (m + 1) x) (x (m + (w + 1))) ∂G.playLaw σ - _ ≤ _ at h₄
    change _ - ∫ x, (T _ (past (m + 1) x) ^ (w + 1)) (f _ (past (m + 1) x)) (x m) ∂G.playLaw σ ≤ _
      at h₄
    linarith
  have hsum := Finset.sum_le_sum hw
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hroot := mul_le_mul_of_nonneg_left (OrthantDrift.sum_one_div_sqrt_le v)
    (by have := hμ₀ i; positivity : 0 ≤ μ i * (m + 1 : ℕ) * ‖u‖ * (1 / √δ))
  refine h₀.trans ?_
  simp only [a, b]
  change _ + 2 * ∑ w ∈ Finset.range v, ∫ x, f _ (past (m + 1) x) (x (m + 1 + w)) ∂G.playLaw σ +
    v ^ 2 * L ≤ _
  linarith

/-- **Regret matching with inertia leads to correlated equilibria.** Let all players follow the
procedure, with `(|A i| - 1) * B i < μ i`. Here `B i` bounds the gains of player `i`. Then, almost
surely, the empirical law of play converges to the set of correlated equilibria.

Reference: Hart & Mas-Colell, *A Simple Adaptive Procedure Leading to Correlated Equilibrium*
(2000), Main Theorem. Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
state it without a proof as Theorem 171. -/
theorem ae_tendsto_infDist_of_isInertialMatching {σ : ∀ i, G.PlayStrategy i} {μ B : N → ℝ}
    (hB : ∀ i s b, |G.gain i s b| ≤ B i) (hμ : ∀ i, (Fintype.card (G.strategy i) - 1) * B i < μ i)
    (h : ∀ i, G.IsInertialMatching i (μ i) (σ i)) : ∀ᵐ x ∂G.playLaw σ,
      Tendsto (fun n => Metric.infDist ((G.empiricalPlay x n).weights : G.Profile → ℝ)
        G.correlatedWeights) atTop (𝓝 0) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (G.playLaw σ)
  have (i : N) : Nonempty (G.strategy i) := ⟨x₀ 0 i⟩
  have h₁ (i : N) := (exists_integral_energy_le_of_isInertialMatching hB hμ h i).elim
    fun K hK => OrthantDrift.ae_tendsto_of_integral_energy_le (by norm_num : (0 : ℝ) < 1 / 5) hK
  filter_upwards [ae_all_iff.mpr h₁] with x hx
  exact G.tendsto_infDist_correlatedWeights hx

end

end GameTheoryLib.StrategicGame
