module

public import GameTheoryLib.MathlibExtras.TrajectoryMeasure
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random sums that stay close to the nonpositive orthant

Every symbol of a random sequence yields a vector. The energy of a prefix is the squared distance of
the sum of these vectors from the nonpositive orthant. If the next vector never points away from the
orthant on average, then the energy grows at most linearly. If the energy grows more slowly than the
square of the time, then the positive parts of the average vector converge to zero.
-/

namespace GameTheoryLib.MathlibExtras.OrthantDrift

public section

open Convexity Filter MeasureTheory Trajectory
open scoped Topology

variable {X C : Type*} (g : X → C → ℝ)

/-- The sum of the vectors along a finite prefix. -/
@[expose]
def total {n : ℕ} (h : Fin n → X) (c : C) : ℝ := ∑ i, g (h i) c

/-- The sum over a prefix of an infinite sequence. -/
theorem total_past (n : ℕ) (x : ℕ → X) (c : C) :
    total g (past n x) c = ∑ t ∈ Finset.range n, g (x t) c :=
  Fin.sum_univ_eq_sum_range (fun t => g (x t) c) n

/-- The sum over a longer prefix. -/
theorem total_past_add (n v : ℕ) (x : ℕ → X) (c : C) :
    total g (past (n + v) x) c = total g (past n x) c + ∑ w ∈ Finset.range v, g (x (n + w)) c := by
  simp only [total_past, Finset.sum_range_add]

variable [Fintype C]

/-- The squared distance of the sum from the nonpositive orthant. -/
@[expose]
def energy {n : ℕ} (h : Fin n → X) : ℝ := ∑ c, (total g h c)⁺ ^ 2

theorem energy_nonneg {n : ℕ} (h : Fin n → X) : 0 ≤ energy g h :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {g} {L : ℝ}

/-- The change of the energy in `v` steps. -/
theorem energy_past_add_le (hL : ∀ y, ∑ c, g y c ^ 2 ≤ L) (n v : ℕ) (x : ℕ → X) :
    energy g (past (n + v) x) ≤ energy g (past n x) +
      2 * ∑ w ∈ Finset.range v, ∑ c, (total g (past n x) c)⁺ * g (x (n + w)) c + v ^ 2 * L := by
  have h₁ (c : C) : (total g (past (n + v) x) c)⁺ ^ 2 ≤ (total g (past n x) c)⁺ ^ 2 +
      2 * ∑ w ∈ Finset.range v, (total g (past n x) c)⁺ * g (x (n + w)) c +
        v * ∑ w ∈ Finset.range v, g (x (n + w)) c ^ 2 := by
    rw [total_past_add, ← Finset.mul_sum]
    set a := total g (past n x) c
    set b := ∑ w ∈ Finset.range v, g (x (n + w)) c
    have h₂ : (a + b)⁺ ^ 2 ≤ (a⁺ + b) ^ 2 := by
      rcases le_total (a + b) 0 with h | h
      · rw [posPart_eq_zero.mpr h, zero_pow two_ne_zero]
        exact sq_nonneg _
      · rw [posPart_eq_self.mpr h]
        exact pow_le_pow_left₀ h (by linarith [le_posPart a]) 2
    have h₃ : b ^ 2 ≤ v * ∑ w ∈ Finset.range v, g (x (n + w)) c ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range v) (f := fun w => g (x (n + w)) c)
    linarith
  refine (Finset.sum_le_sum fun c _ => h₁ c).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := Finset.univ)]
  have h₄ : ∑ w ∈ Finset.range v, ∑ c, g (x (n + w)) c ^ 2 ≤ v * L := by
    simpa using Finset.sum_le_card_nsmul (Finset.range v) _ L fun w _ => hL (x (n + w))
  have h₅ := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) v)
  change _ ≤ energy g (past n x) + _ + _
  rw [energy]
  linarith

variable [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]

/-- The change of the expected energy in `v` steps. -/
theorem integral_energy_add_le {μ : Measure (ℕ → X)} [IsProbabilityMeasure μ]
    (hL : ∀ y, ∑ c, g y c ^ 2 ≤ L) (n v : ℕ) :
    ∫ x, energy g (past (n + v) x) ∂μ ≤ ∫ x, energy g (past n x) ∂μ +
      2 * ∑ w ∈ Finset.range v, ∫ x, ∑ c, (total g (past n x) c)⁺ * g (x (n + w)) c ∂μ +
        v ^ 2 * L := by
  let F (h : Fin n → X) (y : X) : ℝ := ∑ c, (total g h c)⁺ * g y c
  have hF (w : ℕ) : Integrable (fun x => F (past n x) (x (n + w))) μ :=
    integrable_past (n + (w + 1)) fun h =>
      F (fun i => h (Fin.castAdd (w + 1) i)) (h ⟨n + w, by omega⟩)
  have hS := (integrable_finsetSum (Finset.range v) fun w _ => hF w).const_mul 2
  have hE := integrable_past (μ := μ) n fun h => energy g h
  refine (integral_mono (integrable_past (n + v) fun h => energy g h)
    ((hE.add hS).add (integrable_const (v ^ 2 * L))) fun x =>
      energy_past_add_le hL n v x).trans_eq ?_
  refine (integral_add (hE.add hS) (integrable_const _)).trans ?_
  refine congrArg₂ (· + ·) ((integral_add hE hS).trans ?_) (by simp)
  rw [integral_const_mul, integral_finsetSum _ fun w _ => hF w]

/-- If the next vector never points away from the orthant on average, given the past, then the
expected energy is at most `L` for each step. Here `L` bounds the squared lengths. -/
theorem integral_energy_le (hL : ∀ y, ∑ c, g y c ^ 2 ≤ L)
    {q : (n : ℕ) → (Fin n → X) → StdSimplex ℝ X}
    (hq : ∀ n h, (q n h).iConvexComb (fun y => ∑ c, (total g h c)⁺ * g y c) ≤ 0) (n : ℕ) :
    ∫ x, energy g (past n x) ∂law q ≤ n * L := by
  induction n with
  | zero => simp [energy, total]
  | succ n ih =>
    let F (h : Fin n → X) (y : X) : ℝ := ∑ c, (total g h c)⁺ * g y c
    have h₀ : ∫ x, F (past n x) (x n) ∂law q ≤ 0 := by
      rw [integral_step q n F]
      exact integral_nonpos fun x => hq n _
    have h₁ := integral_energy_add_le (μ := law q) hL n 1
    simp only [Finset.sum_range_one, add_zero, Nat.cast_one, one_pow, one_mul] at h₁
    change _ ≤ _ + 2 * ∫ x, F (past n x) (x n) ∂law q + L at h₁
    push_cast
    linarith

private theorem ae_tendsto_zero_of_summable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} (h₀ : ∀ n x, 0 ≤ F n x) (hF : ∀ n, Integrable (F n) μ)
    (hs : Summable fun n => ∫ x, F n x ∂μ) : ∀ᵐ x ∂μ, Tendsto (F · x) atTop (𝓝 0) := by
  have hm (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (F n x)) μ :=
    (hF n).1.aemeasurable.ennreal_ofReal
  have hfin : ∫⁻ x, ∑' n, ENNReal.ofReal (F n x) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hF _) (ae_of_all _ (h₀ _))]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin] with x hx
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
  simpa [Function.comp_def, ENNReal.toReal_ofReal (h₀ _ x)] using h

/-- If the expected energy grows more slowly than the square of the time, by a power of the time,
then the positive parts of the average vector converge to zero almost surely. -/
theorem ae_tendsto_of_integral_energy_le {μ : Measure (ℕ → X)} [IsFiniteMeasure μ] {K a : ℝ}
    (ha : 0 < a) (h : ∀ n : ℕ, 0 < n → (∫ x, energy g (past n x) ∂μ) / n ^ 2 ≤ K * n ^ (-a)) :
    ∀ᵐ x ∂μ, ∀ c, Tendsto (fun n : ℕ => (total g (past n x) c)⁺ / n) atTop (𝓝 0) := by
  -- Along geometric times, the expected values are summable.
  let r (k : ℕ) : ℝ := 1 + 1 / (k + 1)
  have hr (k : ℕ) : 1 < r k := lt_add_of_pos_right _ (by positivity)
  let N (k n : ℕ) : ℕ := ⌊r k ^ n⌋₊
  have hN (k n : ℕ) : r k ^ n / 2 ≤ N k n := by
    have h₁ : (1 : ℝ) ≤ r k ^ n := one_le_pow₀ (hr k).le
    have h₂ := Nat.lt_floor_add_one (r k ^ n)
    have h₃ : (1 : ℝ) ≤ N k n := by exact_mod_cast Nat.one_le_floor_iff _ |>.mpr h₁
    simp only [N] at h₃ ⊢
    linarith
  have hN₀ (k n : ℕ) : 0 < N k n := by
    have := (div_pos (pow_pos (zero_lt_one.trans (hr k)) n) two_pos).trans_le (hN k n)
    exact_mod_cast this
  have hK : 0 ≤ K := by
    have := h 1 one_pos
    simp only [Nat.cast_one, one_pow, div_one, Real.one_rpow, mul_one] at this
    exact (integral_nonneg fun x => energy_nonneg g _).trans this
  have hsum (k : ℕ) : ∀ᵐ x ∂μ,
      Tendsto (fun n => energy g (past (N k n) x) / (N k n : ℝ) ^ 2) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_summable
      (fun n x => div_nonneg (energy_nonneg g _) (sq_nonneg _))
      (fun n => (integrable_past (N k n) fun h => energy g h).div_const _) ?_
    have hgeo : Summable fun n : ℕ => K * 2 ^ a * (r k ^ (-a)) ^ n :=
      (summable_geometric_of_lt_one (Real.rpow_nonneg (zero_lt_one.trans (hr k)).le _)
        (Real.rpow_lt_one_of_one_lt_of_neg (hr k) (neg_neg_of_pos ha))).mul_left _
    refine hgeo.of_nonneg_of_le (fun n => integral_nonneg fun x =>
      div_nonneg (energy_nonneg g _) (sq_nonneg _)) fun n => ?_
    have hrn := pow_pos (zero_lt_one.trans (hr k)) n
    rw [integral_div]
    refine (h _ (hN₀ k n)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    calc (N k n : ℝ) ^ (-a) ≤ (r k ^ n / 2) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (hN k n) (neg_nonpos.mpr ha.le)
      _ = 2 ^ a * (r k ^ (-a)) ^ n := by
          rw [Real.div_rpow hrn.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
            mul_comm, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul
            (zero_lt_one.trans (hr k)).le, ← Real.rpow_mul (zero_lt_one.trans (hr k)).le,
            mul_comm (n : ℝ)]
  rw [← ae_all_iff] at hsum
  filter_upwards [hsum] with x hx c
  -- Between these times, the sum changes slowly.
  obtain ⟨B, hB⟩ : ∃ B, ∀ y, -g y c ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun y => -g y c).bddAbove
    exact ⟨B, fun y => hB ⟨y, rfl⟩⟩
  let u (n : ℕ) : ℝ := (total g (past n x) c)⁺ + n * max B 0
  have hu : Monotone u := by
    refine monotone_nat_of_le_succ fun n => ?_
    have h₁ : total g (past (n + 1) x) c = total g (past n x) c + g (x n) c := by
      simpa using total_past_add g n 1 x c
    have h₂ : (total g (past n x) c)⁺ ≤ (total g (past (n + 1) x) c)⁺ + max B 0 := by
      have h₃ := le_posPart (total g (past (n + 1) x) c)
      have h₄ := posPart_nonneg (total g (past (n + 1) x) c)
      have h₅ := (hB (x n)).trans (le_max_left B 0)
      rw [posPart_def]
      exact sup_le (by linarith) (add_nonneg h₄ (le_max_right _ _))
    simp only [u]
    push_cast
    linarith
  have hlim : Tendsto (fun n => u n / n) atTop (𝓝 (max B 0)) := by
    refine tendsto_div_of_monotone_of_tendsto_div_floor_pow u _ hu r hr ?_ fun k => ?_
    · simpa [r] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · have h₁ : Tendsto (fun n => (total g (past (N k n) x) c)⁺ / N k n) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => by positivity) (fun n => ?_)
          (by simpa only [Real.sqrt_zero] using (hx k).sqrt)
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow]
        exact div_le_div_of_nonneg_right (Finset.single_le_sum
          (f := fun c => (total g (past (N k n) x) c)⁺ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ c)) (sq_nonneg _)
      refine (zero_add (max B 0) ▸ h₁.add_const (max B 0)).congr fun n => ?_
      have : (N k n : ℝ) ≠ 0 := by exact_mod_cast (hN₀ k n).ne'
      simp only [u, add_div]
      rw [mul_div_cancel_left₀ _ this]
  refine (sub_self (max B 0) ▸ hlim.sub_const (max B 0)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [u, add_div]
  rw [mul_div_cancel_left₀ _ this, add_sub_cancel_right]

/-- Let a sequence grow by at most `a * n * √v + b * v ^ 3` in the `v` steps after time `n`. Then it
grows at most like `n ^ (9 / 5)`. Blocks of length `n ^ (2 / 5)` give this rate. -/
theorem div_sq_le_of_block_recurrence {e : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₀ : e 0 ≤ 0) (h : ∀ n v : ℕ, 0 < v → e (n + v) ≤ e n + a * n * √v + b * v ^ 3) {n : ℕ}
    (hn : 0 < n) : e n / n ^ 2 ≤ (a + 8 * b) * n ^ (-(1 / 5 : ℝ)) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by positivity
  let y : ℝ := n ^ (1 / 5 : ℝ)
  have hy₁ : 1 ≤ y := Real.one_le_rpow hn₁ (by norm_num)
  have hy₀ : 0 < y := by positivity
  have hy : y ^ 5 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn₀.le]
    norm_num
  let v : ℕ := ⌈y ^ 2⌉₊
  have hv₁ : y ^ 2 ≤ v := Nat.le_ceil _
  have hv₂ : (v : ℝ) ≤ 2 * y ^ 2 := by
    have h₁ : (v : ℝ) < y ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ : 1 ≤ y ^ 2 := one_le_pow₀ hy₁
    linarith
  have hv₀ : 0 < v := Nat.cast_pos.mp ((by positivity : 0 < y ^ 2).trans_le hv₁)
  have hvn : v ≤ n := Nat.ceil_le.mpr (hy ▸ pow_le_pow_right₀ hy₁ (by norm_num))
  -- Add up the blocks after the remainder.
  have hsum (k : ℕ) : n % v + k * v ≤ n →
      e (n % v + k * v) ≤ b * v ^ 3 + k * (a * n * √v + b * v ^ 3) := by
    induction k with
    | zero =>
      intro _
      simp only [zero_mul, add_zero, Nat.cast_zero]
      rcases Nat.eq_zero_or_pos (n % v) with hr | hr
      · rw [hr]
        exact h₀.trans (by positivity)
      · have h₁ := h 0 (n % v) hr
        have h₂ : ((n % v : ℕ) : ℝ) ^ 3 ≤ v ^ 3 := by
          gcongr
          exact (Nat.mod_lt n hv₀).le
        have h₃ := mul_le_mul_of_nonneg_left h₂ hb
        simp only [zero_add, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h₁
        linarith
    | succ k ih =>
      intro hk
      have h₁ : n % v + k * v ≤ n := le_trans (by gcongr; omega) hk
      have h₂ := h (n % v + k * v) v hv₀
      have h₃ : a * ((n % v + k * v : ℕ) : ℝ) * √v ≤ a * n * √v := by
        gcongr
      rw [show n % v + (k + 1) * v = n % v + k * v + v by ring]
      push_cast at h₂ h₃ ⊢
      linarith [ih h₁]
  have hk := hsum (n / v) (by rw [mul_comm, Nat.mod_add_div])
  rw [mul_comm (n / v) v, Nat.mod_add_div] at hk
  have hq : ((n / v : ℕ) : ℝ) ≤ n / v := Nat.cast_div_le
  have hv₃ : (0 : ℝ) < v := by exact_mod_cast hv₀
  have hvn' : (v : ℝ) ≤ n := by exact_mod_cast hvn
  have hsq : y ≤ √v := Real.le_sqrt_of_sq_le hv₁
  have hsq' : √(v : ℝ) / v ≤ 1 / y := by
    rw [Real.sqrt_div_self']
    exact one_div_le_one_div_of_le hy₀ hsq
  have hfin : e n ≤ a * n ^ 2 / y + 2 * b * n * v ^ 2 := by
    calc e n ≤ b * v ^ 3 + n / v * (a * n * √v + b * v ^ 3) := hk.trans (by gcongr)
      _ = b * v ^ 2 * v + a * n ^ 2 * (√v / v) + b * n * v ^ 2 := by
        field_simp
        ring
      _ ≤ b * v ^ 2 * n + a * n ^ 2 * (1 / y) + b * n * v ^ 2 := by gcongr
      _ = a * n ^ 2 / y + 2 * b * n * v ^ 2 := by ring
  rw [Real.rpow_neg hn₀.le, div_le_iff₀ (by positivity)]
  change e n ≤ (a + 8 * b) * y⁻¹ * n ^ 2
  calc e n ≤ a * n ^ 2 / y + 2 * b * n * (2 * y ^ 2) ^ 2 := hfin.trans (by gcongr)
    _ = (a + 8 * b) * y⁻¹ * n ^ 2 := by
      rw [← hy]
      field_simp
      ring

/-- The first `v` terms of `1 / √n` add up to at most `2 √v`. -/
theorem sum_one_div_sqrt_le (v : ℕ) :
    ∑ w ∈ Finset.range v, 1 / √((w : ℝ) + 1) ≤ 2 * √v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h₁ : 0 < √((v : ℝ) + 1) := by positivity
    have h₂ : √(v : ℝ) ^ 2 = v := Real.sq_sqrt (Nat.cast_nonneg v)
    have h₃ : √((v : ℝ) + 1) ^ 2 = v + 1 := Real.sq_sqrt (by positivity)
    have h₄ : 1 / √((v : ℝ) + 1) ≤ 2 * √((v : ℝ) + 1) - 2 * √v := by
      rw [div_le_iff₀ h₁]
      nlinarith [sq_nonneg (√((v : ℝ) + 1) - √v)]
    linarith

end

end GameTheoryLib.MathlibExtras.OrthantDrift
