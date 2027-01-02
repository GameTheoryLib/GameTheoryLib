module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Powers of lazy contractions

A Markov chain that stays where it is with positive probability forgets the parity of the time.
After many steps, one more step hardly changes its law. This holds for every contraction in place
of the transition operator.
-/

namespace GameTheoryLib.MathlibExtras

public section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

/-- Let `Q` be a contraction, and let `P` stay put with weight `δ` and follow `Q` with weight
`1 - δ`. Then `P ^ (n + 1)` and `P ^ n` differ by at most `√((1 - δ) / (δ (n + 1)))`. The bound does
not depend on `Q`. -/
theorem norm_lazy_pow_succ_sub_le {Q : A} (hQ : ‖Q‖ ≤ 1) {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ ≤ 1) (n : ℕ) :
    ‖(δ • 1 + (1 - δ) • Q) ^ (n + 1) - (δ • 1 + (1 - δ) • Q) ^ n‖ ≤
      √((1 - δ) / (δ * (n + 1))) := by
  set q := 1 - δ with hq
  have hq₀ : 0 ≤ q := sub_nonneg.mpr h₁
  have hN : (0 : ℝ) < n + 1 := by positivity
  let B (m i : ℕ) : ℝ := (bernsteinPolynomial ℝ m i).eval q
  have hB (m i : ℕ) : B m i = m.choose i * q ^ i * δ ^ (m - i) := by
    simp [B, bernsteinPolynomial, hq]
  have hpow (m : ℕ) : (δ • 1 + q • Q) ^ m = ∑ i ∈ Finset.range (m + 1), B m i • Q ^ i := by
    have hc : Commute (q • Q) (δ • (1 : A)) := ((Commute.one_right Q).smul_left q).smul_right δ
    rw [add_comm, hc.add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB, smul_pow, smul_pow, one_pow, smul_mul_smul_comm, mul_one, ← nsmul_eq_mul',
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_assoc]
  -- Each coefficient of `P ^ n` is a multiple of the same coefficient of `P ^ (n + 1)`.
  have hcoef (i : ℕ) (hi : i ≤ n) : B n i = (n + 1 - i) / (δ * (n + 1)) * B (n + 1) i := by
    have h : (n.choose i * (n + 1) : ℝ) = (n + 1).choose i * (n + 1 - i) := by
      have h' := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq n i)
      push_cast [Nat.cast_sub (Nat.le_succ_of_le hi)] at h'
      exact h'
    rw [hB, hB, Nat.succ_sub hi, pow_succ δ]
    field_simp
    linear_combination q ^ i * h
  have hpow' : (δ • 1 + q • Q) ^ n = ∑ i ∈ Finset.range (n + 1 + 1),
      ((n + 1 - i) / (δ * (n + 1)) * B (n + 1) i) • Q ^ i := by
    rw [Finset.sum_range_succ, hpow]
    push_cast
    rw [sub_self, zero_div, zero_mul, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun i hi => by rw [hcoef i (Finset.mem_range_succ_iff.mp hi)]
  have hB₀ (i : ℕ) : 0 ≤ B (n + 1) i := by rw [hB]; positivity
  have hterm (i : ℕ) : ‖B (n + 1) i • Q ^ i -
      ((n + 1 - i) / (δ * (n + 1)) * B (n + 1) i) • Q ^ i‖ ≤
        |(n + 1) * q - i| * B (n + 1) i / (δ * (n + 1)) := by
    have h₂ : ‖Q ^ i‖ ≤ 1 := (norm_pow_le Q i).trans (pow_le_one₀ (norm_nonneg _) hQ)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) h₂).trans_eq ?_
    rw [show B (n + 1) i - (n + 1 - i) / (δ * (n + 1)) * B (n + 1) i =
      -(((n + 1) * q - i) * (B (n + 1) i / (δ * (n + 1)))) by rw [hq]; field_simp; ring,
      abs_neg, abs_mul, abs_of_nonneg (div_nonneg (hB₀ i) (by positivity)), mul_div_assoc]
  have hvar : ∑ i ∈ Finset.range (n + 1 + 1), ((n + 1) * q - i) ^ 2 * B (n + 1) i =
      (n + 1) * q * δ := by
    have h := congrArg (Polynomial.eval q) (bernsteinPolynomial.variance ℝ (n + 1))
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      Polynomial.eval_one, nsmul_eq_mul] at h
    push_cast at h
    rw [h, hq]
    ring
  have hsum : ∑ i ∈ Finset.range (n + 1 + 1), B (n + 1) i = 1 := by
    simpa [Polynomial.eval_finsetSum] using
      congrArg (Polynomial.eval q) (bernsteinPolynomial.sum ℝ (n + 1))
  have hcs : (∑ i ∈ Finset.range (n + 1 + 1), |(n + 1) * q - i| * B (n + 1) i) ^ 2 ≤
      (n + 1) * q * δ := by
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hB₀ i)
      (fun i _ => mul_nonneg (sq_nonneg ((n + 1) * q - i)) (hB₀ i)) fun i _ => le_of_eq ?_).trans_eq
      (by rw [hsum, hvar, one_mul])
    rw [mul_pow, sq_abs]
    ring
  rw [hpow' , hpow, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun i _ => hterm i).trans ?_
  rw [← Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow]
  refine (div_le_div_of_nonneg_right hcs (sq_nonneg _)).trans_eq ?_
  field_simp

/-- Let `K` consist of a lazy contraction and another contraction `S` that commutes with it. Then
after many steps of `K`, one more step of the lazy contraction hardly matters. -/
theorem norm_pow_mul_lazy_sub_one_le {S Q : A} (hS : ‖S‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) {δ : ℝ} (h₀ : 0 < δ)
    (h₁ : δ ≤ 1) (hc : Commute S (δ • 1 + (1 - δ) • Q)) (n : ℕ) :
    ‖(S * (δ • 1 + (1 - δ) • Q)) ^ n * (δ • 1 + (1 - δ) • Q - 1)‖ ≤
      √((1 - δ) / (δ * (n + 1))) := by
  rw [hc.mul_pow, mul_assoc, mul_sub, mul_one, ← pow_succ]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    ((norm_pow_le S n).trans (pow_le_one₀ (norm_nonneg _) hS))).trans
      (norm_lazy_pow_succ_sub_le hQ h₀ h₁ n))

end

end GameTheoryLib.MathlibExtras
