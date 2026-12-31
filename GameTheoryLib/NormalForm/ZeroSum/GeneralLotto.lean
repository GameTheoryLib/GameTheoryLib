module

public import GameTheoryLib.NormalForm.ZeroSum.ContinuousBlotto

import GameTheoryLib.NormalForm.ZeroSum.BlottoParity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Lotto games

In a Blotto game, each division has to respect the budget. In a General Lotto game, only the mean
is fixed: each player chooses a probability law for one nonnegative number, with the mean `a` for
the first player and `b` for the second. The larger number wins. This describes many battlefields of
the same value, if a player may use a random total with a given mean.

The numbers are real numbers or natural numbers. Both games have a saddle point. A law secures a
bound against all laws with the mean `b` if its loss against a fixed number `y` is at most linear
in `y`, since the mean of a linear function only depends on `b`.
-/

namespace GameTheoryLib.ZeroSumGame.Lotto

@[expose] public section

open MeasureTheory ContinuousBlotto

variable {S : Type*} [MeasurableSpace S]

/-- The probability laws for which `v` has the mean `a`. -/
abbrev Law (v : S → ℝ) (a : ℝ) :=
  {μ : ProbabilityMeasure S // Integrable v (μ : Measure S) ∧ ∫ s, v s ∂(μ : Measure S) = a}

/-- The General Lotto game. Two numbers are drawn independently from laws with the means `a` and
`b`. The first player pays one if their number is smaller, and receives one if it is larger.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), §§2.2–2.3. -/
noncomputable def game (v : S → ℝ) (a b : ℝ) : ZeroSumGame (Law v a) (Law v b) ℝ where
  cost μ ν := ∫ z, battleLoss (v z.1) (v z.2) ∂((μ.1 : Measure S).prod (ν.1 : Measure S))

/-- The game with natural numbers. -/
noncomputable abbrev discreteGame (a b : ℝ) := game (fun n : ℕ => (n : ℝ)) a b

/-- The game with nonnegative real numbers. -/
noncomputable abbrev continuousGame (a b : ℝ) := game (fun x : NNReal => (x : ℝ)) a b

variable {v : S → ℝ} {a b : ℝ}

/-- An exchange of the players changes the sign of the cost. -/
theorem cost_swap (μ : Law v a) (ν : Law v b) : (game v a b).cost μ ν = -(game v b a).cost ν μ := by
  simp only [game]
  rw [← integral_prod_swap, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun z => battleLoss_swap _ _)

/-- A law whose loss against each number `y` is at most `c y + d` loses at most `c b + d` against
each law with the mean `b`. -/
theorem cost_le (hv : Measurable v) (μ : Law v a) {c d : ℝ}
    (h : ∀ y, ∫ x, battleLoss (v x) (v y) ∂(μ.1 : Measure S) ≤ c * v y + d) (ν : Law v b) :
    (game v a b).cost μ ν ≤ c * b + d := by
  have hi : Integrable (fun z : S × S => battleLoss (v z.1) (v z.2))
      ((μ.1 : Measure S).prod (ν.1 : Measure S)) :=
    Integrable.of_bound (measurable_battleLoss (hv.comp measurable_fst)
      (hv.comp measurable_snd)).aestronglyMeasurable 1 (ae_of_all _ fun z => abs_battleLoss_le _ _)
  simp only [game]
  rw [integral_prod_symm _ hi]
  refine (integral_mono hi.integral_prod_right ((ν.2.1.const_mul c).add (integrable_const d))
    h).trans_eq ?_
  rw [Pi.add_def, integral_add (ν.2.1.const_mul c) (integrable_const d), integral_const_mul, ν.2.2]
  simp

-- A law with a linear bound, before the mean becomes part of the type.
private structure Secures (v : S → ℝ) (μ : Measure S) (a c d : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  integrable : Integrable v μ
  mean : ∫ s, v s ∂μ = a
  bound : ∀ y, ∫ x, battleLoss (v x) (v y) ∂μ ≤ c * v y + d

private theorem Secures.exists_isSaddlePoint (hv : Measurable v) {μ ν : Measure S}
    {c d c' d' val : ℝ} (hμ : Secures v μ a c d) (hν : Secures v ν b c' d')
    (h : c * b + d = val) (h' : c' * a + d' = -val) :
    ∃ (p : Law v a) (q : Law v b), (p.1 : Measure S) = μ ∧ (q.1 : Measure S) = ν ∧
      (game v a b).IsSaddlePoint p q ∧ (game v a b).cost p q = val := by
  have h₁ (q : Law v b) : (game v a b).cost ⟨⟨μ, hμ.prob⟩, hμ.integrable, hμ.mean⟩ q ≤ val :=
    (cost_le hv _ hμ.bound q).trans_eq h
  have h₂ (p : Law v a) : val ≤ (game v a b).cost p ⟨⟨ν, hν.prob⟩, hν.integrable, hν.mean⟩ := by
    rw [cost_swap, le_neg]
    exact (cost_le hv _ hν.bound p).trans_eq h'
  exact ⟨⟨⟨μ, hμ.prob⟩, hμ.integrable, hμ.mean⟩, ⟨⟨ν, hν.prob⟩, hν.integrable, hν.mean⟩, rfl, rfl,
    fun p q => (h₁ q).trans (h₂ p), le_antisymm (h₁ _) (h₂ _)⟩

/-- The mixture that uses `ν` with probability `κ`, and `μ` otherwise. -/
noncomputable def mixture (κ : ℝ) (μ ν : Measure S) : Measure S :=
  ENNReal.ofReal (1 - κ) • μ + ENNReal.ofReal κ • ν

private theorem integral_mixture {κ : ℝ} (hκ : κ ∈ Set.Icc 0 1) {μ ν : Measure S} {f : S → ℝ}
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    ∫ s, f s ∂mixture κ μ ν = (1 - κ) * ∫ s, f s ∂μ + κ * ∫ s, f s ∂ν := by
  rw [mixture, integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
    (hν.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hκ.2), ENNReal.toReal_ofReal hκ.1, smul_eq_mul,
    smul_eq_mul]

private theorem Secures.mixture (hv : Measurable v) {κ a' c d c' d' : ℝ} (hκ : κ ∈ Set.Icc 0 1)
    {μ ν : Measure S} (hμ : Secures v μ a c d) (hν : Secures v ν a' c' d') :
    Secures v (mixture κ μ ν) ((1 - κ) * a + κ * a') ((1 - κ) * c + κ * c')
      ((1 - κ) * d + κ * d') := by
  have := hμ.prob
  have := hν.prob
  refine ⟨⟨?_⟩, ?_, ?_, fun y => ?_⟩
  · simp only [Lotto.mixture, add_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hκ.2) hκ.1]
    simp
  · exact (hμ.integrable.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hν.integrable.smul_measure ENNReal.ofReal_ne_top)
  · rw [integral_mixture hκ hμ.integrable hν.integrable, hμ.mean, hν.mean]
  · have hi (ρ : Measure S) [IsProbabilityMeasure ρ] :
        Integrable (fun x => battleLoss (v x) (v y)) ρ :=
      Integrable.of_bound (measurable_battleLoss hv measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun z => abs_battleLoss_le _ _)
    rw [integral_mixture hκ (hi μ) (hi ν)]
    have h₁ := mul_le_mul_of_nonneg_left (hμ.bound y) (sub_nonneg.mpr hκ.2)
    have h₂ := mul_le_mul_of_nonneg_left (hν.bound y) hκ.1
    linarith

private theorem secures_dirac [MeasurableSingletonClass S] (s : S) (hs : v s = 0) :
    Secures v (Measure.dirac s) 0 0 1 := by
  refine ⟨inferInstance, integrable_dirac (by simp), by simp [hs], fun y => ?_⟩
  rw [integral_dirac, zero_mul, zero_add]
  exact (abs_le.mp (abs_battleLoss_le _ _)).2

private theorem Secures.congr {μ : Measure S} {a' c d c' d' : ℝ} (h : Secures v μ a c d)
    (ha : a = a') (hc : c = c') (hd : d = d') : Secures v μ a' c' d' := ha ▸ hc ▸ hd ▸ h

section Discrete

/-- The uniform law on `0, 2, …, 2 m`. -/
noncomputable def evenLaw (m : ℕ) : Measure ℕ :=
  ∑ t ∈ Finset.range (m + 1), ENNReal.ofReal (1 / (m + 1)) • Measure.dirac (2 * t)

/-- The uniform law on `1, 3, …, 2 m + 1`. -/
noncomputable def oddLaw (m : ℕ) : Measure ℕ :=
  ∑ t ∈ Finset.range (m + 1), ENNReal.ofReal (1 / (m + 1)) • Measure.dirac (2 * t + 1)

private theorem secures_uniform (m : ℕ) (f : ℕ → ℕ) {a d : ℝ}
    (ha : ∑ t ∈ Finset.range (m + 1), (f t : ℝ) = a * (m + 1))
    (hd : ∀ y : ℕ, ∑ t ∈ Finset.range (m + 1), Blotto.battleLoss (f t) y ≤ y + d * (m + 1)) :
    Secures (fun n : ℕ => (n : ℝ))
      (∑ t ∈ Finset.range (m + 1), ENNReal.ofReal (1 / (m + 1)) • Measure.dirac (f t))
      a (1 / (m + 1)) d := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hi (g : ℕ → ℝ) : ∀ t ∈ Finset.range (m + 1),
      Integrable g (ENNReal.ofReal (1 / (m + 1) : ℝ) • Measure.dirac (f t)) := fun t _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint (g : ℕ → ℝ) : ∫ n, g n
      ∂(∑ t ∈ Finset.range (m + 1), ENNReal.ofReal (1 / (m + 1) : ℝ) • Measure.dirac (f t)) =
      (∑ t ∈ Finset.range (m + 1), g (f t)) / (m + 1) := by
    rw [integral_finsetSum_measure (hi g)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ← Finset.mul_sum]
    rw [ENNReal.toReal_ofReal (by positivity), one_div, div_eq_inv_mul]
  refine ⟨⟨?_⟩, integrable_finsetSum_measure.mpr (hi _), ?_, fun y => ?_⟩
  · simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast
    rw [mul_one_div_cancel hm.ne', ENNReal.ofReal_one]
  · rw [hint, ha, mul_div_cancel_right₀ _ hm.ne']
  · have hloss (x : ℕ) : battleLoss (x : ℝ) (y : ℝ) = Blotto.battleLoss x y := by
      simp [battleLoss, Blotto.battleLoss]
    simp only [hloss]
    rw [hint fun n => Blotto.battleLoss n y, div_le_iff₀ hm]
    refine (hd y).trans_eq ?_
    field_simp

private theorem sum_cast_range (m : ℕ) :
    ∑ t ∈ Finset.range (m + 1), (t : ℝ) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem secures_evenLaw (m : ℕ) :
    Secures (fun n : ℕ => (n : ℝ)) (evenLaw m) m (1 / (m + 1)) (-m / (m + 1)) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  refine secures_uniform m _ ?_ fun y => (Blotto.sum_battleLoss_even_le m y).trans_eq ?_
  · push_cast
    rw [← Finset.mul_sum, sum_cast_range]
    ring
  · field_simp
    ring

private theorem secures_oddLaw (m : ℕ) :
    Secures (fun n : ℕ => (n : ℝ)) (oddLaw m) (m + 1) (1 / (m + 1)) (-1) := by
  refine secures_uniform m _ ?_ fun y => (Blotto.sum_battleLoss_odd_le m y).trans_eq (by ring)
  push_cast
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_cast_range]
  simp
  ring

/-- **Whole mean for the stronger player.** Let the stronger player have the natural number `m + 1`
as their mean, and let the other mean be `b ≤ m + 1`. Then odd numbers are optimal for the stronger
player. The other player uses the same law with probability `b / (m + 1)`, and zero otherwise.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), Theorem 2. The
uniqueness statements there are not proved here. -/
theorem exists_isSaddlePoint_natCast (m : ℕ) (hb : 0 ≤ b) (hbm : b ≤ m + 1) :
    ∃ (p : Law (fun n : ℕ => (n : ℝ)) (m + 1)) (q : Law (fun n : ℕ => (n : ℝ)) b),
      (p.1 : Measure ℕ) = oddLaw m ∧
      (q.1 : Measure ℕ) = mixture (b / (m + 1)) (Measure.dirac 0) (oddLaw m) ∧
      (discreteGame (m + 1) b).IsSaddlePoint p q ∧
      (discreteGame (m + 1) b).cost p q = b / (m + 1) - 1 := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hκ : b / (m + 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hm).mpr hbm⟩
  have h := (secures_dirac (v := fun n : ℕ => (n : ℝ)) 0 (by simp)).mixture (by fun_prop) hκ
    (secures_oddLaw m)
  refine (secures_oddLaw m).exists_isSaddlePoint (by fun_prop)
    (h.congr (by field_simp; ring) rfl rfl) (by ring) ?_
  field_simp
  ring

/-- **Two means between the same natural numbers.** Let `m ≤ a, b ≤ m + 1`. Then both players mix
even and odd numbers, and the expected loss of the first player is `(b - a) / (m + 1)`.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), Theorem 3. The
uniqueness statement there is not proved here. -/
theorem exists_isSaddlePoint_of_between (m : ℕ) (ha : a ∈ Set.Icc (m : ℝ) (m + 1))
    (hb : b ∈ Set.Icc (m : ℝ) (m + 1)) :
    ∃ (p : Law (fun n : ℕ => (n : ℝ)) a) (q : Law (fun n : ℕ => (n : ℝ)) b),
      (p.1 : Measure ℕ) = mixture (a - m) (evenLaw m) (oddLaw m) ∧
      (q.1 : Measure ℕ) = mixture (b - m) (evenLaw m) (oddLaw m) ∧
      (discreteGame a b).IsSaddlePoint p q ∧
      (discreteGame a b).cost p q = (b - a) / (m + 1) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h {a : ℝ} (ha : a ∈ Set.Icc (m : ℝ) (m + 1)) : Secures (fun n : ℕ => (n : ℝ))
      (mixture (a - m) (evenLaw m) (oddLaw m)) a (1 / (m + 1)) (-a / (m + 1)) := by
    refine ((secures_evenLaw m).mixture (by fun_prop)
      ⟨by linarith [ha.1], by linarith [ha.2]⟩ (secures_oddLaw m)).congr (by ring) (by ring) ?_
    field_simp
    ring
  refine (h ha).exists_isSaddlePoint (by fun_prop) (h hb) ?_ ?_ <;>
  · field_simp
    ring

/-- **Different whole parts.** Let the stronger player have the mean `a` with
`m + 1 ≤ a ≤ m + 2`, and let the other mean be `b ≤ m + 1`. Then the stronger player mixes odd
numbers up to `2 m + 1` and up to `2 m + 3`. The other player uses even numbers up to `2 m + 2` with
probability `b / (m + 1)`, and zero otherwise.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), Theorem 4, with `m + 1`
for the number `m` there. The uniqueness statement is not proved here. -/
theorem exists_isSaddlePoint_of_le (m : ℕ) (ha : a ∈ Set.Icc (m + 1 : ℝ) (m + 2)) (hb : 0 ≤ b)
    (hbm : b ≤ m + 1) :
    ∃ (p : Law (fun n : ℕ => (n : ℝ)) a) (q : Law (fun n : ℕ => (n : ℝ)) b),
      (p.1 : Measure ℕ) = mixture (a - (m + 1)) (oddLaw m) (oddLaw (m + 1)) ∧
      (q.1 : Measure ℕ) = mixture (b / (m + 1)) (Measure.dirac 0) (evenLaw (m + 1)) ∧
      (discreteGame a b).IsSaddlePoint p q ∧
      (discreteGame a b).cost p q =
        (m + 2 - a) * (b / (m + 1)) + (a - (m + 1)) * (b / (m + 2)) - 1 := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hm₂ : (0 : ℝ) < m + 2 := by positivity
  have hκ : b / (m + 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hm).mpr hbm⟩
  have hsucc : ((m + 1 : ℕ) : ℝ) + 1 = m + 2 := by push_cast; ring
  have h₁ := (secures_oddLaw m).mixture (by fun_prop) (κ := a - (m + 1))
    ⟨by linarith [ha.1], by linarith [ha.2]⟩ (secures_oddLaw (m + 1))
  have h₂ := (secures_dirac (v := fun n : ℕ => (n : ℝ)) 0 (by simp)).mixture (by fun_prop) hκ
    (secures_evenLaw (m + 1))
  rw [hsucc] at h₁ h₂
  refine (h₁.congr (by ring) rfl rfl).exists_isSaddlePoint (by fun_prop)
    (h₂.congr (by push_cast; field_simp; ring) rfl rfl) (by ring) ?_
  push_cast
  field_simp
  ring

end Discrete

section Continuous

/-- The uniform law on the interval from zero to `2 a`. -/
noncomputable def uniformLaw (a : ℝ) : Measure NNReal :=
  (ENNReal.ofReal (1 / (2 * a)) • volume.restrict (Set.Icc 0 (2 * a))).map Real.toNNReal

private theorem secures_uniformLaw (ha : 0 < a) :
    Secures (fun x : NNReal => (x : ℝ)) (uniformLaw a) a (1 / a) (-1) := by
  have h2a : 0 < 2 * a := by positivity
  have hint {g : ℝ → ℝ} (hg : Measurable g) : ∫ x : NNReal, g x ∂uniformLaw a =
      1 / (2 * a) * ∫ t in Set.Icc 0 (2 * a), g t := by
    have h := integral_map (μ := ENNReal.ofReal (1 / (2 * a)) • volume.restrict (Set.Icc 0 (2 * a)))
      (φ := Real.toNNReal) (f := fun x : NNReal => g x) (by fun_prop)
      (hg.comp measurable_coe_nnreal_real).aestronglyMeasurable
    rw [uniformLaw, h, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun t ht => by simp [Real.coe_toNNReal t ht.1]
  have hprob : IsProbabilityMeasure (uniformLaw a) := by
    refine ⟨?_⟩
    rw [uniformLaw, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
      smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel h2a.ne', ENNReal.ofReal_one]
  have hle : ∀ᵐ x : NNReal ∂uniformLaw a, (x : ℝ) ≤ 2 * a := by
    rw [uniformLaw, ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
    refine Measure.ae_smul_measure ((ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun t ht => ?_)) _
    simpa [Real.coe_toNNReal t ht.1] using ht.2
  refine ⟨hprob, Integrable.of_bound (by fun_prop) (2 * a) (hle.mono fun x hx => by simpa using hx),
    ?_, fun y => ?_⟩
  · rw [hint (g := fun t => t) measurable_id, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h2a.le]
    simp only [integral_id]
    field_simp
    ring
  · rw [hint (g := fun t => battleLoss t y) (measurable_battleLoss measurable_id measurable_const)]
    have hy : (0 : ℝ) ≤ y := y.2
    have hle (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * a)) :
        battleLoss t y ≤ 2 * (Set.Icc 0 (y : ℝ)).indicator 1 t - 1 := by
      unfold battleLoss
      by_cases h : t ≤ y
      · rw [Set.indicator_of_mem (show t ∈ Set.Icc 0 (y : ℝ) from ⟨ht.1, h⟩)]
        split_ifs <;> norm_num
      · rw [Set.indicator_of_notMem fun h' : t ∈ Set.Icc 0 (y : ℝ) => h h'.2]
        simp [not_le.mp h, (not_le.mp h).not_gt]
    have hi : Integrable ((Set.Icc 0 (y : ℝ)).indicator (1 : ℝ → ℝ))
        (volume.restrict (Set.Icc 0 (2 * a))) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Icc
    have h₁ : ∫ t in Set.Icc 0 (2 * a), battleLoss t y ≤
        ∫ t in Set.Icc 0 (2 * a), (2 * (Set.Icc 0 (y : ℝ)).indicator (1 : ℝ → ℝ) t - 1) := by
      refine setIntegral_mono_on (Integrable.of_bound (measurable_battleLoss measurable_id
        measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun x => abs_battleLoss_le _ _))
        ((hi.const_mul 2).sub (integrable_const 1)) measurableSet_Icc hle
    rw [integral_sub (hi.const_mul 2) (integrable_const 1), integral_const_mul,
      integral_indicator_one measurableSet_Icc] at h₁
    have h₂ : (volume.restrict (Set.Icc 0 (2 * a))).real (Set.Icc 0 (y : ℝ)) ≤ y := by
      rw [measureReal_restrict_apply measurableSet_Icc]
      exact (measureReal_mono Set.inter_subset_left (by simp)).trans_eq (by simp [hy])
    have h₃ : ∫ _ in Set.Icc 0 (2 * a), (1 : ℝ) = 2 * a := by simp [h2a.le]
    rw [h₃] at h₁
    calc _ ≤ 1 / (2 * a) * (2 * (y : ℝ) - 2 * a) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by
        field_simp
        ring

/-- **General Lotto games with real numbers.** Let `0 ≤ b ≤ a` and `0 < a`. The uniform law on
`[0, 2 a]` is optimal for the player with the mean `a`. The other player uses the same law with
probability `b / a`, and zero otherwise. The expected loss of the first player is `b / a - 1`.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), Theorem 1. The
uniqueness statement there is not proved here. -/
theorem exists_isSaddlePoint_real (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) :
    ∃ (p : Law (fun x : NNReal => (x : ℝ)) a) (q : Law (fun x : NNReal => (x : ℝ)) b),
      (p.1 : Measure NNReal) = uniformLaw a ∧
      (q.1 : Measure NNReal) = mixture (b / a) (Measure.dirac 0) (uniformLaw a) ∧
      (continuousGame a b).IsSaddlePoint p q ∧ (continuousGame a b).cost p q = b / a - 1 := by
  have hκ : b / a ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one ha).mpr hba⟩
  have h := (secures_dirac (v := fun x : NNReal => (x : ℝ)) 0 (by simp)).mixture (by fun_prop) hκ
    (secures_uniformLaw ha)
  refine (secures_uniformLaw ha).exists_isSaddlePoint (by fun_prop)
    (h.congr (by field_simp; ring) rfl rfl) (by ring) ?_
  field_simp
  ring

end Continuous

end

end GameTheoryLib.ZeroSumGame.Lotto
