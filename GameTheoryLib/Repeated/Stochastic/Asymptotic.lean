module

public import GameTheoryLib.Repeated.Stochastic.Determinant
public import GameTheoryLib.Repeated.Stochastic.Shapley
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import GameTheoryLib.MathlibExtras.PolynomialBranch
import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.ZeroSum.Minimax
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The discounted value as the discount vanishes

The normalized value weighs the cost of stage `n` by `l * (1 - l) ^ n`. In a finite zero-sum
stochastic game it converges as `l` tends to zero, and the distance to the limit is at most
`C * l ^ a` for some `a > 0`.

The value is a bounded continuous root of a polynomial equation, by the determinant formula of
Attia and Oliu-Barton. This replaces the theory of semialgebraic sets that Bewley and Kohlberg use.
-/

namespace GameTheoryLib.ZeroSumStochasticGame

public section

open Convexity Filter MathlibExtras MatrixGame Set StochasticValue Topology

variable {S U W : Type*}

/-- The same costs and transitions with another discount factor. -/
@[expose]
def withDiscount (G : ZeroSumStochasticGame S U W) (d : ℝ) (h₀ : 0 ≤ d) (h₁ : d < 1) :
    ZeroSumStochasticGame S U W :=
  { G with discount := d, discount_nonneg := h₀, discount_lt_one := h₁ }

variable [Finite S] [Finite U] [Finite W] [Nonempty U] [Nonempty W]
  (G : ZeroSumStochasticGame S U W)

/-- The value of the game in which stage `n` has the weight `l * (1 - l) ^ n`, for `0 < l ≤ 1`. The
discount factor of `G` plays no role. -/
noncomputable def normalizedValue (l : ℝ) (s : S) : ℝ :=
  if h : 0 < l ∧ l ≤ 1 then
    l * (G.withDiscount (1 - l) (sub_nonneg.mpr h.2) (sub_lt_self 1 h.1)).value s
  else 0

variable {G} in
/-- The normalized value is a multiple of the discounted value. -/
theorem normalizedValue_eq {l : ℝ} (hl : l ∈ Ioc 0 1) (s : S) : G.normalizedValue l s =
    l * (G.withDiscount (1 - l) (sub_nonneg.mpr hl.2) (sub_lt_self 1 hl.1)).value s :=
  dite_eq_left hl

/-- The normalized value solves the Shapley equations. -/
theorem isDiscountedValue_normalizedValue [Fintype S] [Fintype U] [Fintype W] {l : ℝ}
    (hl : l ∈ Ioc 0 1) :
    IsDiscountedValue G.cost (fun s u w => (G.transition s u w).weights) l
      (G.normalizedValue l) := by
  intro s
  let H := G.withDiscount (1 - l) (sub_nonneg.mpr hl.2) (sub_lt_self 1 hl.1)
  obtain ⟨p, q, h⟩ := (H.auxiliary H.value s).exists_mixed_saddlePoint
  have hv := (isValue_of_isSaddlePoint h).const_mul hl.1.le
  rw [← H.shapley_eq_of_saddle h, H.shapley_value] at hv
  have hN (t : S) : G.normalizedValue l t = l * H.value t := normalizedValue_eq hl t
  have hM : stageMatrix G.cost (fun s u w => (G.transition s u w).weights) l
      (G.normalizedValue l) s = fun u w => l * (H.auxiliary H.value s).cost u w := by
    ext u w
    simp only [stageMatrix, hN, auxiliary, iConvexComb_eq_univ_sum, H, withDiscount, mul_add,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hN, hM]
  exact hv

section Bounds

variable [Fintype S] [Fintype U] [Fintype W] {g : S → U → W → ℝ} {q : S → U → W → S → ℝ}
  {l m C : ℝ} {v v' : S → ℝ}

omit [Finite S] [Finite U] [Finite W] [Nonempty U] [Nonempty W] [Fintype U] [Fintype W] in
private theorem sum_mul_le (hq : ∀ s u w t, 0 ≤ q s u w t) (hq₁ : ∀ s u w, ∑ t, q s u w t = 1)
    {c : ℝ} {f : S → ℝ} (hf : ∀ t, f t ≤ c) (s : S) (u : U) (w : W) :
    ∑ t, q s u w t * f t ≤ c :=
  calc ∑ t, q s u w t * f t ≤ ∑ t, q s u w t * c :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hf t) (hq s u w t)
    _ = c := by rw [← Finset.sum_mul, hq₁, one_mul]

omit [Finite S] [Finite U] [Finite W] [Nonempty U] [Nonempty W] in
/-- The values change by at most `2 * C * |l - m| / m`. -/
private theorem sub_le (hq : ∀ s u w t, 0 ≤ q s u w t) (hq₁ : ∀ s u w, ∑ t, q s u w t = 1)
    (hg : ∀ s u w, |g s u w| ≤ C) (hvC : ∀ s, |v s| ≤ C) (hm : 0 < m) (hm₁ : m ≤ 1)
    (h : IsDiscountedValue g q l v) (h' : IsDiscountedValue g q m v') (s : S) :
    v s - v' s ≤ 2 * C * |l - m| / m := by
  have := Nonempty.intro s
  obtain ⟨s₀, hs₀⟩ := Finite.exists_max fun s => v s - v' s
  refine (hs₀ s).trans ((le_div_iff₀ hm).mpr ?_)
  have key := (h s₀).le_add (h' s₀)
    (d := 2 * C * |l - m| + (1 - m) * (v s₀ - v' s₀)) fun u w => by
      have h₁ := sum_mul_le hq hq₁ hs₀ s₀ u w
      have h₂ : |∑ t, q s₀ u w t * v t| ≤ C := abs_le.mpr
        ⟨by
          have := sum_mul_le hq hq₁ (f := fun t => -v t) (c := C)
            (fun t => (neg_le_abs _).trans (hvC t)) s₀ u w
          simp only [mul_neg, Finset.sum_neg_distrib] at this
          linarith,
        sum_mul_le hq hq₁ (fun t => (le_abs_self _).trans (hvC t)) s₀ u w⟩
      simp only [mul_sub, Finset.sum_sub_distrib] at h₁
      have h₃ : (l - m) * (g s₀ u w - ∑ t, q s₀ u w t * v t) ≤ |l - m| * (2 * C) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        gcongr
        refine (abs_sub _ _).trans ?_
        linarith [hg s₀ u w]
      have h₄ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hm₁)
      unfold stageMatrix
      nlinarith
  nlinarith

omit [Finite S] [Finite U] [Finite W] [Nonempty U] [Nonempty W] in
private theorem abs_le_of_isDiscountedValue (hq : ∀ s u w t, 0 ≤ q s u w t)
    (hq₁ : ∀ s u w, ∑ t, q s u w t = 1) (hg : ∀ s u w, |g s u w| ≤ C) (hl : 0 < l) (hl₁ : l ≤ 1)
    (h : IsDiscountedValue g q l v) (s : S) : |v s| ≤ C := by
  have := Nonempty.intro s
  have hzero (c : ℝ) : IsValue (fun (_ : U) (_ : W) => c) c := by
    obtain ⟨⟨x, hx, hx₁, -⟩, y, hy, hy₁, -⟩ := h s
    exact ⟨⟨x, hx, hx₁, fun w => by rw [← Finset.sum_mul, hx₁, one_mul]⟩, y, hy, hy₁,
      fun u => by rw [← Finset.mul_sum, hy₁, mul_one]⟩
  rw [abs_le]
  constructor
  · obtain ⟨s₀, hs₀⟩ := Finite.exists_max fun s => -v s
    have key := (hzero 0).le_add (h s₀) (d := l * C + (1 - l) * -v s₀) fun u w => by
      have h₁ := mul_le_mul_of_nonneg_left (sum_mul_le hq hq₁ hs₀ s₀ u w) (sub_nonneg.mpr hl₁)
      simp only [mul_neg, Finset.sum_neg_distrib] at h₁
      have h₂ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hg s₀ u w)) hl.le
      unfold stageMatrix
      linarith
    have := hs₀ s
    nlinarith
  · obtain ⟨s₀, hs₀⟩ := Finite.exists_max v
    have key := (h s₀).le_add (hzero 0) (d := l * C + (1 - l) * v s₀) fun u w => by
      have h₁ := mul_le_mul_of_nonneg_left (sum_mul_le hq hq₁ hs₀ s₀ u w) (sub_nonneg.mpr hl₁)
      have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg s₀ u w)) hl.le
      unfold stageMatrix
      linarith
    have := hs₀ s
    nlinarith

end Bounds

omit [Finite S] [Finite U] [Finite W] [Nonempty U] [Nonempty W] in
private theorem transition_facts [Fintype S] :
    (∀ s u w t, 0 ≤ (G.transition s u w).weights t) ∧
      ∀ s u w, ∑ t, (G.transition s u w).weights t = 1 :=
  ⟨fun s u w t => (G.transition s u w).nonneg t, fun s u w => by simp⟩

omit [Nonempty U] [Nonempty W] in
/-- The stage costs are bounded. -/
theorem exists_abs_cost_le : ∃ C, 0 ≤ C ∧ ∀ s u w, |G.cost s u w| ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : S × U × W => |G.cost p.1 p.2.1 p.2.2|).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun s u w => (hC ⟨(s, u, w), rfl⟩).trans (le_max_left _ _)⟩

/-- The normalized values are bounded by the costs. -/
theorem abs_normalizedValue_le {C : ℝ} (hC : ∀ s u w, |G.cost s u w| ≤ C) {l : ℝ}
    (hl : l ∈ Ioc 0 1) (s : S) : |G.normalizedValue l s| ≤ C := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  exact abs_le_of_isDiscountedValue G.transition_facts.1 G.transition_facts.2 hC hl.1 hl.2
    (G.isDiscountedValue_normalizedValue hl) s

variable {G} in
/-- The Shapley equations have only one solution, the normalized value. -/
theorem normalizedValue_eq_of_isDiscountedValue [Fintype S] [Fintype U] [Fintype W] {l : ℝ}
    (hl : l ∈ Ioc 0 1) {v : S → ℝ}
    (h : IsDiscountedValue G.cost (fun s u w => (G.transition s u w).weights) l v) :
    G.normalizedValue l = v := by
  obtain ⟨C, -, hC⟩ := G.exists_abs_cost_le
  obtain ⟨hq, hq₁⟩ := G.transition_facts
  have hN := G.isDiscountedValue_normalizedValue hl
  funext s
  have h₁ := sub_le hq hq₁ hC (abs_le_of_isDiscountedValue hq hq₁ hC hl.1 hl.2 h) hl.1 hl.2 h hN s
  have h₂ := sub_le hq hq₁ hC (G.abs_normalizedValue_le hC hl) hl.1 hl.2 hN h s
  simp only [sub_self, abs_zero, mul_zero, zero_div] at h₁ h₂
  linarith

/-- The normalized value depends continuously on the discount rate. -/
theorem continuousOn_normalizedValue (s : S) :
    ContinuousOn (fun l => G.normalizedValue l s) (Ioc 0 1) := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  obtain ⟨C, -, hC⟩ := G.exists_abs_cost_le
  obtain ⟨hq, hq₁⟩ := G.transition_facts
  intro m hm
  have hlim : Tendsto (fun l => 2 * C * |l - m| / m + 2 * C * |m - l| / l) (𝓝[Ioc 0 1] m)
      (𝓝 0) := by
    have : ContinuousAt (fun l => 2 * C * |l - m| / m + 2 * C * |m - l| / l) m := by
      have := hm.1.ne'
      fun_prop (disch := assumption)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with l hl
  have h₁ := sub_le hq hq₁ hC (G.abs_normalizedValue_le hC hl) hm.1 hm.2
    (G.isDiscountedValue_normalizedValue hl) (G.isDiscountedValue_normalizedValue hm) s
  have h₂ := sub_le hq hq₁ hC (G.abs_normalizedValue_le hC hm) hl.1 hl.2
    (G.isDiscountedValue_normalizedValue hm) (G.isDiscountedValue_normalizedValue hl) s
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (G.abs_normalizedValue_le hC hm s)
  have h₃ : 0 ≤ 2 * C * |l - m| / m := div_nonneg (by positivity) hm.1.le
  have h₄ : 0 ≤ 2 * C * |m - l| / l := div_nonneg (by positivity) hl.1.le
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- The limit of the normalized value as the discount rate tends to zero. -/
noncomputable def limitValue (s : S) : ℝ :=
  limUnder (𝓝[>] 0) fun l => G.normalizedValue l s

/-- **The normalized values converge at a power rate.**

Reference: Bewley & Kohlberg, *The Asymptotic Theory of Stochastic Games* (1976), who prove an
expansion in fractional powers of the discount rate. -/
theorem exists_abs_normalizedValue_sub_le :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧ a ≤ 1 ∧
      ∀ l ∈ Ioc (0 : ℝ) 1, ∀ s, |G.normalizedValue l s - G.limitValue s| ≤ C * l ^ a := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  obtain ⟨B, -, hB⟩ := G.exists_abs_cost_le
  have hstate (s : S) : ∃ C a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ l ∈ Ioc (0 : ℝ) 1, |G.normalizedValue l s - G.limitValue s| ≤ C * l ^ a := by
    obtain ⟨P, hP, hroot⟩ := exists_polynomial (g := G.cost) G.transition_facts.1
      G.transition_facts.2 s
    obtain ⟨y, C, a, ha, ha₁, h⟩ := exists_abs_sub_le_mul_rpow hP (G.continuousOn_normalizedValue s)
      (fun l hl => G.abs_normalizedValue_le hB hl s)
      fun l hl => hroot l _ hl.1 hl.2 (G.isDiscountedValue_normalizedValue hl)
    have hlim : Tendsto (fun l => G.normalizedValue l s) (𝓝[>] 0) (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
        (g := fun l => C * l ^ a) ?_
      · filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with l hl
        exact h l hl
      · have : Continuous fun l : ℝ => C * l ^ a :=
          continuous_const.mul (continuous_id.rpow_const fun _ => .inr ha.le)
        simpa [Real.zero_rpow ha.ne'] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ⟨C, a, ha, ha₁, by rwa [show G.limitValue s = y from hlim.limUnder_eq]⟩
  choose C a ha ha₁ h using hstate
  obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
  obtain ⟨a', ha', ha'₁, hle⟩ : ∃ a' > (0 : ℝ), a' ≤ 1 ∧ ∀ s, a' ≤ a s := by
    rcases isEmpty_or_nonempty S with hS | hS
    · exact ⟨1, one_pos, le_rfl, fun s => hS.elim s⟩
    · obtain ⟨s, hs⟩ := Finite.exists_min a
      exact ⟨a s, ha s, ha₁ s, hs⟩
  refine ⟨max C' 0, a', le_max_right _ _, ha', ha'₁, fun l hl s => (h s l hl).trans ?_⟩
  exact mul_le_mul ((hC' ⟨s, rfl⟩).trans (le_max_left _ _))
    (Real.rpow_le_rpow_of_exponent_ge hl.1 hl.2 (hle s)) (Real.rpow_nonneg hl.1.le _)
    (le_max_right _ _)

/-- **The normalized values converge as the discount rate tends to zero.** -/
theorem tendsto_normalizedValue (s : S) :
    Tendsto (fun l => G.normalizedValue l s) (𝓝[>] 0) (𝓝 (G.limitValue s)) := by
  obtain ⟨C, a, -, ha, -, h⟩ := G.exists_abs_normalizedValue_sub_le
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (g := fun l => C * l ^ a) ?_
  · filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with l hl
    exact h l hl s
  · have : Continuous fun l : ℝ => C * l ^ a :=
      continuous_const.mul (continuous_id.rpow_const fun _ => .inr ha.le)
    simpa [Real.zero_rpow ha.ne'] using (this.tendsto 0).mono_left nhdsWithin_le_nhds

end

end GameTheoryLib.ZeroSumStochasticGame
