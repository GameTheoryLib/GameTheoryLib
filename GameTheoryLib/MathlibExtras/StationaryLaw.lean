module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Basic.Real.Basic

import GameTheoryLib.MathlibExtras.Brouwer
import GameTheoryLib.MathlibExtras.SimplexTopology
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Stationary laws of finite Markov chains

Every Markov chain on a finite set has a law that one step does not change. In a stationary law of a
chain with given jump rates, the flow into every state is equal to the flow out of it.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity

/-- A finite Markov chain with the transition laws `P` has a stationary law. -/
theorem exists_iConvexComb_eq_self {A : Type*} [Finite A] [Nonempty A] (P : A → StdSimplex ℝ A) :
    ∃ p : StdSimplex ℝ A, p.iConvexComb P = p := by
  classical
  let := Fintype.ofFinite A
  let f (v : A → ℝ) (b : A) : ℝ := ∑ a, v a * (P a).weights b
  have hf (p : StdSimplex ℝ A) : f p.weights = (p.iConvexComb P).weights := by
    funext b
    rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
  obtain ⟨_, ⟨p, rfl⟩, h⟩ := exists_fixedPoint_of_isCompact_convex (f := f)
    (Set.range_nonempty fun p : StdSimplex ℝ A => (p.weights : A → ℝ))
    (isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous)
    (convex_range_weights A) (by fun_prop) (by
      rintro _ ⟨p, rfl⟩
      exact ⟨p.iConvexComb P, (hf p).symm⟩)
  exact ⟨p, StdSimplex.weights_inj.mp (DFunLike.coe_injective ((hf p).symm.trans h))⟩

/-- A law that jumps to `b` with probability `r b` and stays at `a` otherwise. -/
theorem exists_weights_eq_add_ite {A : Type*} [Fintype A] [DecidableEq A] {r : A → ℝ}
    (hr : ∀ b, 0 ≤ r b) (h₁ : ∑ b, r b ≤ 1) (a : A) :
    ∃ p : StdSimplex ℝ A, ∀ b, p.weights b = r b + if b = a then 1 - ∑ c, r c else 0 := by
  refine ⟨⟨Finsupp.equivFunOnFinite.symm fun b => r b + if b = a then 1 - ∑ c, r c else 0,
    fun b => ?_, ?_⟩, fun b => rfl⟩
  · change 0 ≤ r b + if b = a then 1 - ∑ c, r c else 0
    split_ifs
    · linarith [hr b]
    · simpa using hr b
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp [Finset.sum_add_distrib]

/-- For all jump rates on a finite set, there is a law for which the flow into every state is equal
to the flow out of it. -/
theorem exists_sum_mul_eq_mul_sum {A : Type*} [Fintype A] [Nonempty A] {r : A → A → ℝ}
    (hr : ∀ a b, 0 ≤ r a b) :
    ∃ p : StdSimplex ℝ A, ∀ b, ∑ a, p.weights a * r a b = p.weights b * ∑ c, r b c := by
  classical
  let m : ℝ := 1 + ∑ a, ∑ b, r a b
  have hs (a : A) : ∑ b, r a b ≤ ∑ a, ∑ b, r a b :=
    Finset.single_le_sum (f := fun a => ∑ b, r a b)
      (fun a _ => Finset.sum_nonneg fun b _ => hr a b) (Finset.mem_univ a)
  have hm : 0 < m := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hr a b)
  have hrow (a : A) := exists_weights_eq_add_ite (r := fun b => r a b / m)
    (fun b => div_nonneg (hr a b) hm.le)
    (by rw [← Finset.sum_div, div_le_one hm]; exact (hs a).trans (by simp [m])) a
  choose P hP using hrow
  obtain ⟨p, hp⟩ := exists_iConvexComb_eq_self P
  refine ⟨p, fun b => ?_⟩
  have h := congrArg (fun p => p.weights b) hp
  simp only [weights_iConvexComb_apply, iConvexComb_eq_univ_sum, hP, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_div,
    ← mul_div_assoc] at h
  field_simp at h
  linear_combination h

end

end GameTheoryLib.MathlibExtras
