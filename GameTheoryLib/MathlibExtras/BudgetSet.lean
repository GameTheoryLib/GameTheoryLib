module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Linear payoffs on a budget set

A budget `α` is split over finitely many battlefields, and part of it may stay unused. If one unit
on battlefield `i` earns `z i`, then the best split puts the whole budget on one battlefield with
the largest `z i`, or uses nothing if no `z i` is positive. This is called a bang-bang rule.
-/

namespace GameTheoryLib.MathlibExtras

@[expose] public section

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The splits of a budget of at most `α` over the battlefields `ι`. -/
def budgetSet (ι : Type*) [Fintype ι] (α : ℝ) : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ α}

open Classical in
/-- Put the whole budget on a battlefield with the largest gain `z i`, if this gain is positive.
Otherwise, use nothing. -/
noncomputable def focus (α : ℝ) (z : ι → ℝ) : ι → ℝ :=
  if h : ∃ i, 0 < z i ∧ ∀ j, z j ≤ z i then Pi.single h.choose α else 0

variable {α : ℝ} {z : ι → ℝ}

theorem zero_mem_budgetSet (hα : 0 ≤ α) : (0 : ι → ℝ) ∈ budgetSet ι α := by
  simp [budgetSet, hα]

theorem focus_mem_budgetSet (hα : 0 ≤ α) (z : ι → ℝ) : focus α z ∈ budgetSet ι α := by
  classical
  rw [focus]
  split_ifs with h
  · refine ⟨fun i => ?_, by simp⟩
    rw [Pi.single_apply]
    split_ifs
    exacts [hα, le_rfl]
  · exact zero_mem_budgetSet hα

/-- The value of the best split is the budget times the positive part of the largest gain. -/
theorem focus_dotProduct (α : ℝ) (z : ι → ℝ) : focus α z ⬝ᵥ z = α * max 0 (⨆ i, z i) := by
  classical
  have hb : BddAbove (Set.range z) := Set.finite_range z |>.bddAbove
  rw [focus]
  split_ifs with h
  · obtain ⟨hpos, hmax⟩ := h.choose_spec
    have : Nonempty ι := ⟨h.choose⟩
    have hsup : ⨆ i, z i = z h.choose := le_antisymm (ciSup_le hmax) (le_ciSup hb _)
    rw [single_dotProduct, hsup, max_eq_right hpos.le]
  · have hle : ⨆ i, z i ≤ 0 := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · simp
      · obtain ⟨i, hi⟩ := Finite.exists_max z
        exact (ciSup_le hi).trans (not_lt.mp fun hpos => h ⟨i, hpos, hi⟩)
    rw [zero_dotProduct, max_eq_left hle, mul_zero]

/-- No split of the budget earns more than `focus`. -/
theorem dotProduct_le_focus {x : ι → ℝ} (hx : x ∈ budgetSet ι α) (z : ι → ℝ) :
    x ⬝ᵥ z ≤ focus α z ⬝ᵥ z := by
  rw [focus_dotProduct]
  have hz (i : ι) : z i ≤ max 0 (⨆ i, z i) :=
    (le_ciSup (Set.finite_range z).bddAbove i).trans (le_max_right _ _)
  calc x ⬝ᵥ z ≤ ∑ i, x i * max 0 (⨆ i, z i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i) (hx.1 i)
    _ = (∑ i, x i) * max 0 (⨆ i, z i) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hx.2 (le_max_left _ _)

end

end GameTheoryLib.MathlibExtras
