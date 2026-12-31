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
# Linear functions on a budget set

The budget set contains the vectors with nonnegative coordinates and a sum of at most `α`. The
linear function `x ↦ x ⬝ᵥ z` is largest on this set at a vector with the whole sum `α` in one
coordinate with the largest `z i`, or at zero if no `z i` is positive.
-/

namespace GameTheoryLib.MathlibExtras

@[expose] public section

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The vectors with nonnegative coordinates and a sum of at most `α`. -/
def budgetSet (ι : Type*) [Fintype ι] (α : ℝ) : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ α}

open Classical in
/-- The vector with the value `α` in one coordinate with the largest `z i`, if this `z i` is
positive. Otherwise, the vector zero. -/
noncomputable def focus (α : ℝ) (z : ι → ℝ) : ι → ℝ :=
  if h : ∃ i, 0 < z i ∧ ∀ j, z j ≤ z i then Pi.single h.choose α else 0

variable {α : ℝ} {z : ι → ℝ}

/-- The vector zero is in the budget set. -/
theorem zero_mem_budgetSet (hα : 0 ≤ α) : (0 : ι → ℝ) ∈ budgetSet ι α := by
  simp [budgetSet, hα]

/-- The vector `focus α z` is in the budget set. -/
theorem focus_mem_budgetSet (hα : 0 ≤ α) (z : ι → ℝ) : focus α z ∈ budgetSet ι α := by
  classical
  rw [focus]
  split_ifs with h
  · refine ⟨fun i => ?_, by simp⟩
    rw [Pi.single_apply]
    split_ifs
    exacts [hα, le_rfl]
  · exact zero_mem_budgetSet hα

/-- The linear function at `focus α z` is `α` times the positive part of the largest `z i`. -/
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

/-- On the budget set, the linear function is largest at `focus α z`. -/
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
