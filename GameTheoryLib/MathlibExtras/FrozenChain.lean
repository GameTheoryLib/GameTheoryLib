module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import GameTheoryLib.MathlibExtras.TrajectoryMeasure
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slowly changing chains and frozen chains

The law of the next symbol depends on the past, but it changes slowly. Then the symbols after a
given time almost follow the Markov chain in which the transition laws of that time are kept.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity MeasureTheory Trajectory

variable {X : Type*} [Fintype X]

/-- The transition operator of a finite Markov chain. It maps a function to its average after one
step. -/
@[expose]
noncomputable def transitionOp (P : X → StdSimplex ℝ X) : (X → ℝ) →L[ℝ] (X → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f s => (P s).iConvexComb f
      map_add' := fun f g => funext fun _ => iConvexComb_add _ f g
      map_smul' := fun c f => funext fun _ => iConvexComb_const_mul _ c f }

theorem transitionOp_apply (P : X → StdSimplex ℝ X) (f : X → ℝ) (s : X) :
    transitionOp P f s = (P s).iConvexComb f := rfl

/-- Averages do not increase the largest absolute value. -/
theorem norm_transitionOp_le (P : X → StdSimplex ℝ X) : ‖transitionOp P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun s => ?_
  have h (y : X) := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm f y))
  rw [transitionOp_apply, Real.norm_eq_abs, abs_le]
  exact ⟨(iConvexComb_const (P s) (-‖f‖)).symm.trans_le (iConvexComb_mono fun y _ => (h y).1),
    (iConvexComb_mono fun y _ => (h y).2).trans_eq (iConvexComb_const (P s) ‖f‖)⟩

/-- An operator power applied to a function has no larger values. -/
theorem norm_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E →L[ℝ] E}
    (hT : ‖T‖ ≤ 1) (n : ℕ) (f : E) : ‖(T ^ n) f‖ ≤ ‖f‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact (T.le_of_opNorm_le hT _).trans ((one_mul _).trans_le ih)

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Freeze the transitions after the first `m + 1` symbols. If the law of the next symbol after `j`
more steps differs from the frozen one by at most `c * j`, then the expected value of a function
after `w` more steps differs from its value for the frozen chain by at most `c * F * w ^ 2`. Here
`F` bounds the function, which can depend on the first `m + 1` symbols. -/
theorem abs_integral_sub_frozen_le {q : (n : ℕ) → (Fin n → X) → StdSimplex ℝ X} {m : ℕ}
    {T : (Fin (m + 1) → X) → (X → ℝ) →L[ℝ] (X → ℝ)} (hT : ∀ h, ‖T h‖ ≤ 1) {c F : ℝ} (hc : 0 ≤ c)
    (hq : ∀ (j : ℕ) (x : ℕ → X) (g : X → ℝ), |(q (m + 1 + j) (past (m + 1 + j) x)).iConvexComb g -
      T (past (m + 1) x) g (x (m + j))| ≤ c * j * ‖g‖)
    {f : (Fin (m + 1) → X) → X → ℝ} (hf : ∀ h, ‖f h‖ ≤ F) (w : ℕ) :
    |∫ x, f (past (m + 1) x) (x (m + w)) ∂law q -
      ∫ x, (T (past (m + 1) x) ^ w) (f (past (m + 1) x)) (x m) ∂law q| ≤ c * F * w ^ 2 := by
  have hF : 0 ≤ F := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (law q)
    exact (norm_nonneg _).trans (hf (past _ x))
  let Φ (j : ℕ) : ℝ := ∫ x, (T (past (m + 1) x) ^ (w - j)) (f (past (m + 1) x)) (x (m + j)) ∂law q
  have hint (n k : ℕ) (g : (Fin (m + 1) → X) → X → ℝ) :
      Integrable (fun x : ℕ → X => g (past (m + 1) x) (x (m + k))) (law q) :=
    integrable_past (m + 1 + k) fun h => g (fun i => h (Fin.castAdd k i)) (h ⟨m + k, by omega⟩)
  have hstep (j : ℕ) (hj : j < w) : |Φ (j + 1) - Φ j| ≤ c * F * w := by
    let g (h : Fin (m + 1) → X) : X → ℝ := (T h ^ (w - (j + 1))) (f h)
    have hg (h) : ‖g h‖ ≤ F := (norm_pow_apply_le (hT h) _ _).trans (hf h)
    have h₁ : Φ (j + 1) = ∫ x, (q (m + 1 + j) (past (m + 1 + j) x)).iConvexComb
        (g (past (m + 1) x)) ∂law q := by
      have h := integral_step q (m + 1 + j) fun h y => g (fun i => h (Fin.castAdd j i)) y
      refine Eq.trans ?_ h
      simp only [Φ, g]
      congr! 2 with x
      rw [show m + (j + 1) = m + 1 + j by omega]
      rfl
    have h₂ : Φ j = ∫ x, T (past (m + 1) x) (g (past (m + 1) x)) (x (m + j)) ∂law q := by
      simp only [Φ, g]
      congr! 2 with x
      rw [show w - j = w - (j + 1) + 1 by omega, pow_succ']
      rfl
    rw [h₁, h₂, ← integral_sub]
    · refine (abs_integral_le_integral_abs).trans ?_
      refine (integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _)
        (integrable_const (c * F * w))
        (.of_forall fun x => ?_)).trans_eq (by simp)
      refine (hq j x _).trans ?_
      have : (j : ℝ) ≤ w := by exact_mod_cast hj.le
      calc c * j * ‖g (past (m + 1) x)‖ ≤ c * w * F := by gcongr; exact hg _
        _ = c * F * w := by ring
    · exact integrable_past (m + 1 + j) fun h =>
        (q (m + 1 + j) h).iConvexComb (g fun i => h (Fin.castAdd j i))
    · exact hint 0 j fun h => T h (g h)
  have hsum (j : ℕ) (hj : j ≤ w) : |Φ j - Φ 0| ≤ c * F * w * j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ := hstep j hj
      have h₂ := ih (Nat.le_of_succ_le hj)
      have h₃ := abs_sub_le (Φ (j + 1)) (Φ j) (Φ 0)
      push_cast
      linarith
  have h := hsum w le_rfl
  simpa [Φ, sq, mul_assoc] using h

end

end GameTheoryLib.MathlibExtras
