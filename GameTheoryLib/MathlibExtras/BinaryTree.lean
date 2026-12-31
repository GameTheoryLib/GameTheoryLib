module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Backward equations on a binary tree

The noise is a random walk: a fair coin gives the step `1` or `-1`. The stochastic integral is a
finite sum, so nothing has to be assumed about it.

A path is a list of coins, with the last coin first. An action can depend on the path so far.

* `density_mul_mean`: the theorem of Girsanov. A coin with the drift `θ` has the same means as a
  fair coin with a density.
* `existsUnique_backward`: a backward equation has exactly one solution.
* `backwardValue_mono`: the comparison theorem.

Reference: Cohen & Elliott, *A general theory of finite state backward stochastic difference
equations*, Stochastic Processes and their Applications 120 (2010), pp. 442–466.
-/

namespace GameTheoryLib.MathlibExtras.BinaryTree

@[expose] public section

/-- The step of the random walk for one coin. -/
def step (b : Bool) : ℝ := if b then 1 else -1

/-- The mean of `X` after `n` more coins, on the path `h`. The coin after a path `h` has the mean
`θ h`, so it gives `1` with the probability `(1 + θ h) / 2`. -/
noncomputable def mean (θ : List Bool → ℝ) : ℕ → (List Bool → ℝ) → List Bool → ℝ
  | 0, X, h => X h
  | n + 1, X, h =>
    (1 + θ h) / 2 * mean θ n X (true :: h) + (1 - θ h) / 2 * mean θ n X (false :: h)

/-- The density of the coins with the drift `θ` with respect to fair coins. -/
def density (θ : List Bool → ℝ) : List Bool → ℝ
  | [] => 1
  | b :: h => density θ h * (1 + step b * θ h)

/-- For fair coins, the mean is the average over all paths. -/
theorem mean_zero_eq_sum (X : List Bool → ℝ) (n : ℕ) (h : List Bool) :
    mean 0 n X h = (∑ s : Fin n → Bool, X (List.ofFn s ++ h)) / 2 ^ n := by
  induction n generalizing h with
  | zero => simp [mean]
  | succ n ih =>
    have hsum : ∑ s : Fin (n + 1) → Bool, X (List.ofFn s ++ h) =
        ∑ b : Bool, ∑ s : Fin n → Bool, X (List.ofFn s ++ b :: h) := by
      rw [← Fintype.sum_prod_type', ← (Fin.snocEquiv fun _ => Bool).sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [List.ofFn_succ']
      simp [Fin.snocEquiv]
    rw [mean, ih, ih, hsum, Fintype.sum_bool, pow_succ]
    simp only [Pi.zero_apply]
    field_simp
    ring

/-- **The theorem of Girsanov for random walks.** The mean for the drift `θ` is the mean for fair
coins after a product with the density. -/
theorem density_mul_mean (θ X : List Bool → ℝ) (n : ℕ) (h : List Bool) :
    density θ h * mean θ n X h = mean 0 n (fun k => density θ k * X k) h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [mean, mean, ← ih, ← ih]
    simp only [density, step, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false]
    ring

/-- The density has the mean one. -/
theorem mean_density (θ : List Bool → ℝ) (n : ℕ) : mean 0 n (density θ) [] = 1 := by
  have h₁ (n : ℕ) (h : List Bool) : mean θ n (fun _ => 1) h = 1 := by
    induction n generalizing h with
    | zero => rfl
    | succ n ih => rw [mean, ih, ih]; ring
  simpa [density, h₁] using (density_mul_mean θ (fun _ => 1) n []).symm

/-! ### Backward equations -/

/-- The solution of a backward equation with `n` coins left. The value at the end is `ξ`.
Before each coin, the value is the mean of the next value plus the driver `H`. The driver depends on
the path and on the sensitivity to the coin. -/
noncomputable def backwardValue (H : List Bool → ℝ → ℝ) (ξ : List Bool → ℝ) :
    ℕ → List Bool → ℝ
  | 0, h => ξ h
  | n + 1, h =>
    (backwardValue H ξ n (true :: h) + backwardValue H ξ n (false :: h)) / 2 +
      H h ((backwardValue H ξ n (true :: h) - backwardValue H ξ n (false :: h)) / 2)

/-- The sensitivity of the value to the next coin, with `n` coins left after it. -/
noncomputable def sensitivity (H : List Bool → ℝ → ℝ) (ξ : List Bool → ℝ) (n : ℕ)
    (h : List Bool) : ℝ :=
  (backwardValue H ξ n (true :: h) - backwardValue H ξ n (false :: h)) / 2

/-- The backward equation `Y' - Y = -H(Z) + Z * step` with the value `ξ` at the end. The number `n`
counts the coins that are left. -/
structure SolvesBackward (H : List Bool → ℝ → ℝ) (ξ : List Bool → ℝ)
    (Y Z : ℕ → List Bool → ℝ) : Prop where
  /-- The value at the end. -/
  terminal : ∀ h, Y 0 h = ξ h
  /-- The change of the value for each coin. -/
  step_eq : ∀ n h b, Y n (b :: h) = Y (n + 1) h - H h (Z n h) + step b * Z n h

theorem solvesBackward_backwardValue (H : List Bool → ℝ → ℝ) (ξ : List Bool → ℝ) :
    SolvesBackward H ξ (backwardValue H ξ) (sensitivity H ξ) where
  terminal _ := rfl
  step_eq n h b := by
    cases b <;> simp only [backwardValue, sensitivity, step, ite_true, Bool.false_eq_true,
      ite_false] <;> ring

/-- The sensitivity of a solution is half of the difference of the two next values. -/
theorem SolvesBackward.sensitivity_eq {H : List Bool → ℝ → ℝ} {ξ : List Bool → ℝ}
    {Y Z : ℕ → List Bool → ℝ} (h : SolvesBackward H ξ Y Z) (n : ℕ) (k : List Bool) :
    Z n k = (Y n (true :: k) - Y n (false :: k)) / 2 := by
  rw [h.step_eq n k true, h.step_eq n k false]
  simp only [step, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The value of a solution is the mean of the two next values plus the driver. -/
theorem SolvesBackward.value_eq {H : List Bool → ℝ → ℝ} {ξ : List Bool → ℝ}
    {Y Z : ℕ → List Bool → ℝ} (h : SolvesBackward H ξ Y Z) (n : ℕ) (k : List Bool) :
    Y (n + 1) k = (Y n (true :: k) + Y n (false :: k)) / 2 + H k (Z n k) := by
  rw [h.step_eq n k true, h.step_eq n k false]
  simp only [step, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- **Existence and uniqueness for backward equations.** No condition on the driver is necessary. -/
theorem existsUnique_backward (H : List Bool → ℝ → ℝ) (ξ : List Bool → ℝ) :
    ∃! p : (ℕ → List Bool → ℝ) × (ℕ → List Bool → ℝ), SolvesBackward H ξ p.1 p.2 := by
  refine ⟨(_, _), solvesBackward_backwardValue H ξ, ?_⟩
  rintro ⟨Y, Z⟩ h
  dsimp only at h
  have hY (n : ℕ) : ∀ k, Y n k = backwardValue H ξ n k := by
    induction n with
    | zero => exact h.terminal
    | succ n ih =>
      intro k
      rw [h.value_eq, h.sensitivity_eq, ih, ih, backwardValue]
  refine Prod.ext (funext₂ hY) (funext₂ fun n k => ?_)
  exact (h.sensitivity_eq n k).trans (by simp only [hY])

/-- **The comparison theorem.** A larger driver and a larger terminal value give a larger solution,
if one of the drivers changes at most as fast as the sensitivity. -/
theorem backwardValue_mono {H H' : List Bool → ℝ → ℝ} {ξ ξ' : List Bool → ℝ}
    (hH : ∀ h z, H h z ≤ H' h z) (hξ : ∀ h, ξ h ≤ ξ' h)
    (hL : ∀ h z z', |H h z - H h z'| ≤ |z - z'|) (n : ℕ) (h : List Bool) :
    backwardValue H ξ n h ≤ backwardValue H' ξ' n h := by
  induction n generalizing h with
  | zero => exact hξ h
  | succ n ih =>
    have h₁ := ih (true :: h)
    have h₂ := ih (false :: h)
    simp only [backwardValue]
    set a := backwardValue H ξ n (true :: h)
    set b := backwardValue H ξ n (false :: h)
    set a' := backwardValue H' ξ' n (true :: h)
    set b' := backwardValue H' ξ' n (false :: h)
    have h₃ := (le_abs_self _).trans (hL h ((a - b) / 2) ((a' - b') / 2))
    have h₄ : |(a - b) / 2 - (a' - b') / 2| ≤ (a' - a) / 2 + (b' - b) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [hH h ((a' - b') / 2)]

end

end GameTheoryLib.MathlibExtras.BinaryTree
