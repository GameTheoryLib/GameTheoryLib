module

public import GameTheoryLib.MathlibExtras.BinaryTree
public import GameTheoryLib.NormalForm.TwoPlayer

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Games on a binary tree

Two players choose the drift of a random walk. Before each coin, both players see the path and
choose actions at the same time. The backward equation reduces the game to one static game for each
path: the driver is the value of the static game, for the sensitivity of the solution.

* `TreeGame.isSaddlePoint_of_solvesBackward`: saddle points of the static games are a saddle point
  of the whole game. No solution has to be assumed, since `existsUnique_backward` gives one.
* `TreeGame.IsDriver.abs_sub_le`: the value of the static games changes at most as fast as the
  sensitivity. So the comparison theorem holds for every game.
* `TreeGame.expectedCost_eq_sum`: the mean cost is a sum over all paths of fair coins, with the
  density of Girsanov.

Reference: Cohen & Elliott, *A general theory of finite state backward stochastic difference
equations*, Stochastic Processes and their Applications 120 (2010), pp. 442–466. The games are the
discrete version of Hamadène & Lepeltier, *Zero-sum stochastic differential games and backward
equations*, Systems & Control Letters 24 (1995), pp. 259–263.
-/

namespace GameTheoryLib

@[expose] public section

open MathlibExtras.BinaryTree

/-- A zero-sum game on the tree. The first player minimizes the cost. Before each coin, both players
choose actions, which can depend on the path. The actions choose the drift of the coin. -/
structure TreeGame (U W : Type*) where
  /-- The mean of the next coin. -/
  drift : List Bool → U → W → ℝ
  /-- The cost of the actions before the next coin. -/
  runningCost : List Bool → U → W → ℝ
  /-- The cost at the end. -/
  terminalCost : List Bool → ℝ
  /-- The drift of a coin is between `-1` and `1`. -/
  abs_drift_le : ∀ h u w, |drift h u w| ≤ 1

namespace TreeGame

/-- The sum of the costs `c` along a path. -/
def pathCost (c : List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | _ :: h => pathCost c h + c h

variable {U W : Type*} (G : TreeGame U W)

/-- The mean of the total cost with `N` coins. -/
noncomputable def expectedCost (N : ℕ) (u : List Bool → U) (w : List Bool → W) : ℝ :=
  mean (fun h => G.drift h (u h) (w h)) N
    (fun h => pathCost (fun k => G.runningCost k (u k) (w k)) h + G.terminalCost h) []

/-- The whole game as one static game. A strategy is a function of the path, and all strategies are
allowed. -/
noncomputable def toZeroSumGame (N : ℕ) : ZeroSumGame (List Bool → U) (List Bool → W) ℝ where
  cost u w := G.expectedCost N u w

/-- The static game on the path `h`: the running cost plus the gain from the drift, for the
sensitivity `z`. -/
def staticGame (h : List Bool) (z : ℝ) : ZeroSumGame U W ℝ where
  cost u w := G.runningCost h u w + z * G.drift h u w

/-- The driver `H` contains the values of the static games: each static game has a saddle point with
the cost `H`. -/
def IsDriver (H : List Bool → ℝ → ℝ) : Prop :=
  ∀ h z, ∃ u w, (G.staticGame h z).IsSaddlePoint u w ∧ (G.staticGame h z).cost u w = H h z

variable {G} {H : List Bool → ℝ → ℝ} {N : ℕ} {u : List Bool → U} {w : List Bool → W}
  {Y Z : ℕ → List Bool → ℝ}

/-- The mean cost is an average over all paths of fair coins, with the density of the drift. -/
theorem expectedCost_eq_sum (N : ℕ) (u : List Bool → U) (w : List Bool → W) :
    G.expectedCost N u w = (∑ s : Fin N → Bool,
      density (fun h => G.drift h (u h) (w h)) (List.ofFn s) *
        (pathCost (fun k => G.runningCost k (u k) (w k)) (List.ofFn s) +
          G.terminalCost (List.ofFn s))) / 2 ^ N := by
  have h := density_mul_mean (fun h => G.drift h (u h) (w h))
    (fun h => pathCost (fun k => G.runningCost k (u k) (w k)) h + G.terminalCost h) N []
  rw [mean_zero_eq_sum] at h
  simpa [expectedCost, density] using h

private theorem mean_le (hY : SolvesBackward H G.terminalCost Y Z) (hle : ∀ h, h.length < N →
    (G.staticGame h (Z (N - (h.length + 1)) h)).cost (u h) (w h) ≤
      H h (Z (N - (h.length + 1)) h)) (n : ℕ) (h : List Bool) (hn : h.length + n = N) :
    mean (fun h => G.drift h (u h) (w h)) n
      (fun h => pathCost (fun k => G.runningCost k (u k) (w k)) h + G.terminalCost h) h ≤
        pathCost (fun k => G.runningCost k (u k) (w k)) h + Y n h := by
  induction n generalizing h with
  | zero => rw [mean, hY.terminal]
  | succ n ih =>
    have h₁ := ih (true :: h) (by simp; omega)
    have h₂ := ih (false :: h) (by simp; omega)
    have h₃ := hle h (by omega)
    have hs : N - (h.length + 1) = n := by omega
    obtain ⟨h₄, h₅⟩ := abs_le.mp (G.abs_drift_le h (u h) (w h))
    simp only [hs, staticGame] at h₃
    simp only [pathCost] at h₁ h₂
    have h₆ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ (1 + G.drift h (u h) (w h)) / 2)
    have h₇ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ (1 - G.drift h (u h) (w h)) / 2)
    refine (add_le_add h₆ h₇).trans ?_
    rw [hY.value_eq]
    linear_combination h₃ - G.drift h (u h) (w h) * hY.sensitivity_eq n h

private theorem le_mean (hY : SolvesBackward H G.terminalCost Y Z) (hle : ∀ h, h.length < N →
    H h (Z (N - (h.length + 1)) h) ≤
      (G.staticGame h (Z (N - (h.length + 1)) h)).cost (u h) (w h)) (n : ℕ) (h : List Bool)
    (hn : h.length + n = N) :
    pathCost (fun k => G.runningCost k (u k) (w k)) h + Y n h ≤
      mean (fun h => G.drift h (u h) (w h)) n
        (fun h => pathCost (fun k => G.runningCost k (u k) (w k)) h + G.terminalCost h) h := by
  induction n generalizing h with
  | zero => rw [mean, hY.terminal]
  | succ n ih =>
    have h₁ := ih (true :: h) (by simp; omega)
    have h₂ := ih (false :: h) (by simp; omega)
    have h₃ := hle h (by omega)
    have hs : N - (h.length + 1) = n := by omega
    obtain ⟨h₄, h₅⟩ := abs_le.mp (G.abs_drift_le h (u h) (w h))
    simp only [hs, staticGame] at h₃
    simp only [pathCost] at h₁ h₂
    have h₆ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ (1 + G.drift h (u h) (w h)) / 2)
    have h₇ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ (1 - G.drift h (u h) (w h)) / 2)
    refine le_trans ?_ (add_le_add h₆ h₇)
    rw [hY.value_eq]
    linear_combination h₃ + G.drift h (u h) (w h) * hY.sensitivity_eq n h

/-- If the static cost of `u` and `w` is the driver on every path with a coin left, then the mean
cost is the value of the backward equation at the start. -/
theorem expectedCost_eq_of_solvesBackward (hY : SolvesBackward H G.terminalCost Y Z)
    (hH : ∀ h, h.length < N → (G.staticGame h (Z (N - (h.length + 1)) h)).cost (u h) (w h) =
      H h (Z (N - (h.length + 1)) h)) : G.expectedCost N u w = Y N [] := by
  have h₁ := mean_le hY (fun h hh => (hH h hh).le) N [] (by simp)
  have h₂ := le_mean hY (fun h hh => (hH h hh).ge) N [] (by simp)
  simpa [expectedCost, pathCost] using le_antisymm h₁ h₂

/-- **Saddle points from backward equations on a tree.** Let `Y` and `Z` solve the backward
equation. On each path with a coin left, let `p h` and `q h` be a saddle point of the static game
for the sensitivity `Z`, with the cost `H`. Then `p` and `q` are a saddle point of the whole game.
By `expectedCost_eq_of_solvesBackward`, the value is `Y N []`. -/
theorem isSaddlePoint_of_solvesBackward (hY : SolvesBackward H G.terminalCost Y Z)
    {p : List Bool → U} {q : List Bool → W}
    (hsaddle : ∀ h, h.length < N →
      (G.staticGame h (Z (N - (h.length + 1)) h)).IsSaddlePoint (p h) (q h))
    (hH : ∀ h, h.length < N → (G.staticGame h (Z (N - (h.length + 1)) h)).cost (p h) (q h) =
      H h (Z (N - (h.length + 1)) h)) : (G.toZeroSumGame N).IsSaddlePoint p q := by
  intro u w
  have h₁ := mean_le (u := p) (w := w) hY
    (fun h hh => (hsaddle h hh (p h) (w h)).trans_eq (hH h hh)) N [] (by simp)
  have h₂ := le_mean (u := u) (w := q) hY
    (fun h hh => (hH h hh).ge.trans (hsaddle h hh (u h) (q h))) N [] (by simp)
  simpa [toZeroSumGame, expectedCost, pathCost] using h₁.trans h₂

/-- If every static game has a saddle point, then the whole game has one, for each number of coins.
Its value is the solution of the backward equation. -/
theorem IsDriver.exists_isSaddlePoint (hH : G.IsDriver H) (N : ℕ) :
    ∃ p q, (G.toZeroSumGame N).IsSaddlePoint p q ∧
      G.expectedCost N p q = backwardValue H G.terminalCost N [] := by
  choose p q hsaddle hcost using hH
  let Z := sensitivity H G.terminalCost
  have hY := solvesBackward_backwardValue H G.terminalCost
  exact ⟨fun h => p h (Z (N - (h.length + 1)) h), fun h => q h (Z (N - (h.length + 1)) h),
    isSaddlePoint_of_solvesBackward hY (fun h _ => hsaddle h _) fun h _ => hcost h _,
    expectedCost_eq_of_solvesBackward hY fun h _ => hcost h _⟩

/-- The value of the static game changes at most as fast as the sensitivity, because the drift is
between `-1` and `1`. -/
theorem IsDriver.abs_sub_le (hH : G.IsDriver H) (h : List Bool) (z z' : ℝ) :
    |H h z - H h z'| ≤ |z - z'| := by
  have key (z z' : ℝ) : H h z - H h z' ≤ |z - z'| := by
    obtain ⟨u, w, hs, hz⟩ := hH h z
    obtain ⟨u', w', hs', hz'⟩ := hH h z'
    have h₁ := hs u' w
    have h₂ := hs' u' w
    have h₃ : (z - z') * G.drift h u' w ≤ |z - z'| := (le_abs_self _).trans <|
      (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (G.abs_drift_le h u' w))
    rw [hz] at h₁
    rw [hz'] at h₂
    simp only [staticGame] at h₁ h₂
    linarith
  exact abs_le.mpr ⟨by linarith [key z' z, abs_sub_comm z z'], key z z'⟩

/-- **Comparison of games.** If the static games and the terminal cost are larger, then the value of
the whole game is larger. -/
theorem IsDriver.backwardValue_mono (hH : G.IsDriver H) {G' : TreeGame U W}
    {H' : List Bool → ℝ → ℝ} (hle : ∀ h z, H h z ≤ H' h z)
    (hξ : ∀ h, G.terminalCost h ≤ G'.terminalCost h) (n : ℕ) (h : List Bool) :
    backwardValue H G.terminalCost n h ≤ backwardValue H' G'.terminalCost n h :=
  MathlibExtras.BinaryTree.backwardValue_mono hle hξ hH.abs_sub_le n h

end TreeGame

end

end GameTheoryLib
