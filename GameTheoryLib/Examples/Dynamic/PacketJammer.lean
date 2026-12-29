module

public import GameTheoryLib.Dynamic.BinaryTree.Game
public import Mathlib.Algebra.Order.Interval.Set.Instances

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packets and a jammer who both pay for energy

A transmitter has a fixed number of time slots to deliver a file. In each slot, they can send a
packet for the energy price `e`, and a jammer can block the slot for the energy price `j`. A packet
arrives if it is sent and not blocked. Both choose at the same time and may randomize, and then both
see if a packet arrived. At the end, the transmitter gets a reward that depends on all slots.

The best actions depend on the path, through the sensitivity `z` of the value to the next packet.

* If a packet is worth less than its energy, `2 * z ≤ e`, nothing is sent.
* If jamming is too expensive, `2 * z ≤ j`, the packet is sent for sure and never blocked.
* Otherwise both randomize. The transmitter sends with probability `j / (2 * z)`, and the jammer
  blocks with probability `1 - e / (2 * z)`.

The arrival of a packet changes the law of all later slots, so the cost is a mean for a random walk
whose drift depends on the path. The backward equation reduces it to one static game for each path.

Power control with a price for energy is studied in Le Treust & Lasaulce, *A repeated game
formulation of energy-efficient decentralized power control* (2010). There, the payoff is the number
of bits per unit of energy, several transmitters disturb each other, and there is no jammer.
-/

namespace GameTheoryLib.Examples.PacketJammer

@[expose] public section

open GameTheoryLib.BinaryTree Set

variable {e j : ℝ}

/-- The jammer blocks the slot with probability `u` and minimizes. The transmitter sends with
probability `w` and maximizes the reward `ξ` minus their own energy plus the energy of the jammer.
-/
def game (e j : ℝ) (ξ : List Bool → ℝ) : TreeGame (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) where
  drift _ u w := 2 * (w * (1 - u)) - 1
  runningCost _ u w := j * u - e * w
  terminalCost := ξ
  abs_drift_le _ u w := by
    obtain ⟨u, hu₀, hu₁⟩ := u
    obtain ⟨w, hw₀, hw₁⟩ := w
    dsimp only
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hw₀ (sub_nonneg.mpr hu₁)]

/-- The value of the static game for the sensitivity `z`. -/
noncomputable def driver (e j z : ℝ) : ℝ :=
  if 2 * z ≤ e then -z else if 2 * z ≤ j then z - e else j - z - j * e / (2 * z)

/-- The best probability to block the slot. -/
noncomputable def jam (he : 0 < e) (j z : ℝ) : Icc (0 : ℝ) 1 :=
  if h : 2 * z ≤ max e j then 0
  else ⟨1 - e / (2 * z), by
    have h := (max_lt_iff.mp (not_le.mp h)).1
    have h₁ : e / (2 * z) ≤ 1 := (div_le_one (he.trans h)).mpr h.le
    have h₂ : 0 ≤ e / (2 * z) := div_nonneg he.le (he.trans h).le
    exact ⟨by linarith, by linarith⟩⟩

/-- The best probability to send. -/
noncomputable def send (hj : 0 < j) (e z : ℝ) : Icc (0 : ℝ) 1 :=
  if 2 * z ≤ e then 0
  else if h : 2 * z ≤ j then 1
  else ⟨j / (2 * z), div_nonneg hj.le (hj.trans (not_le.mp h)).le,
    (div_le_one (hj.trans (not_le.mp h))).mpr (not_le.mp h).le⟩

variable (ξ : List Bool → ℝ)

/-- The best actions in one slot, for each sensitivity. -/
theorem isSaddlePoint_staticGame (he : 0 < e) (hj : 0 < j) (h : List Bool) (z : ℝ) :
    ((game e j ξ).staticGame h z).IsSaddlePoint (jam he j z) (send hj e z) ∧
      ((game e j ξ).staticGame h z).cost (jam he j z) (send hj e z) = driver e j z := by
  have hcost (u w : Icc (0 : ℝ) 1) : ((game e j ξ).staticGame h z).cost u w =
      j * u - e * w + z * (2 * (w * (1 - u)) - 1) := rfl
  have key (h₁ : ∀ w : Icc (0 : ℝ) 1, ((game e j ξ).staticGame h z).cost (jam he j z) w ≤
      driver e j z) (h₂ : ∀ u : Icc (0 : ℝ) 1, driver e j z ≤
        ((game e j ξ).staticGame h z).cost u (send hj e z)) :
      ((game e j ξ).staticGame h z).IsSaddlePoint (jam he j z) (send hj e z) ∧
        ((game e j ξ).staticGame h z).cost (jam he j z) (send hj e z) = driver e j z :=
    ⟨fun u w => (h₁ w).trans (h₂ u), (h₁ _).antisymm (h₂ _)⟩
  refine key (fun ⟨w, hw₀, hw₁⟩ => ?_) fun ⟨u, hu₀, hu₁⟩ => ?_
  · rw [hcost]
    by_cases h₁ : 2 * z ≤ e
    · simp only [jam, driver, h₁, le_max_of_le_left h₁, dite_true, ite_true, Icc.coe_zero]
      nlinarith
    by_cases h₂ : 2 * z ≤ j
    · simp only [jam, driver, h₁, h₂, le_max_of_le_right h₂, dite_true, ite_true, ite_false,
        Icc.coe_zero]
      nlinarith [not_le.mp h₁]
    · have hz : 0 < z := by linarith [not_le.mp h₁]
      have h₃ : ¬ 2 * z ≤ max e j := not_le.mpr (max_lt (not_le.mp h₁) (not_le.mp h₂))
      simp only [jam, driver, h₁, h₂, h₃, dite_false, ite_false]
      refine le_of_eq ?_
      field_simp
      ring
  · rw [hcost]
    by_cases h₁ : 2 * z ≤ e
    · simp only [send, driver, h₁, ite_true, Icc.coe_zero]
      nlinarith
    by_cases h₂ : 2 * z ≤ j
    · simp only [send, driver, h₁, h₂, dite_true, ite_true, ite_false, Icc.coe_one]
      nlinarith
    · have hz : 0 < z := by linarith [not_le.mp h₁]
      simp only [send, driver, h₁, h₂, dite_false, ite_false]
      refine le_of_eq ?_
      field_simp
      ring

/-- The sensitivity of the value to the packet in the next slot, on the path `h`. -/
noncomputable def stake (e j : ℝ) (N : ℕ) (h : List Bool) : ℝ :=
  sensitivity (fun _ => driver e j) ξ (N - (h.length + 1)) h

/-- **The best plans.** For every reward and every number of slots, the actions `jam` and `send` for
the current sensitivity are a saddle point, and the backward equation gives the value. -/
theorem isSaddlePoint (he : 0 < e) (hj : 0 < j) (N : ℕ) :
    ((game e j ξ).toZeroSumGame N).IsSaddlePoint (fun h => jam he j (stake ξ e j N h))
      fun h => send hj e (stake ξ e j N h) :=
  TreeGame.isSaddlePoint_of_solvesBackward (solvesBackward_backwardValue (fun _ => driver e j) ξ)
    (fun h _ => (isSaddlePoint_staticGame ξ he hj h _).1)
    fun h _ => (isSaddlePoint_staticGame ξ he hj h _).2

/-- The value of the game. -/
theorem expectedCost_eq (he : 0 < e) (hj : 0 < j) (N : ℕ) :
    (game e j ξ).expectedCost N (fun h => jam he j (stake ξ e j N h))
      (fun h => send hj e (stake ξ e j N h)) =
        backwardValue (fun _ => driver e j) ξ N [] :=
  TreeGame.expectedCost_eq_of_solvesBackward (solvesBackward_backwardValue (fun _ => driver e j) ξ)
    fun h _ => (isSaddlePoint_staticGame ξ he hj h _).2

/-- A larger reward gives the transmitter a larger value. This is the comparison theorem. -/
theorem value_mono (he : 0 < e) (hj : 0 < j) {ξ ξ' : List Bool → ℝ} (h : ∀ k, ξ k ≤ ξ' k) (N : ℕ) :
    backwardValue (fun _ => driver e j) ξ N [] ≤ backwardValue (fun _ => driver e j) ξ' N [] :=
  TreeGame.IsDriver.backwardValue_mono (G := game e j ξ) (G' := game e j ξ')
    (fun h z => ⟨_, _, isSaddlePoint_staticGame ξ he hj h z⟩) (fun _ _ => le_rfl) h N []

/-- The file is worth `v` if at least `K` packets arrive. -/
def file (v : ℝ) (K : ℕ) (h : List Bool) : ℝ := if K ≤ h.count true then v else 0

/-- After `K` packets, the file is safe: the value is `v`, and no one uses energy any more. -/
theorem stake_eq_zero (he : 0 < e) (v : ℝ) {K : ℕ} {h : List Bool} (hK : K ≤ h.count true) (N : ℕ) :
    stake (file v K) e j N h = 0 := by
  have key (n : ℕ) : ∀ h : List Bool, K ≤ h.count true →
      backwardValue (fun _ => driver e j) (file v K) n h = v := by
    induction n with
    | zero => exact fun h hK => ite_eq_left hK
    | succ n ih =>
      intro h hK
      rw [backwardValue, ih _ (hK.trans (by simp)), ih _ (hK.trans (by simp))]
      simp [driver, he.le]
  rw [stake, sensitivity, key _ _ (hK.trans (by simp)), key _ _ (hK.trans (by simp)), sub_self,
    zero_div]

/-- **One packet in two slots.** The file is worth `4` and needs one packet, and both prices are
`1`. In the first slot, the transmitter sends with probability `4 / 13` and the jammer blocks with
probability `9 / 13`. If no packet arrived, the jammer blocks more often in the last slot, with
probability `3 / 4`, and the transmitter sends with probability `1 / 4`. The value is `75 / 52`. -/
theorem two_slots :
    (send one_pos 1 (stake (file 4 1) 1 1 2 []) : ℝ) = 4 / 13 ∧
      (send one_pos 1 (stake (file 4 1) 1 1 2 [false]) : ℝ) = 1 / 4 ∧
        backwardValue (fun _ => driver 1 1) (file 4 1) 2 [] = 75 / 52 := by
  have h₁ : stake (file 4 1) 1 1 2 [] = 13 / 8 := by
    norm_num [stake, sensitivity, backwardValue, file, driver]
  have h₂ : stake (file 4 1) 1 1 2 [false] = 2 := by
    norm_num [stake, sensitivity, backwardValue, file, driver]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [h₁, send]
  · norm_num [h₂, send]
  · norm_num [backwardValue, file, driver]

end

end GameTheoryLib.Examples.PacketJammer
