module

public import GameTheoryLib.NormalForm.ZeroSum.Symmetric

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Colonel Blotto games

Two players divide their soldiers among several battlefields at the same time. On each battlefield,
the player with more soldiers wins. Attackers and defenders of a network face the same problem if
they divide effort among its parts.

A division is easy to beat if the other player knows it, so players have to randomize. A mixed
strategy is optimal if the number of soldiers on each battlefield is uniform on `0, …, 2 m`, where
`m` is the average number. Such strategies exist for two or more battlefields.
-/

namespace GameTheoryLib.ZeroSumGame.Blotto

@[expose] public section

open Convexity MathlibExtras

/-- A division of `N` soldiers among the battlefields in `ι`. -/
abbrev Allocation (ι : Type*) [Fintype ι] (N : ℕ) := {x : ι → ℕ // ∑ i, x i = N}

instance {ι : Type*} [Fintype ι] {N : ℕ} : Finite (Allocation ι N) :=
  Finite.of_injective (β := ι → Fin (N + 1)) (fun x i => ⟨x.1 i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := x.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      x.2)⟩) fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

/-- The loss of a player with `x` soldiers on a battlefield against `y` soldiers: one for a defeat,
minus one for a victory, and zero for a tie. -/
noncomputable def battleLoss (x y : ℕ) : ℝ := if x < y then 1 else if y < x then -1 else 0

/-- The Colonel Blotto game with budgets `N` and `M`. The first player pays the value of each
battlefield that they lose, and receives the value of each battlefield that they win.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), §2.1. There the payoff
is divided by the number of battlefields, and all of them have the value one. -/
noncomputable def game {ι : Type*} [Fintype ι] (value : ι → ℝ) (N M : ℕ) :
    ZeroSumGame (Allocation ι N) (Allocation ι M) ℝ where
  cost x y := ∑ i, value i * battleLoss (x.1 i) (y.1 i)

/-- An exchange of the two players changes the sign of the loss. -/
theorem battleLoss_swap (x y : ℕ) : battleLoss x y = -battleLoss y x := by
  rcases lt_trichotomy x y with h | h | h
  · simp [battleLoss, h, h.not_gt]
  · simp [battleLoss, h]
  · simp [battleLoss, h, h.not_gt]

variable {ι : Type*} [Fintype ι]

/-- With equal budgets, the game is symmetric. -/
theorem isSymmetric (value : ι → ℝ) (N : ℕ) : (game value N N).IsSymmetric := by
  intro x y
  simp only [game, ← Finset.sum_neg_distrib, ← mul_neg]
  exact Finset.sum_congr rfl fun i _ => by rw [battleLoss_swap]

/-- With equal budgets, some mixed strategy secures an expected cost of zero in both roles, for all
values of the battlefields. -/
theorem exists_mixed_saddlePoint [Nonempty ι] (value : ι → ℝ) (N : ℕ) :
    ∃ p, (game value N N).mixedExtension.IsSaddlePoint p p ∧
      (game value N N).expectedCost p p = 0 := by
  classical
  have : Nonempty (Allocation ι N) := ⟨⟨Pi.single (Classical.arbitrary ι) N, by simp⟩⟩
  exact (isSymmetric value N).exists_mixed_saddlePoint

private theorem sum_battleLoss_of_le {n y : ℕ} (h : n ≤ y) :
    ∑ t ∈ Finset.range n, battleLoss t y = n := by
  rw [Finset.sum_congr rfl fun t ht => show battleLoss t y = 1 by
    simp [battleLoss, (Finset.mem_range.mp ht).trans_le h]]
  simp

private theorem sum_battleLoss_of_lt {n y : ℕ} (h : y < n) :
    ∑ t ∈ Finset.range n, battleLoss t y = 2 * y + 1 - n := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, sum_battleLoss_of_le le_rfl]
    simp [battleLoss]
    ring
  | succ n hn ih =>
    have hn : y < n := hn
    rw [Finset.sum_range_succ, ih]
    simp [battleLoss, hn, hn.not_gt]
    ring

/-- The number of soldiers on each battlefield is uniform on `0, …, 2 m`. -/
def HasUniformMarginals {N : ℕ} (p : MixedStrategy (Allocation ι N)) (m : ℕ) : Prop :=
  ∀ (i : ι) (g : ℕ → ℝ), (p.iConvexComb fun x => g (x.1 i)) =
    (∑ t ∈ Finset.range (2 * m + 1), g t) / (2 * m + 1)

/-- A strategy with uniform marginals secures a bound that only depends on the budget of the other
player. If their average number of soldiers is at most `m`, then the bound is at most zero.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), inequalities
(2) and (3). -/
theorem HasUniformMarginals.expectedCost_le {N M m : ℕ} {p : MixedStrategy (Allocation ι N)}
    (hp : HasUniformMarginals p m) (q : MixedStrategy (Allocation ι M)) :
    (game (fun _ => 1) N M).expectedCost p q ≤
      2 * (M - Fintype.card ι * m) / (2 * m + 1) := by
  have hm : (0 : ℝ) < 2 * m + 1 := by positivity
  have hbound (y : ℕ) : ∑ t ∈ Finset.range (2 * m + 1), battleLoss t y ≤ 2 * (y - m : ℝ) := by
    rcases lt_or_ge y (2 * m + 1) with h | h
    · rw [sum_battleLoss_of_lt h]
      push_cast
      linarith
    · rw [sum_battleLoss_of_le h]
      have : ((2 * m + 1 : ℕ) : ℝ) ≤ y := Nat.cast_le.mpr h
      push_cast at this ⊢
      linarith
  rw [expectedCost_eq_iConvexComb_right, ← iConvexComb_const q
    (2 * (M - Fintype.card ι * m) / (2 * m + 1) : ℝ)]
  refine iConvexComb_mono fun y _ => ?_
  simp only [game, one_mul]
  rw [iConvexComb_finsetSum]
  rw [Finset.sum_congr rfl fun i _ => hp i fun t => battleLoss t (y.1 i), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ((Finset.sum_le_sum fun i _ => hbound (y.1 i)).trans_eq ?_)
    hm.le
  have hy : ∑ i, (y.1 i : ℝ) = M := by exact_mod_cast y.2
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hy]
  simp

private theorem sum_range_cast (m : ℕ) :
    ∑ t ∈ Finset.range (2 * m + 1), (t : ℝ) = m * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Uniform marginals are only possible with `m` soldiers per battlefield on average. -/
theorem HasUniformMarginals.card_mul_eq {N m : ℕ} {p : MixedStrategy (Allocation ι N)}
    (hp : HasUniformMarginals p m) : Fintype.card ι * m = N := by
  have hmean (i : ι) : (p.iConvexComb fun x => (x.1 i : ℝ)) = m := by
    rw [hp i fun t => (t : ℝ), sum_range_cast, mul_div_cancel_right₀ _ (by positivity)]
  have htotal : (p.iConvexComb fun x => ∑ i, (x.1 i : ℝ)) = N := by
    rw [← iConvexComb_const p (N : ℝ)]
    exact iConvexComb_congr fun x _ => by exact_mod_cast x.2
  rw [iConvexComb_finsetSum, Finset.sum_congr rfl fun i _ => hmean i] at htotal
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal
  exact_mod_cast htotal

/-- **Optimal strategies.** With equal budgets, all strategies with uniform marginals are optimal,
and the value is zero. The budget is then `m` soldiers per battlefield, by `card_mul_eq`.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), §4 and
Theorem 2 (i). -/
theorem HasUniformMarginals.isSaddlePoint {N m : ℕ}
    {p q : MixedStrategy (Allocation ι N)} (hp : HasUniformMarginals p m)
    (hq : HasUniformMarginals q m) :
    (game (fun _ => 1) N N).mixedExtension.IsSaddlePoint p q := by
  have h {p : MixedStrategy (Allocation ι N)} (hp : HasUniformMarginals p m)
      (q : MixedStrategy (Allocation ι N)) :
      (game (fun _ => 1) N N).mixedExtension.cost p q ≤ 0 := by
    simpa [← hp.card_mul_eq] using hp.expectedCost_le q
  exact (isSymmetric _ _).mixedExtension.isSaddlePoint (h hp) (h hq)

section Construction

variable (m : ℕ)

/-- Rows of permutations of `0, …, 2 m` whose columns all have the same sum. -/
def Balanced (K : ℕ) : Prop :=
  ∃ s : Fin K → Fin (2 * m + 1) → Fin (2 * m + 1), (∀ k, Function.Injective (s k)) ∧
    ∀ t, ∑ k, (s k t : ℕ) = K * m

private theorem Balanced.add_two {m K : ℕ} (h : Balanced m K) : Balanced m (K + 2) := by
  obtain ⟨s, hs, hsum⟩ := h
  refine ⟨Fin.cons id (Fin.cons Fin.rev s), fun k => ?_, fun t => ?_⟩
  · cases k using Fin.cases with
    | zero => exact Function.injective_id
    | succ k =>
      cases k using Fin.cases with
      | zero => exact Fin.rev_injective
      | succ k => exact hs k
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hsum, id, Fin.val_rev]
    have := t.2
    rw [add_mul]
    omega

private theorem balanced_three : Balanced m 3 := by
  let b (t : ℕ) : ℕ := if t % 2 = 0 then m - t / 2 else 2 * m - t / 2
  let c (t : ℕ) : ℕ := if t % 2 = 0 then 2 * m - t / 2 else m - 1 - t / 2
  refine ⟨![id, fun t => ⟨b t, by dsimp only [b]; split_ifs <;> omega⟩,
    fun t => ⟨c t, by dsimp only [c]; split_ifs <;> omega⟩], fun k => ?_, fun t => ?_⟩
  · fin_cases k
    · exact Function.injective_id
    · intro t t' h
      have h := congrArg Fin.val h
      have := t.2
      have := t'.2
      simp [b] at h
      ext
      split_ifs at h <;> omega
    · intro t t' h
      have h := congrArg Fin.val h
      have := t.2
      have := t'.2
      simp [c] at h
      ext
      split_ifs at h <;> omega
  · have := t.2
    rw [Fin.sum_univ_three]
    simp [b, c]
    split_ifs <;> omega

/-- Balanced rows exist for two or more battlefields. -/
theorem balanced : ∀ K, Balanced m (K + 2)
  | 0 => Balanced.add_two ⟨Fin.elim0, fun k => k.elim0, fun _ => by simp⟩
  | 1 => balanced_three m
  | K + 2 => (balanced K).add_two

/-- **Existence of optimal strategies.** With `m` soldiers per battlefield and at least two
battlefields, some strategy has uniform marginals. It draws one of `2 m + 1` divisions.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008). Proposition 6 has other
strategies, which only use even numbers or only odd numbers of soldiers. -/
theorem exists_hasUniformMarginals {N : ℕ} (hι : 2 ≤ Fintype.card ι)
    (hN : Fintype.card ι * m = N) :
    ∃ p : MixedStrategy (Allocation ι N), HasUniformMarginals p m := by
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le' hι
  obtain ⟨s, hs, hsum⟩ := balanced m K
  let e : ι ≃ Fin (K + 2) := Fintype.equivFinOfCardEq hK
  let x (t : Fin (2 * m + 1)) : Allocation ι N :=
    ⟨fun i => s (e i) t, by rw [e.sum_comp fun k => (s k t : ℕ), hsum, ← hK, hN]⟩
  refine ⟨StdSimplex.barycenter.map x, fun i g => ?_⟩
  rw [iConvexComb_map, iConvexComb_eq_univ_sum]
  simp only [StdSimplex.weights_barycenter_apply, ← Finset.mul_sum]
  rw [(Finite.injective_iff_bijective.mp (hs (e i))).sum_comp fun t => g t,
    Fin.sum_univ_eq_sum_range g, Fintype.card_fin, div_eq_inv_mul]
  push_cast
  rfl

end Construction

/-- **A pure strategy can be beaten.** With three or more battlefields and more soldiers than
battlefields, the game with equal budgets has no saddle point in pure strategies: move two soldiers
from a battlefield to two others. -/
theorem not_exists_isSaddlePoint {N : ℕ} (hι : 3 ≤ Fintype.card ι) (hN : Fintype.card ι < N) :
    ¬ ∃ x y, (game (fun _ : ι => 1) N N).IsSaddlePoint x y := by
  classical
  rintro ⟨x, y, h⟩
  have hx := ((isSymmetric _ _).secures_zero h).1
  obtain ⟨i, hi⟩ : ∃ i, 2 ≤ x.1 i := by
    by_contra! hlt
    have : ∑ i, x.1 i ≤ ∑ _ : ι, 1 := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (hlt i)
    rw [x.2, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at this
    exact absurd this (not_le.mpr hN)
  obtain ⟨j, hj, k, hk, hjk⟩ : ∃ j ∈ Finset.univ.erase i, ∃ k ∈ Finset.univ.erase i, j ≠ k := by
    refine Finset.one_lt_card.mp ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  replace hj := Finset.ne_of_mem_erase hj
  replace hk := Finset.ne_of_mem_erase hk
  have hsub : ({i, j, k} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  let y' (l : ι) : ℕ := if l = i then x.1 i - 2 else if l = j ∨ l = k then x.1 l + 1 else x.1 l
  have hout (l : ι) (hl : l ∉ ({i, j, k} : Finset ι)) : y' l = x.1 l := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [y', hl.1, hl.2.1, hl.2.2]
  have hsum3 {M : Type} [AddCommMonoid M] (f : ι → M) :
      ∑ l ∈ ({i, j, k} : Finset ι), f l = f i + (f j + f k) := by
    rw [Finset.sum_insert (by simp [hj.symm, hk.symm]), Finset.sum_pair hjk]
  have hyi : y' i = x.1 i - 2 := by simp [y']
  have hyj : y' j = x.1 j + 1 := by simp [y', hj]
  have hyk : y' k = x.1 k + 1 := by simp [y', hk]
  have hy' : ∑ l, y' l = N := by
    have hxN := x.2
    rw [← Finset.sum_sdiff hsub, hsum3] at hxN
    have hrest : ∑ l ∈ Finset.univ \ {i, j, k}, y' l = ∑ l ∈ Finset.univ \ {i, j, k}, x.1 l :=
      Finset.sum_congr rfl fun l hl => hout l (Finset.mem_sdiff.mp hl).2
    rw [← Finset.sum_sdiff hsub, hsum3, hyi, hyj, hyk, hrest]
    omega
  have hcost := hx ⟨y', hy'⟩
  simp only [game, one_mul] at hcost
  rw [← Finset.sum_sdiff hsub, hsum3, hyi, hyj, hyk, Finset.sum_eq_zero fun l hl => by
    rw [hout l (Finset.mem_sdiff.mp hl).2]; simp [battleLoss]] at hcost
  have h₁ : battleLoss (x.1 i) (x.1 i - 2) = -1 := by
    have h₂ : x.1 i - 2 < x.1 i := by omega
    simp [battleLoss, h₂, h₂.not_gt]
  have h₂ (n : ℕ) : battleLoss n (n + 1) = 1 := by simp [battleLoss]
  rw [h₁, h₂, h₂] at hcost
  linarith

end

end GameTheoryLib.ZeroSumGame.Blotto
