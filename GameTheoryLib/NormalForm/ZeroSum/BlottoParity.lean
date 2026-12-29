module

public import GameTheoryLib.NormalForm.ZeroSum.Blotto

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Colonel Blotto games with different budgets

If the number of battlefields does not divide the budget, then no strategy is uniform on
`0, …, 2 m`. Hart uses two other uniform laws: one on the even numbers `0, 2, …, 2 m`, and one on
the odd numbers `1, 3, …, 2 m + 1`. A strategy that mixes these two laws on each battlefield has a
bound that is linear in the budget of the other player.

This gives explicit optimal strategies for all equal budgets. It also gives the value for different
budgets if both have the same number `m` of full rounds: `K m < N, M < K (m + 1)` for `K`
battlefields.
-/

namespace GameTheoryLib.ZeroSumGame.Blotto

@[expose] public section

open Convexity MathlibExtras

variable {ι : Type*} [Fintype ι]

/-- A draw from the even numbers `0, 2, …, 2 m` loses at most `(y - m) / (m + 1)` against `y`. -/
theorem sum_battleLoss_even_le (m y : ℕ) :
    ∑ t ∈ Finset.range (m + 1), battleLoss (2 * t) y ≤ (y : ℝ) - m := by
  induction m generalizing y with
  | zero =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [battleLoss]
    · have : (1 : ℝ) ≤ y := by exact_mod_cast hy
      simpa [battleLoss, hy]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    rcases Nat.lt_or_ge y 2 with hy | hy
    · have h (t : ℕ) : battleLoss (2 * (t + 1)) y = -1 := by
        simp [battleLoss, show ¬ 2 * (t + 1) < y by omega, show y < 2 * (t + 1) by omega]
      simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : battleLoss (2 * 0) y ≤ y := by
        interval_cases y <;> simp [battleLoss]
      push_cast
      linarith
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hy
      have h (t : ℕ) : battleLoss (2 * (t + 1)) (z + 2) = battleLoss (2 * t) z := by
        simp [battleLoss, mul_add]
      simp only [h]
      have := ih z
      have h₀ : battleLoss (2 * 0) (z + 2) = 1 := by simp [battleLoss]
      rw [h₀]
      push_cast
      linarith

/-- A draw from the odd numbers `1, 3, …, 2 m + 1` loses at most `(y - (m + 1)) / (m + 1)`
against `y`. -/
theorem sum_battleLoss_odd_le (m y : ℕ) :
    ∑ t ∈ Finset.range (m + 1), battleLoss (2 * t + 1) y ≤ (y : ℝ) - (m + 1) := by
  cases y with
  | zero => simp [battleLoss]
  | succ y =>
    have h (t : ℕ) : battleLoss (2 * t + 1) (y + 1) = battleLoss (2 * t) y := by simp [battleLoss]
    simp only [h]
    have := sum_battleLoss_even_le m y
    push_cast
    linarith

/-- On battlefield `i`, the number of soldiers is uniform on `1, 3, …, 2 m + 1` with probability
`w i`, and uniform on `0, 2, …, 2 m` otherwise. -/
def HasParityMarginals {N : ℕ} (p : MixedStrategy (Allocation ι N)) (m : ℕ) (w : ι → ℝ) : Prop :=
  ∀ i, w i ∈ Set.Icc 0 1 ∧ ∀ g : ℕ → ℝ, (p.iConvexComb fun x => g (x.1 i)) =
    ((1 - w i) * ∑ t ∈ Finset.range (m + 1), g (2 * t) +
      w i * ∑ t ∈ Finset.range (m + 1), g (2 * t + 1)) / (m + 1)

variable {N M m : ℕ} {w : ι → ℝ}

private theorem sum_even (m : ℕ) : ∑ t ∈ Finset.range (m + 1), ((2 * t : ℕ) : ℝ) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_odd (m : ℕ) :
    ∑ t ∈ Finset.range (m + 1), ((2 * t + 1 : ℕ) : ℝ) = (m + 1) * (m + 1) := by
  have h := sum_even m
  push_cast at h ⊢
  rw [Finset.sum_add_distrib, h]
  simp
  ring

/-- The weights of the odd numbers are fixed by the budget. -/
theorem HasParityMarginals.sum_eq {p : MixedStrategy (Allocation ι N)}
    (hp : HasParityMarginals p m w) : ∑ i, (m + w i) = (N : ℝ) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hmean (i : ι) : (p.iConvexComb fun x => (x.1 i : ℝ)) = m + w i := by
    rw [(hp i).2 fun t => (t : ℝ), sum_even, sum_odd]
    field_simp
    ring
  have htotal : (p.iConvexComb fun x => ∑ i, (x.1 i : ℝ)) = N := by
    rw [← iConvexComb_const p (N : ℝ)]
    exact iConvexComb_congr fun x _ => by exact_mod_cast x.2
  rw [iConvexComb_finsetSum, Finset.sum_congr rfl fun i _ => hmean i] at htotal
  exact htotal

/-- A strategy with such marginals secures a bound that only depends on the two budgets.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), inequalities
(2) and (3). -/
theorem HasParityMarginals.expectedCost_le {p : MixedStrategy (Allocation ι N)}
    (hp : HasParityMarginals p m w) (q : MixedStrategy (Allocation ι M)) :
    (game (fun _ => 1) N M).expectedCost p q ≤ ((M : ℝ) - N) / (m + 1) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [expectedCost_eq_iConvexComb_right, ← iConvexComb_const q (((M : ℝ) - N) / (m + 1))]
  refine iConvexComb_mono fun y _ => ?_
  simp only [game, one_mul]
  rw [iConvexComb_finsetSum, Finset.sum_congr rfl fun i _ => (hp i).2 fun t => battleLoss t (y.1 i),
    ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hm.le
  have hy : ∑ i, (y.1 i : ℝ) = M := by exact_mod_cast y.2
  calc _ ≤ ∑ i, ((y.1 i : ℝ) - (m + w i)) := Finset.sum_le_sum fun i _ => by
        have h₁ := mul_le_mul_of_nonneg_left (sum_battleLoss_even_le m (y.1 i))
          (sub_nonneg.mpr (hp i).1.2)
        have h₂ := mul_le_mul_of_nonneg_left (sum_battleLoss_odd_le m (y.1 i)) (hp i).1.1
        linarith
    _ = _ := by rw [Finset.sum_sub_distrib, hy, hp.sum_eq]

/-- An exchange of the players changes the sign of the expected cost. -/
theorem expectedCost_swap (value : ι → ℝ) (p : MixedStrategy (Allocation ι N))
    (q : MixedStrategy (Allocation ι M)) :
    (game value N M).expectedCost p q = -(game value M N).expectedCost q p := by
  rw [expectedCost_eq_iConvexComb_right, expectedCost, ← neg_one_mul, ← iConvexComb_const_mul]
  refine iConvexComb_congr fun y _ => ?_
  rw [← iConvexComb_const_mul]
  refine iConvexComb_congr fun x _ => ?_
  simp only [game, neg_one_mul, ← Finset.sum_neg_distrib, ← mul_neg]
  exact Finset.sum_congr rfl fun i _ => by rw [battleLoss_swap]

/-- **Optimal strategies with different budgets.** Let both players mix even and odd numbers with
the same `m`. Then the strategies are a saddle point.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), Proposition 8. -/
theorem HasParityMarginals.isSaddlePoint {w' : ι → ℝ} {p : MixedStrategy (Allocation ι N)}
    {q : MixedStrategy (Allocation ι M)} (hp : HasParityMarginals p m w)
    (hq : HasParityMarginals q m w') :
    (game (fun _ => 1) N M).mixedExtension.IsSaddlePoint p q := by
  intro p' q'
  have h := hq.expectedCost_le p'
  rw [expectedCost_swap, neg_le, ← neg_div, neg_sub] at h
  exact (hp.expectedCost_le q').trans h

/-- The expected loss of the first player at this saddle point is `(M - N) / (m + 1)`. -/
theorem HasParityMarginals.expectedCost_eq {w' : ι → ℝ} {p : MixedStrategy (Allocation ι N)}
    {q : MixedStrategy (Allocation ι M)} (hp : HasParityMarginals p m w)
    (hq : HasParityMarginals q m w') :
    (game (fun _ => 1) N M).expectedCost p q = ((M : ℝ) - N) / (m + 1) := by
  refine le_antisymm (hp.expectedCost_le q) ?_
  have h := hq.expectedCost_le p
  rwa [expectedCost_swap, neg_le, ← neg_div, neg_sub] at h

section Construction

/-- A column of numbers of soldiers, where `z` is drawn uniformly. It is even or odd as in
`HasParityMarginals`. -/
private def IsColumn (m : ℕ) (w : ℝ) (c : Fin 2 × Fin (m + 1) → ℕ) : Prop :=
  w ∈ Set.Icc 0 1 ∧ ∀ g : ℕ → ℝ, ∑ z, g (c z) =
    2 * ((1 - w) * ∑ t ∈ Finset.range (m + 1), g (2 * t) +
      w * ∑ t ∈ Finset.range (m + 1), g (2 * t + 1))

private theorem isColumn_even (e : Equiv.Perm (Fin (m + 1))) :
    IsColumn m 0 fun z => 2 * (e z.2).val := by
  refine ⟨by simp, fun g => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Equiv.sum_comp e fun t => g (2 * (t : ℕ)),
    Fin.sum_univ_eq_sum_range fun t => g (2 * t)]
  simp

private theorem isColumn_odd (e : Equiv.Perm (Fin (m + 1))) :
    IsColumn m 1 fun z => 2 * (e z.2).val + 1 := by
  refine ⟨by simp, fun g => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Equiv.sum_comp e fun t => g (2 * (t : ℕ) + 1),
    Fin.sum_univ_eq_sum_range fun t => g (2 * t + 1)]
  simp

private theorem isColumn_add {j : ℕ} (hj : j ≤ 1) (e : Equiv.Perm (Fin (m + 1))) :
    ∃ w, IsColumn m w fun z => 2 * (e z.2).val + j := by
  interval_cases j
  · exact ⟨0, isColumn_even e⟩
  · exact ⟨1, isColumn_odd e⟩

-- All numbers from `0` to `2 m + 1`, once each.
private theorem isColumn_half (e : Equiv.Perm (Fin 2)) :
    IsColumn m (1 / 2) fun z => (z.2 : ℕ) + (m + 1) * (e z.1).val := by
  refine ⟨by norm_num, fun g => ?_⟩
  have h : ∀ n, ∑ t ∈ Finset.range (2 * n), g t =
      ∑ t ∈ Finset.range n, g (2 * t) + ∑ t ∈ Finset.range n, g (2 * t + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ _ n, Finset.sum_range_succ _ n]
      ring
  rw [Fintype.sum_prod_type, Equiv.sum_comp e fun b : Fin 2 =>
    ∑ t : Fin (m + 1), g ((t : ℕ) + (m + 1) * (b : ℕ)), Fin.sum_univ_two]
  simp only [Fin.val_zero, mul_zero, add_zero, Fin.val_one, mul_one]
  rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range fun t => g (t + (m + 1))]
  have h' := h (m + 1)
  rw [two_mul, Finset.sum_range_add] at h'
  simp only [add_comm _ (m + 1)]
  linarith

/-- A table with `K` columns whose rows all have the sum `s`. -/
private def IsTable (m K s : ℕ) : Prop :=
  ∃ c : Fin K → Fin 2 × Fin (m + 1) → ℕ,
    (∀ z, ∑ k, c k z = s) ∧ ∀ k, ∃ w, IsColumn m w (c k)

private theorem IsTable.add_two {K s j : ℕ} (h : IsTable m K s) (hj : j ≤ 2) :
    IsTable m (K + 2) (s + 2 * m + j) := by
  obtain ⟨c, hc, hw⟩ := h
  obtain ⟨j₁, j₂, h₁, h₂, rfl⟩ : ∃ j₁ j₂, j₁ ≤ 1 ∧ j₂ ≤ 1 ∧ j₁ + j₂ = j :=
    ⟨min j 1, j - 1, by omega, by omega, by omega⟩
  refine ⟨Fin.cons (fun z => 2 * (Equiv.refl _ z.2).val + j₁)
    (Fin.cons (fun z => 2 * (Fin.revPerm z.2).val + j₂) c), fun z => ?_, fun k => ?_⟩
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hc, Equiv.refl_apply, Fin.revPerm_apply, Fin.val_rev]
    have := z.2.2
    omega
  · cases k using Fin.cases with
    | zero => exact isColumn_add h₁ _
    | succ k =>
      cases k using Fin.cases with
      | zero => exact isColumn_add h₂ _
      | succ k => exact hw k

private theorem isTable_three {j : ℕ} (hj : j ≤ 1) : IsTable m 3 (3 * m + 1 + j) := by
  refine ⟨![fun z => 2 * (Fin.revPerm z.2).val + j,
    fun z => (z.2 : ℕ) + (m + 1) * (Equiv.refl _ z.1).val,
    fun z => (z.2 : ℕ) + (m + 1) * (Fin.revPerm z.1).val], fun z => ?_, fun k => ?_⟩
  · obtain ⟨b, t⟩ := z
    have := t.2
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.refl_apply,
      Fin.revPerm_apply, Fin.val_rev]
    fin_cases b <;> simp <;> omega
  · fin_cases k
    · exact isColumn_add hj _
    · exact ⟨_, isColumn_half _⟩
    · exact ⟨_, isColumn_half _⟩

private theorem isTable_even : ∀ k r, r ≤ 2 * k → IsTable m (2 * k) (2 * k * m + r)
  | 0, r, hr => ⟨fun k => k.elim0, fun _ => by simp at hr; simp [hr], fun k => k.elim0⟩
  | k + 1, r, hr => by
    have h := (isTable_even k (min r (2 * k)) (min_le_right _ _)).add_two
      (j := r - 2 * k) (by omega)
    rw [show 2 * (k + 1) * m = 2 * k * m + 2 * m by ring]
    convert h using 1
    omega

private theorem isTable_odd : ∀ k r, 1 ≤ r → r ≤ 2 * k + 2 →
    IsTable m (2 * k + 3) ((2 * k + 3) * m + r)
  | 0, r, h₁, h₂ => by
    convert isTable_three (m := m) (j := r - 1) (by omega) using 1
    omega
  | k + 1, r, h₁, h₂ => by
    have h := (isTable_odd k (min r (2 * k + 2)) (by omega) (min_le_right _ _)).add_two
      (j := r - (2 * k + 2)) (by omega)
    rw [show (2 * (k + 1) + 3) * m = (2 * k + 3) * m + 2 * m by ring]
    convert h using 1
    omega

private theorem isTable {K r : ℕ} (hr : 0 < r) (hK : r < K) : IsTable m K (K * m + r) := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' K
  · subst hk
    exact isTable_even k r hK.le
  · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    subst hk
    exact isTable_odd l r hr (by omega)

private theorem exists_of_table {K s : ℕ} (hK : Fintype.card ι = K) (hs : s = N)
    {c : Fin K → Fin 2 × Fin (m + 1) → ℕ} {w : Fin K → ℝ} (hc : ∀ z, ∑ k, c k z = s)
    (hw : ∀ k, IsColumn m (w k) (c k)) :
    ∃ p : MixedStrategy (Allocation ι N),
      HasParityMarginals p m fun i => w (Fintype.equivFinOfCardEq hK i) := by
  let e := Fintype.equivFinOfCardEq hK
  let x (z : Fin 2 × Fin (m + 1)) : Allocation ι N :=
    ⟨fun i => c (e i) z, by rw [e.sum_comp fun k => c k z, hc, hs]⟩
  refine ⟨StdSimplex.barycenter.map x, fun i => ⟨(hw (e i)).1, fun g => ?_⟩⟩
  rw [iConvexComb_map, iConvexComb_eq_univ_sum]
  simp only [StdSimplex.weights_barycenter_apply, ← Finset.mul_sum]
  have h := (hw (e i)).2 g
  simp only [x]
  rw [h, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  field_simp
  ring

/-- **Existence for budgets between two multiples.** Let `K` be the number of battlefields. If
`K m < N < K (m + 1)`, then some strategy mixes even and odd numbers with this `m`.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), Proposition 6 (iii).
For an odd number of battlefields, the proof uses the table in Fig. 4 there for all `m`. -/
theorem exists_hasParityMarginals (h₁ : Fintype.card ι * m < N)
    (h₂ : N < Fintype.card ι * (m + 1)) :
    ∃ (p : MixedStrategy (Allocation ι N)) (w : ι → ℝ), HasParityMarginals p m w := by
  rw [mul_add, mul_one] at h₂
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h₁
  obtain ⟨c, hc, hw⟩ := isTable (m := m) (r := r + 1) (K := Fintype.card ι) (by omega) (by omega)
  choose w hw using hw
  obtain ⟨p, hp⟩ := exists_of_table rfl rfl hc hw
  exact ⟨p, _, hp⟩

private def IsEvenTable (m K : ℕ) : Prop :=
  ∃ c : Fin K → Fin 2 × Fin (m + 1) → ℕ,
    (∀ z, ∑ k, c k z = K * m) ∧ ∀ k, ∃ e : Equiv.Perm (Fin (m + 1)), c k = fun z => 2 * (e z.2).val

private theorem IsEvenTable.add_two {K : ℕ} (h : IsEvenTable m K) : IsEvenTable m (K + 2) := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨Fin.cons (fun z => 2 * (Equiv.refl _ z.2).val)
    (Fin.cons (fun z => 2 * (Fin.revPerm z.2).val) c), fun z => ?_, fun k => ?_⟩
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hc, Equiv.refl_apply, Fin.revPerm_apply, Fin.val_rev]
    have := z.2.2
    rw [add_mul]
    omega
  · cases k using Fin.cases with
    | zero => exact ⟨_, rfl⟩
    | succ k =>
      cases k using Fin.cases with
      | zero => exact ⟨_, rfl⟩
      | succ k => exact he k

private theorem isEvenTable_two_mul : ∀ k, IsEvenTable m (2 * k)
  | 0 => ⟨fun k => k.elim0, fun _ => by simp, fun k => k.elim0⟩
  | k + 1 => (isEvenTable_two_mul k).add_two

private theorem isEvenTable {K : ℕ} (hK : 2 ≤ K) (h : Even (K * m)) : IsEvenTable m K := by
  rcases Nat.even_mul.mp h with ⟨k, rfl⟩ | ⟨n, rfl⟩
  · rw [← two_mul]
    exact isEvenTable_two_mul k
  · obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hK
    rw [← two_mul]
    obtain ⟨s, hs, hsum⟩ := balanced n L
    refine ⟨fun k z => 2 * (s k z.2).val, fun z => ?_, fun k =>
      ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hs k)), rfl⟩⟩
    rw [← Finset.mul_sum, hsum]
    ring

/-- **Only even numbers.** If the budget is even and gives `m` soldiers per battlefield, then some
strategy is uniform on `0, 2, …, 2 m` on each of two or more battlefields.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), Proposition 6 (ii). -/
theorem exists_hasParityMarginals_even (hι : 2 ≤ Fintype.card ι) (hN : Fintype.card ι * m = N)
    (h : Even N) : ∃ p : MixedStrategy (Allocation ι N), HasParityMarginals p m fun _ => 0 := by
  obtain ⟨c, hc, he⟩ := isEvenTable hι (hN ▸ h)
  exact exists_of_table rfl hN (w := fun _ => 0) hc fun k => by
    obtain ⟨e, he⟩ := he k
    exact he ▸ isColumn_even e

/-- **Only odd numbers.** If the budget gives `m + 1` soldiers per battlefield, and has the parity
of the number of battlefields, then some strategy is uniform on `1, 3, …, 2 m + 1` on each of two
or more battlefields.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), Proposition 6 (i). With
`HasParityMarginals.expectedCost_le`, this gives Proposition 9. -/
theorem exists_hasParityMarginals_odd (hι : 2 ≤ Fintype.card ι)
    (hN : Fintype.card ι * (m + 1) = N) (h : Even (N + Fintype.card ι)) :
    ∃ p : MixedStrategy (Allocation ι N), HasParityMarginals p m fun _ => 1 := by
  have h' : Even (Fintype.card ι * m) := by
    rw [← hN, mul_add, mul_one, add_assoc, Nat.even_add] at h
    exact h.mpr ⟨_, rfl⟩
  obtain ⟨c, hc, he⟩ := isEvenTable hι h'
  refine exists_of_table rfl hN (w := fun _ => 1) (c := fun k z => c k z + 1) (fun z => ?_)
    fun k => ?_
  · rw [Finset.sum_add_distrib, hc]
    simp [mul_add]
  · obtain ⟨e, he⟩ := he k
    simp only [he]
    exact isColumn_odd e

/-- **A bound for the weaker player.** Let the budget be `K' m`, for `K'` battlefields out of `K`,
with `2 ≤ K' ≤ K`. Choose `K'` battlefields at random, and use even numbers there and nothing on the
others.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), Proposition 10. The
paper does not exclude `K' = 1`. In this case the bound is false, see the example
`SevenAgainstTwo`. -/
theorem exists_forall_expectedCost_le {K' : ℕ} (h₂ : 2 ≤ K') (hK : K' ≤ Fintype.card ι)
    (hN : K' * m = N) (h : Even N) (M : ℕ) :
    ∃ p : MixedStrategy (Allocation ι N), ∀ q : MixedStrategy (Allocation ι M),
      (game (fun _ => 1) N M).expectedCost p q ≤ (Fintype.card ι - K' : ℝ) +
        K' / Fintype.card ι * ((M - Fintype.card ι * m) / (m + 1)) := by
  obtain ⟨L, hL⟩ := Nat.exists_eq_add_of_le hK
  obtain ⟨c, hc, he⟩ := isEvenTable h₂ (hN ▸ h)
  let e := Fintype.equivFinOfCardEq hL
  have : NeZero (K' + L) := ⟨by omega⟩
  let c' : Fin (K' + L) → Fin 2 × Fin (m + 1) → ℕ := Fin.addCases c fun _ _ => 0
  have hc' (z : Fin 2 × Fin (m + 1)) : ∑ k, c' k z = N := by
    rw [Fin.sum_univ_add]
    simp [c', hc, hN]
  let x (z : Fin (K' + L) × Fin 2 × Fin (m + 1)) : Allocation ι N :=
    ⟨fun i => c' (e i + z.1) z.2, by
      rw [e.sum_comp fun k => c' (k + z.1) z.2]
      exact (Equiv.sum_comp (Equiv.addRight z.1) fun k => c' k z.2).trans (hc' _)⟩
  have hK₀ : (0 : ℝ) < (K' + L : ℕ) := by exact_mod_cast (show 0 < K' + L by omega)
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hmean (i : ι) (g : ℕ → ℝ) : ((StdSimplex.barycenter.map x :
      MixedStrategy (Allocation ι N)).iConvexComb fun x => g (x.1 i)) =
      (K' * ((∑ t ∈ Finset.range (m + 1), g (2 * t)) / (m + 1)) + L * g 0) / (K' + L : ℕ) := by
    rw [iConvexComb_map, iConvexComb_eq_univ_sum]
    simp only [StdSimplex.weights_barycenter_apply, ← Finset.mul_sum, x]
    have hshift : ∑ k, ∑ z, g (c' (e i + k) z) = ∑ k, ∑ z, g (c' k z) :=
      Equiv.sum_comp (Equiv.addLeft (e i)) fun k => ∑ z, g (c' k z)
    rw [Fintype.sum_prod_type, hshift, Fin.sum_univ_add]
    have h₁ (k : Fin K') : ∑ z, g (c' (Fin.castAdd L k) z) =
        2 * ∑ t ∈ Finset.range (m + 1), g (2 * t) := by
      obtain ⟨e', he'⟩ := he k
      simpa [c', he'] using (isColumn_even e').2 g
    have h₂ (k : Fin L) : ∑ z, g (c' (Fin.natAdd K' k) z) = 2 * (m + 1) * g 0 := by
      simp [c']
    simp only [h₁, h₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.card_prod]
    push_cast at hK₀ ⊢
    field_simp
  refine ⟨StdSimplex.barycenter.map x, fun q => ?_⟩
  rw [expectedCost_eq_iConvexComb_right]
  refine (iConvexComb_mono (g := fun _ => _) fun y _ => ?_).trans_eq (iConvexComb_const q _)
  simp only [game, one_mul]
  rw [iConvexComb_finsetSum, Finset.sum_congr rfl fun i _ => hmean i fun t => battleLoss t (y.1 i)]
  have hy : ∑ i, (y.1 i : ℝ) = M := by exact_mod_cast y.2
  calc _ ≤ ∑ i, (K' * (((y.1 i : ℝ) - m) / (m + 1)) + L * 1) / (K' + L : ℕ) := by
        refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (add_le_add ?_ ?_) hK₀.le
        · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (sum_battleLoss_even_le m (y.1 i)) hm.le) (Nat.cast_nonneg _)
        · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          unfold battleLoss
          split_ifs <;> norm_num
    _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          Finset.sum_sub_distrib, hy, hL]
        simp only [Finset.sum_const, Finset.card_univ, hL, nsmul_eq_mul]
        push_cast at hK₀ ⊢
        field_simp
        ring

end Construction

/-- **The value for different budgets.** If both budgets are strictly between `K m` and `K (m + 1)`
for `K` battlefields, then the game has a saddle point in mixed strategies, and the expected loss of
the first player is `(M - N) / (m + 1)`.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), Proposition 8. There the
payoff is divided by `K`. -/
theorem exists_isSaddlePoint_of_between (hN : Fintype.card ι * m < N)
    (hN' : N < Fintype.card ι * (m + 1)) (hM : Fintype.card ι * m < M)
    (hM' : M < Fintype.card ι * (m + 1)) :
    ∃ p q, (game (fun _ : ι => 1) N M).mixedExtension.IsSaddlePoint p q ∧
      (game (fun _ => 1) N M).expectedCost p q = ((M : ℝ) - N) / (m + 1) := by
  obtain ⟨p, w, hp⟩ := exists_hasParityMarginals hN hN'
  obtain ⟨q, w', hq⟩ := exists_hasParityMarginals hM hM'
  exact ⟨p, q, hp.isSaddlePoint hq, hp.expectedCost_eq hq⟩

/-- **Explicit optimal strategies for all equal budgets.** For two or more battlefields, some
strategy with uniform marginals, or with even and odd numbers, is optimal in both roles.

Reference: Hart, *Discrete Colonel Blotto and General Lotto games* (2008), Theorem 7. If the number
of battlefields divides the budget, then Hart uses only even or only odd numbers. -/
theorem exists_marginals_isSaddlePoint (hι : 2 ≤ Fintype.card ι) (N : ℕ) :
    ∃ p : MixedStrategy (Allocation ι N),
      (HasUniformMarginals p (N / Fintype.card ι) ∨
        ∃ w, HasParityMarginals p (N / Fintype.card ι) w) ∧
      (game (fun _ => 1) N N).mixedExtension.IsSaddlePoint p p := by
  have hd := Nat.div_add_mod N (Fintype.card ι)
  have hlt := Nat.mod_lt N (show 0 < Fintype.card ι by omega)
  rcases Nat.eq_zero_or_pos (N % Fintype.card ι) with h | h
  · obtain ⟨p, hp⟩ := exists_hasUniformMarginals (N / Fintype.card ι) hι (N := N) (by omega)
    exact ⟨p, .inl hp, hp.isSaddlePoint hp⟩
  · obtain ⟨p, w, hp⟩ := exists_hasParityMarginals (ι := ι) (m := N / Fintype.card ι) (N := N)
      (by omega) (by rw [mul_add]; omega)
    exact ⟨p, .inr ⟨w, hp⟩, hp.isSaddlePoint hp⟩

end

end GameTheoryLib.ZeroSumGame.Blotto
