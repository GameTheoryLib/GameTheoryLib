module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lexicographic comparison of sorted values

Write the values of a function on a finite set in decreasing order, and compare two such lists
lexicographically. This order first compares the largest values, then the second largest values, and
so on. It is not continuous. But the sum of the `k` largest values is a continuous convex function,
because it is the largest sum over `k` points. The order can be read off from these sums.
-/

namespace GameTheoryLib.MathlibExtras

public section

section Sums

variable {ι : Type*} {P Q : Finset ι} {f g : ι → ℝ}

private theorem sum_le_sum_of_card_eq (h : P.card = Q.card) (hfg : ∀ p ∈ P, ∀ q ∈ Q, f p ≤ g q) :
    ∑ p ∈ P, f p ≤ ∑ q ∈ Q, g q := by
  let e := Finset.equivOfCardEq h
  rw [← Finset.sum_coe_sort P, ← Finset.sum_coe_sort Q, ← e.sum_comp]
  exact Finset.sum_le_sum fun p _ => hfg p p.2 _ (e p).2

private theorem sum_lt_sum_of_card_eq (h : P.card = Q.card) (hfg : ∀ p ∈ P, ∀ q ∈ Q, f p < g q)
    (hP : P.Nonempty) : ∑ p ∈ P, f p < ∑ q ∈ Q, g q := by
  let e := Finset.equivOfCardEq h
  rw [← Finset.sum_coe_sort P, ← Finset.sum_coe_sort Q, ← e.sum_comp]
  have := hP.to_subtype
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => hfg p p.2 _ (e p).2

end Sums

variable {ι : Type*} [Fintype ι]

/-- The values of `e` in decreasing order, with repetitions. -/
@[expose]
noncomputable def sortedValues (e : ι → ℝ) : List ℝ := (Finset.univ.val.map e).sort (· ≥ ·)

/-- The order of the points does not matter. -/
theorem sortedValues_comp_equiv {κ : Type*} [Fintype κ] (e : ι → ℝ) (f : κ ≃ ι) :
    sortedValues (e ∘ f) = sortedValues e := by
  rw [sortedValues, sortedValues, ← Multiset.map_map, ← Finset.map_univ_equiv f]
  rfl

/-- The sum of the `k` largest values. -/
private noncomputable def topSum (k : ℕ) (e : ι → ℝ) : ℝ := ((sortedValues e).take k).sum

private theorem length_sortedValues (e : ι → ℝ) : (sortedValues e).length = Fintype.card ι := by
  rw [sortedValues, Multiset.length_sort, Multiset.card_map]
  rfl

private theorem isGreatest_topSum {k : ℕ} (hk : k ≤ Fintype.card ι) (e : ι → ℝ) :
    IsGreatest {r | ∃ A : Finset ι, A.card = k ∧ ∑ i ∈ A, e i = r} (topSum k e) := by
  classical
  -- List the points by decreasing value.
  let L := (Finset.univ : Finset ι).toList.mergeSort fun a b => decide (e b ≤ e a)
  have hperm : L.Perm Finset.univ.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hpair : L.Pairwise fun a b => e b ≤ e a := by
    refine (List.pairwise_mergeSort (le := fun a b => decide (e b ≤ e a)) ?_ ?_ _).imp (by simp)
    · intro a b c h₁ h₂
      simp only [decide_eq_true_eq] at *
      exact h₂.trans h₁
    · intro a b
      simpa using le_total (e b) (e a)
  have hL : L.map e = sortedValues e := by
    refine List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun a b _ _ h₁ h₂ => le_antisymm h₂ h₁)
      (List.pairwise_map.mpr hpair) (Multiset.pairwise_sort _ _) ?_
    rw [← Multiset.coe_eq_coe, sortedValues, Multiset.sort_eq, ← Multiset.map_coe,
      Multiset.coe_eq_coe.mpr hperm, Finset.coe_toList]
  let B : Finset ι := (L.take k).toFinset
  have hsub : (L.take k).Nodup := hnodup.sublist (List.take_sublist _ _)
  have hB : B.card = k := by
    rw [List.toFinset_card_of_nodup hsub, List.length_take, hperm.length_eq, Finset.length_toList]
    exact min_eq_left hk
  have hsum : ∑ i ∈ B, e i = topSum k e := by
    rw [List.sum_toFinset _ hsub, List.map_take, hL, topSum]
  refine ⟨⟨B, hB, hsum⟩, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  rw [← hsum, ← Finset.sum_inter_add_sum_sdiff A B, ← Finset.sum_inter_add_sum_sdiff B A,
    Finset.inter_comm B A]
  refine add_le_add le_rfl (sum_le_sum_of_card_eq
    (Finset.card_sdiff_comm (hA.trans hB.symm)) fun p hp q hq => ?_)
  have hp' : p ∈ L.drop k := by
    have : p ∈ L.take k ++ L.drop k := by
      rw [List.take_append_drop]
      exact hperm.mem_iff.mpr (by simp)
    refine (List.mem_append.mp this).resolve_left fun h => ?_
    exact (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr h)
  rw [← List.take_append_drop k L] at hpair
  exact (List.pairwise_append.mp hpair).2.2 q
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hq).1) p hp'

private theorem list_lt {l l' : List ℝ} (h : l.length = l'.length) {k : ℕ}
    (heq : ∀ j < k, (l.take j).sum = (l'.take j).sum) (hlt : (l.take k).sum < (l'.take k).sum) :
    l < l' := by
  induction l generalizing l' k with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp h.symm
    simp at hlt
  | cons a l ih =>
    obtain - | ⟨b, l'⟩ := l'
    · simp at h
    rcases k with - | k
    · simp at hlt
    rw [List.cons_lt_cons_iff]
    rcases k with - | k
    · left
      simpa using hlt
    · have hab : a = b := by simpa using heq 1 (by omega)
      subst hab
      refine .inr ⟨rfl, ih (by simpa using h) (k := k + 1) (fun j hj => ?_) (by simpa using hlt)⟩
      simpa using heq (j + 1) (by omega)

private theorem list_eq {l l' : List ℝ} (h : l.length = l'.length)
    (heq : ∀ j ≤ l.length, (l.take j).sum = (l'.take j).sum) : l = l' := by
  induction l generalizing l' with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons a l ih =>
    obtain - | ⟨b, l'⟩ := l'
    · simp at h
    have hab : a = b := by simpa using heq 1 (by simp)
    subst hab
    rw [ih (by simpa using h) fun j hj => by simpa using heq (j + 1) (by simpa using hj)]

private theorem sortedValues_lt {e f : ι → ℝ} {k : ℕ} (h : ∀ j < k, topSum j e ≤ topSum j f)
    (hk : topSum k e < topSum k f) : sortedValues e < sortedValues f := by
  classical
  have hex : ∃ j, topSum j e ≠ topSum j f := ⟨k, hk.ne⟩
  have hle : Nat.find hex ≤ k := Nat.find_min' hex hk.ne
  refine list_lt (by simp only [length_sortedValues]) (k := Nat.find hex)
    (fun j hj => not_not.mp (Nat.find_min hex hj)) ?_
  rcases hle.lt_or_eq with h' | h'
  · exact lt_of_le_of_ne (h _ h') (Nat.find_spec hex)
  · rw [h']
    exact hk

/-- Let `f` be at least `e` on a set `D`, and larger somewhere in `D`. If all values of `e` outside
`D` are smaller than all values of `f` in `D`, then the sorted values of `f` are larger. -/
theorem sortedValues_lt_of_forall {e f : ι → ℝ} {D : Finset ι} (h : ∀ i ∈ D, e i ≤ f i)
    (hlt : ∃ i ∈ D, e i < f i) (hD : ∀ i ∉ D, ∀ j ∈ D, e i < f j) :
    sortedValues e < sortedValues f := by
  classical
  have key (j : ℕ) (hj : j ≤ D.card) :
      topSum j e ≤ topSum j f ∧ (j = D.card → topSum j e < topSum j f) := by
    have hj' := hj.trans (Finset.card_le_univ D)
    obtain ⟨A, hA, hsum⟩ := (isGreatest_topSum hj' e).1
    -- Exchange the points outside `D` with points of `D`.
    have hcard : (A \ D).card ≤ (D \ A).card := by
      have h₁ := Finset.card_sdiff_add_card_inter A D
      have h₂ := Finset.card_sdiff_add_card_inter D A
      rw [Finset.inter_comm] at h₂
      omega
    obtain ⟨C, hC, hCA⟩ := Finset.exists_subset_card_eq hcard
    have hCD (i) (hi : i ∈ C) := Finset.mem_sdiff.mp (hC hi)
    have hdis : Disjoint (A ∩ D) C := Finset.disjoint_left.mpr fun i hi hi' =>
      (hCD i hi').2 (Finset.mem_inter.mp hi).1
    have hle : ∑ i ∈ (A ∩ D) ∪ C, f i ≤ topSum j f := by
      refine (isGreatest_topSum hj' f).2 ⟨_, ?_, rfl⟩
      rw [Finset.card_union_of_disjoint hdis, hCA, ← hA, add_comm,
        Finset.card_sdiff_add_card_inter]
    rw [Finset.sum_union hdis] at hle
    have h₁ : ∑ i ∈ A ∩ D, e i ≤ ∑ i ∈ A ∩ D, f i :=
      Finset.sum_le_sum fun i hi => h i (Finset.mem_inter.mp hi).2
    have h₂ (p) (hp : p ∈ A \ D) (q) (hq : q ∈ C) : e p < f q :=
      hD p (Finset.mem_sdiff.mp hp).2 q (hCD q hq).1
    have h₃ : ∑ i ∈ A \ D, e i ≤ ∑ i ∈ C, f i :=
      sum_le_sum_of_card_eq hCA.symm fun p hp q hq => (h₂ p hp q hq).le
    rw [← Finset.sum_inter_add_sum_sdiff A D] at hsum
    refine ⟨by linarith, fun hjD => ?_⟩
    rcases (A \ D).eq_empty_or_nonempty with hA' | hA'
    · have hAD : A = D := Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp hA')
        (hjD.symm.trans hA.symm).le
      have h₄ : ∑ i ∈ A ∩ D, e i < ∑ i ∈ A ∩ D, f i := by
        rw [hAD, Finset.inter_self]
        exact Finset.sum_lt_sum h hlt
      linarith
    · have := sum_lt_sum_of_card_eq hCA.symm h₂ hA'
      linarith
  exact sortedValues_lt (k := D.card) (fun j hj => (key j hj.le).1) ((key _ le_rfl).2 rfl)

/-- If two functions have the smallest sorted values on a convex set, then they are equal. Here it
is enough that the midpoint is not better. -/
theorem eq_of_sortedValues_le_midpoint {e f : ι → ℝ} (hef : sortedValues e = sortedValues f)
    (h : sortedValues e ≤ sortedValues fun i => (e i + f i) / 2) : e = f := by
  let m : ι → ℝ := fun i => (e i + f i) / 2
  have hle (j : ℕ) (hj : j ≤ Fintype.card ι) : topSum j m ≤ topSum j e := by
    obtain ⟨A, hA, hsum⟩ := (isGreatest_topSum hj m).1
    have h₁ := (isGreatest_topSum hj e).2 ⟨A, hA, rfl⟩
    have h₂ := (isGreatest_topSum hj f).2 ⟨A, hA, rfl⟩
    have h₃ : topSum j f = topSum j e := by rw [topSum, topSum, hef]
    rw [← hsum]
    simp only [m, ← Finset.sum_div, Finset.sum_add_distrib]
    linarith
  have hme : sortedValues m = sortedValues e := by
    refine list_eq (by simp only [length_sortedValues]) fun j hj => ?_
    rw [length_sortedValues] at hj
    by_contra hne
    exact h.not_gt (sortedValues_lt (fun i hi => hle i (hi.le.trans hj))
      (lt_of_le_of_ne (hle j hj) hne))
  -- Equal sorted values have equal sums of squares.
  have hsq (g : ι → ℝ) : ((sortedValues g).map (· ^ 2)).sum = ∑ i, g i ^ 2 := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, sortedValues, Multiset.sort_eq, Multiset.map_map]
    rfl
  have h₁ := hsq m
  have h₂ := hsq e
  have h₃ := hsq f
  rw [hme] at h₁
  rw [← hef] at h₃
  have h₄ : ∑ i, (e i - f i) ^ 2 = 0 := by
    have : ∑ i, (e i - f i) ^ 2 = 2 * ∑ i, e i ^ 2 + 2 * ∑ i, f i ^ 2 - 4 * ∑ i, m i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [m]; ring
    rw [this, ← h₁, ← h₂, ← h₃]
    ring
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (e i - f i)).mp h₄ i
    (Finset.mem_univ i)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

/-- On a nonempty compact set, a continuous family of functions has a member with the smallest
sorted values. -/
theorem exists_forall_sortedValues_le {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {F : X → ι → ℝ} (hF : ∀ i, ContinuousOn (F · i) K) :
    ∃ x ∈ K, ∀ y ∈ K, sortedValues (F x) ≤ sortedValues (F y) := by
  have hcont (k : ℕ) (hk : k ≤ Fintype.card ι) : ContinuousOn (fun x => topSum k (F x)) K := by
    have hP : ((Finset.univ : Finset ι).powersetCard k).Nonempty :=
      Finset.powersetCard_nonempty.mpr hk
    refine (ContinuousOn.finset_sup'_apply hP (f := fun A x => ∑ i ∈ A, F x i) fun A _ =>
      continuousOn_finsetSum _ fun i _ => hF i).congr fun x _ => ?_
    refine (isGreatest_topSum hk (F x)).unique ⟨?_, ?_⟩
    · obtain ⟨A, hA, h⟩ := Finset.exists_mem_eq_sup' hP fun A => ∑ i ∈ A, F x i
      exact ⟨A, (Finset.mem_powersetCard.mp hA).2, h.symm⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact Finset.le_sup' (fun A => ∑ i ∈ A, F x i)
        (Finset.mem_powersetCard.mpr ⟨A.subset_univ, hA⟩)
  -- Minimize the sums one after the other.
  have key (m : ℕ) (hm : m ≤ Fintype.card ι + 1) : ∃ K' ⊆ K, IsCompact K' ∧ K'.Nonempty ∧
      ∀ x ∈ K', ∀ y ∈ K, (y ∈ K' ∧ ∀ j < m, topSum j (F x) = topSum j (F y)) ∨
        sortedValues (F x) < sortedValues (F y) := by
    induction m with
    | zero => exact ⟨K, le_rfl, hK, hne, fun x _ y hy => .inl ⟨hy, by simp⟩⟩
    | succ m ih =>
      obtain ⟨K', hsub, hK', hne', h⟩ := ih (by omega)
      have hc := (hcont m (by omega)).mono hsub
      obtain ⟨z, hz, hmin⟩ := hK'.exists_isMinOn hne' hc
      refine ⟨{x ∈ K' | topSum m (F x) ≤ topSum m (F z)}, fun x hx => hsub hx.1, ?_,
        ⟨z, hz, le_rfl⟩, fun x hx y hy => ?_⟩
      · have := hc.preimage_isClosed_of_isClosed hK'.isClosed
          (isClosed_Iic (a := topSum m (F z)))
        exact hK'.of_isClosed_subset this fun x hx => hx.1
      · refine (h x hx.1 y hy).imp_left (fun h' => h') |>.elim (fun h' => ?_) .inr
        rcases le_or_gt (topSum m (F y)) (topSum m (F z)) with hle | hgt
        · refine .inl ⟨⟨h'.1, hle⟩, fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact h'.2 j hj
          · exact le_antisymm (hx.2.trans (hmin h'.1)) (hle.trans (hmin hx.1))
        · exact .inr (sortedValues_lt (fun j hj => (h'.2 j hj).le) (hx.2.trans_lt hgt))
  obtain ⟨K', hsub, -, ⟨x, hx⟩, h⟩ := key _ le_rfl
  refine ⟨x, hsub hx, fun y hy => (h x hx y hy).elim (fun h' => le_of_eq ?_) le_of_lt⟩
  refine list_eq (by simp only [length_sortedValues]) fun j hj => h'.2 j ?_
  rw [length_sortedValues] at hj
  omega

end

end GameTheoryLib.MathlibExtras
