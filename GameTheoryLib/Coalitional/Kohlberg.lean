module

public import GameTheoryLib.Coalitional.Balanced
public import GameTheoryLib.Coalitional.Nucleolus

import GameTheoryLib.MathlibExtras.LinearProgramming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kohlberg's theorem on the prenucleolus

A collection of coalitions is balanced if it carries positive balanced weights. An efficient payoff
vector is the prenucleolus if and only if the coalitions with the largest excesses form balanced
collections, for every threshold. So no comparison with other payoff vectors is needed.

As a consequence, null players receive nothing in the prenucleolus. If no player is worth more alone
than what they add to any coalition, then the prenucleolus is the nucleolus. Two players have
equally strong complaints against each other.
-/

namespace GameTheoryLib.CoalitionalGame

public section

open MathlibExtras

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A collection of coalitions is balanced if some balanced weights are positive exactly on it.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.24, for nonempty
coalitions. -/
@[expose]
def IsBalancedCollection (D : Finset (Finset N)) : Prop :=
  ∃ w : Finset N → ℝ, IsBalancedWeights w ∧ ∀ S, 0 < w S ↔ S ∈ D

/-- The weights of a balanced collection vanish outside it. -/
private theorem weight_eq_zero {D : Finset (Finset N)} {w : Finset N → ℝ} (hw : IsBalancedWeights w)
    (hD : ∀ S, 0 < w S ↔ S ∈ D) {S : Finset N} (hS : S ∉ D) : w S = 0 :=
  le_antisymm (not_lt.mp fun h => hS ((hD S).mp h)) (hw.nonneg S)

private noncomputable def sumOn (S : Finset N) : (N → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ S, LinearMap.proj i

omit [Fintype N] [DecidableEq N] in
private theorem sumOn_apply (S : Finset N) (y : N → ℝ) : sumOn S y = ∑ i ∈ S, y i := by
  simp [sumOn]

omit [Fintype N] in
private theorem sumOn_single (S : Finset N) (i : N) :
    sumOn S (Pi.single i 1) = if i ∈ S then 1 else 0 := by
  rw [sumOn_apply, Finset.sum_pi_single']

/-- A collection with a nonempty coalition is balanced if and only if no transfers between the
players help one of its coalitions without hurting another one.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.25. -/
theorem isBalancedCollection_iff {D : Finset (Finset N)} (hD : ∃ S ∈ D, S.Nonempty) :
    IsBalancedCollection D ↔ ∀ y : N → ℝ, ∑ i, y i = 0 → (∀ S ∈ D, 0 ≤ ∑ i ∈ S, y i) →
      ∀ S ∈ D, ∑ i ∈ S, y i = 0 := by
  constructor
  · rintro ⟨w, hw, hwD⟩ y hy hyD S hS
    have h₁ := hw.sum_mul_sum y
    rw [hy] at h₁
    have h₂ (T : Finset N) (_ : T ∈ Finset.univ) : 0 ≤ w T * ∑ i ∈ T, y i := by
      by_cases hT : T ∈ D
      · exact mul_nonneg (hw.nonneg T) (hyD T hT)
      · rw [weight_eq_zero hw hwD hT, zero_mul]
    have h₃ := (Finset.sum_eq_zero_iff_of_nonneg h₂).mp h₁ S (Finset.mem_univ S)
    exact (mul_eq_zero.mp h₃).resolve_left ((hwD S).mpr hS).ne'
  · intro h
    -- By Farkas' lemma, the sum of the inequalities is a combination of the constraints.
    let a : D ⊕ Bool → (N → ℝ) →ₗ[ℝ] ℝ :=
      Sum.elim (fun S => sumOn S.1) fun t => if t then sumOn Finset.univ else -sumOn Finset.univ
    obtain ⟨l, hl, he⟩ := (forall_nonneg_iff_exists_eq_sum_smul (a := a)
      (b := -∑ S : D, sumOn S.1)).mp fun y hy => by
        have h₁ := hy (.inr true)
        have h₂ := hy (.inr false)
        simp only [a, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false, LinearMap.neg_apply,
          sumOn_apply] at h₁ h₂
        have h₃ := h y (by linarith) fun S hS => by simpa [a, sumOn_apply] using hy (.inl ⟨S, hS⟩)
        rw [LinearMap.neg_apply, LinearMap.sum_apply, Finset.sum_eq_zero, neg_zero]
        exact fun S _ => (sumOn_apply _ _).trans (h₃ S S.2)
    let c : ℝ := l (.inr false) - l (.inr true)
    let u (S : Finset N) : ℝ := if hS : S ∈ D then 1 + l (.inl ⟨S, hS⟩) else 0
    have hu₀ (S : Finset N) : 0 ≤ u S := by
      simp only [u]
      split_ifs with hS
      · have := hl (.inl ⟨S, hS⟩)
        linarith
      · exact le_rfl
    have hu₁ (S : Finset N) (hS : S ∈ D) : 0 < u S := by
      simp only [u, dite_eq_left hS]
      have := hl (.inl ⟨S, hS⟩)
      linarith
    have hsum (i : N) : ∑ S with i ∈ S, u S = c := by
      have h₁ := LinearMap.congr_fun he (Pi.single i 1)
      simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Fintype.sum_bool, a,
        Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false, sumOn_single,
        Finset.mem_univ] at h₁
      have h₂ : ∑ S with i ∈ S, u S =
          ∑ S : D, (1 + l (.inl S)) * if i ∈ S.1 then (1 : ℝ) else 0 := by
        rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ D), ← Finset.sum_coe_sort D]
        · refine Finset.sum_congr rfl fun S _ => ?_
          simp [u]
        · intro S _ hS
          simp [u, hS]
      rw [h₂]
      simp only [add_mul, one_mul, Finset.sum_add_distrib, c]
      linarith
    obtain ⟨S₀, hS₀, i₀, hi₀⟩ := hD
    have hc : 0 < c := by
      rw [← hsum i₀]
      exact Finset.sum_pos' (fun S _ => hu₀ S) ⟨S₀, by simpa using hi₀, hu₁ S₀ hS₀⟩
    refine ⟨fun S => u S / c, ⟨fun S => div_nonneg (hu₀ S) hc.le, fun i => ?_⟩, fun S => ?_⟩
    · rw [← Finset.sum_div, hsum, div_self hc.ne']
    · refine ⟨fun h => ?_, fun hS => div_pos (hu₁ S hS) hc⟩
      by_contra hS
      simp [u, hS] at h

/-- The nonempty coalitions whose excess at `x` is at least `a`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.27. -/
@[expose]
noncomputable def excessLevel (G : CoalitionalGame N ℝ) (x : N → ℝ) (a : ℝ) : Finset (Finset N) :=
  {S | S.Nonempty ∧ a ≤ G.excess x S}

variable {G : CoalitionalGame N ℝ} {x : N → ℝ}

omit [DecidableEq N] in
theorem mem_excessLevel {a : ℝ} {S : Finset N} :
    S ∈ G.excessLevel x a ↔ S.Nonempty ∧ a ≤ G.excess x S := by simp [excessLevel]

omit [DecidableEq N] in
/-- If small transfers are possible, they do not help coalitions with large excesses without hurting
another one. Otherwise they would improve the nucleolus. -/
private theorem sum_eq_zero_of_mem_nucleolusOn {K : Set (N → ℝ)} (hx : x ∈ G.nucleolusOn K) {a : ℝ}
    {y : N → ℝ} (hy : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), x + ε • y ∈ K)
    (h : ∀ S, a ≤ G.excess x S → 0 ≤ ∑ i ∈ S, y i) {S : Finset N}
    (hS : a ≤ G.excess x S) : ∑ i ∈ S, y i = 0 := by
  classical
  by_contra hne
  have hpos := (h S hS).lt_of_ne' hne
  have hexc (ε : ℝ) (T : Finset N) :
      G.excess (x + ε • y) T = G.excess x T - ε * ∑ i ∈ T, y i := by
    simp only [excess, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  -- The other coalitions keep an excess below `a` if the transfer is small.
  have hsmall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ T, G.excess x T < a →
      G.excess (x + ε • y) T < a := by
    refine Filter.eventually_all.mpr fun T => ?_
    by_cases hT : G.excess x T < a
    · have hcont : Continuous fun ε : ℝ => G.excess (x + ε • y) T := by
        simp only [hexc]
        fun_prop
      have := (hcont.tendsto 0).eventually_lt_const (u := a) (by simpa using hT)
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun ε h _ => h
    · exact .of_forall fun ε h => absurd h hT
  obtain ⟨ε, ⟨hε, hmem⟩, hε₀⟩ := ((hsmall.and hy).and self_mem_nhdsWithin).exists
  refine (hx.2 _ hmem).not_gt (sortedValues_lt_of_forall (D := {T | a ≤ G.excess x T})
    (fun T hT => ?_) ⟨S, by simpa using hS, ?_⟩ fun T hT R hR => ?_)
  · rw [hexc]
    have := mul_nonneg (le_of_lt hε₀) (h T (by simpa using hT))
    linarith
  · rw [hexc]
    have := mul_pos hε₀ hpos
    linarith
  · exact (hε T (by simpa using hT)).trans_le (by simpa using hR)

omit [DecidableEq N] in
private theorem add_smul_mem_preimputations (hx : ∑ i, x i = G.worth Finset.univ) {y : N → ℝ}
    (hy : ∑ i, y i = 0) (ε : ℝ) : x + ε • y ∈ G.preimputations := by
  change ∑ i, (x i + ε * y i) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hy, mul_zero, add_zero, hx]

omit [DecidableEq N] in
private theorem sum_eq_zero_of_mem_prenucleolus (hx : x ∈ G.prenucleolus) {a : ℝ} {y : N → ℝ}
    (hy : ∑ i, y i = 0) (h : ∀ S, a ≤ G.excess x S → 0 ≤ ∑ i ∈ S, y i) {S : Finset N}
    (hS : a ≤ G.excess x S) : ∑ i ∈ S, y i = 0 :=
  sum_eq_zero_of_mem_nucleolusOn hx (.of_forall (add_smul_mem_preimputations hx.1 hy)) h hS

/-- **Kohlberg's theorem.** An efficient payoff vector is the prenucleolus if and only if, for every
threshold, the nonempty coalitions whose excess reaches it form a balanced collection or an empty
one.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.29. -/
theorem mem_prenucleolus_iff : x ∈ G.prenucleolus ↔ ∑ i, x i = G.worth Finset.univ ∧
    ∀ a, (G.excessLevel x a).Nonempty → IsBalancedCollection (G.excessLevel x a) := by
  constructor
  · refine fun hx => ⟨hx.1, fun a ⟨S₀, hS₀⟩ => ?_⟩
    refine (isBalancedCollection_iff ⟨S₀, hS₀, (mem_excessLevel.mp hS₀).1⟩).mpr
      fun y hy h S hS => ?_
    refine sum_eq_zero_of_mem_prenucleolus hx hy (fun T hT => ?_) (mem_excessLevel.mp hS).2
    rcases T.eq_empty_or_nonempty with rfl | hT'
    · simp
    · exact h T (mem_excessLevel.mpr ⟨hT', hT⟩)
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => ?_⟩
    by_cases heq : G.excess x = G.excess y
    · rw [heq]
    -- Look at the coalition of largest excess at `x` for which the excesses differ.
    obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
      ({S | G.excess x S ≠ G.excess y S} : Finset (Finset N)) (G.excess x)
      ((Function.ne_iff.mp heq).imp fun S hS => by simpa using hS)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hS
    set a := G.excess x S
    have hSa : S ∈ G.excessLevel x a := mem_excessLevel.mpr ⟨hSne, le_rfl⟩
    -- Balanced weights show that one of these excesses is larger at `y`.
    obtain ⟨T, hT, hlt⟩ : ∃ T ∈ G.excessLevel x a, G.excess x T < G.excess y T := by
      by_contra! hle
      obtain ⟨w, hw, hwD⟩ := h a ⟨S, hSa⟩
      have h₁ : ∑ i, (y i - x i) = 0 := by
        rw [Finset.sum_sub_distrib, show ∑ i, y i = _ from hy, hx, sub_self]
      have h₂ (R : Finset N) : ∑ i ∈ R, (y i - x i) = G.excess x R - G.excess y R := by
        simp only [excess, Finset.sum_sub_distrib]
        ring
      have h₃ := (isBalancedCollection_iff ⟨S, hSa, hSne⟩).mp ⟨w, hw, hwD⟩ (fun i => y i - x i) h₁
        (fun R hR => by rw [h₂]; exact sub_nonneg.mpr (hle R hR)) S hSa
      rw [h₂] at h₃
      exact hS (sub_eq_zero.mp h₃)
    have hTa : G.excess x T = a := le_antisymm (hmax T hlt.ne) (mem_excessLevel.mp hT).2
    have heq' (R : Finset N) (hR : a < G.excess x R) : G.excess x R = G.excess y R := by
      by_contra hne
      exact (hmax R hne).not_gt hR
    refine (sortedValues_lt_of_forall (D := {R | a < G.excess x R ∨ R = T}) ?_
      ⟨T, by simp, hlt⟩ ?_).le
    · intro R hR
      rcases (Finset.mem_filter.mp hR).2 with hR | rfl
      exacts [(heq' R hR).le, hlt.le]
    · intro R hR R' hR'
      have hR₁ : G.excess x R ≤ a := by
        by_contra! h'
        exact hR (by simp [h'])
      rcases (Finset.mem_filter.mp hR').2 with hR' | rfl
      · exact hR₁.trans_lt (hR'.trans_eq (heq' R' hR'))
      · exact hR₁.trans_lt (hTa.symm.trans_lt hlt)

omit [DecidableEq N] in
/-- In the prenucleolus, two players have equally strong complaints against each other. For every
coalition with `i` and without `j`, there is one with `j` and without `i` whose excess is at least
as large. -/
theorem exists_excess_le_of_mem_prenucleolus (hx : x ∈ G.prenucleolus) {i j : N} {S : Finset N}
    (hi : i ∈ S) (hj : j ∉ S) : ∃ T, j ∈ T ∧ i ∉ T ∧ G.excess x S ≤ G.excess x T := by
  classical
  by_contra! h
  -- Otherwise player `j` could pay something to player `i`.
  have hsum (T : Finset N) : ∑ k ∈ T, (Pi.single i 1 - Pi.single j 1 : N → ℝ) k =
      (if i ∈ T then 1 else 0) - if j ∈ T then 1 else 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single']
  have h₁ := sum_eq_zero_of_mem_prenucleolus hx (a := G.excess x S)
    (y := Pi.single i 1 - Pi.single j 1) (by simp) (fun T hT => ?_) (S := S) le_rfl
  · rw [hsum, ite_eq_left hi, ite_eq_right hj] at h₁
    norm_num at h₁
  · rw [hsum]
    by_cases hiT : i ∈ T
    · split_ifs <;> norm_num
    · have hjT : j ∉ T := fun hjT => (h T hjT hiT).not_ge hT
      simp [hiT, hjT]

section Players

variable {i : N}

omit [Fintype N] [DecidableEq N] in
private theorem exists_max_excess [Finite N] (G : CoalitionalGame N ℝ) (x : N → ℝ) (i : N) :
    ∃ S : Finset N, S.Nonempty ∧ ∀ T : Finset N, T.Nonempty → G.excess x T ≤ G.excess x S := by
  classical
  have := Fintype.ofFinite N
  obtain ⟨S, hS, h⟩ := Finset.exists_max_image ({S | S.Nonempty} : Finset (Finset N)) (G.excess x)
    ⟨{i}, by simp⟩
  exact ⟨S, by simpa using hS, fun T hT => h T (by simpa using hT)⟩

omit [DecidableEq N] in
private theorem excess_univ (hx : x ∈ G.prenucleolus) : G.excess x Finset.univ = 0 :=
  sub_eq_zero.mpr (Eq.symm hx.1)

/-- In the prenucleolus, a player does not raise the excess of every coalition by joining it. -/
private theorem exists_excess_insert_le (hx : x ∈ G.prenucleolus) (i : N) :
    ∃ S, i ∉ S ∧ G.excess x (insert i S) ≤ G.excess x S := by
  by_contra! h
  obtain ⟨S, hS, hmax⟩ := exists_max_excess G x i
  obtain ⟨w, hw, hwD⟩ := (mem_prenucleolus_iff.mp hx).2 _ ⟨S, mem_excessLevel.mpr ⟨hS, le_rfl⟩⟩
  -- Player `i` is in every coalition of largest excess.
  have hi (T : Finset N) (hT : i ∉ T) : w T = 0 := by
    refine weight_eq_zero hw hwD fun hT' => ?_
    exact ((mem_excessLevel.mp hT').2.trans_lt (h T hT)).not_ge
      (hmax _ (Finset.insert_nonempty i T))
  have hall : ∑ T, w T = 1 := by
    rw [← hw.sum_eq_one i, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs with hT
    exacts [rfl, hi T hT]
  -- So only the coalition of all players remains.
  have hSu : S = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun j => ?_
    by_contra hj
    have h₁ := Finset.sum_filter_add_sum_filter_not Finset.univ (fun T => j ∈ T) w
    rw [hw.sum_eq_one, hall] at h₁
    have h₂ : w S ≤ ∑ T with j ∉ T, w T :=
      Finset.single_le_sum (fun T _ => hw.nonneg T) (by simpa using hj)
    have h₃ := (hwD S).mpr (mem_excessLevel.mpr ⟨hS, le_rfl⟩)
    linarith
  have h₁ := h ∅ (Finset.notMem_empty i)
  have h₂ := hmax {i} (Finset.singleton_nonempty i)
  rw [hSu, excess_univ hx] at h₂
  rw [excess_empty, insert_empty_eq] at h₁
  exact h₁.not_ge h₂

/-- In the prenucleolus, a player does not lower the excess of every coalition by joining it. -/
private theorem exists_excess_le_insert (hx : x ∈ G.prenucleolus) (i : N) :
    ∃ S, i ∉ S ∧ G.excess x S ≤ G.excess x (insert i S) := by
  by_contra! h
  obtain ⟨S, hS, hmax⟩ := exists_max_excess G x i
  obtain ⟨w, hw, hwD⟩ := (mem_prenucleolus_iff.mp hx).2 _ ⟨S, mem_excessLevel.mpr ⟨hS, le_rfl⟩⟩
  have hS₀ : 0 ≤ G.excess x S := (excess_univ hx).symm.trans_le (hmax _ ⟨i, Finset.mem_univ i⟩)
  have hzero : ∑ T with i ∈ T, w T = 0 := by
    refine Finset.sum_eq_zero fun T hT => weight_eq_zero hw hwD fun hT' => ?_
    have h₁ := h (T.erase i) (Finset.notMem_erase i T)
    rw [Finset.insert_erase (Finset.mem_filter.mp hT).2] at h₁
    have h₂ := (mem_excessLevel.mp hT').2
    rcases (T.erase i).eq_empty_or_nonempty with he | he
    · rw [he, excess_empty] at h₁
      linarith
    · exact (h₂.trans_lt h₁).not_ge (hmax _ he)
  rw [hw.sum_eq_one] at hzero
  exact one_ne_zero hzero

omit [Fintype N] in
private theorem excess_insert {S : Finset N} (hi : i ∉ S) :
    G.excess x (insert i S) = G.worth (insert i S) - x i - ∑ k ∈ S, x k := by
  rw [excess, Finset.sum_insert hi]
  ring

/-- A null player receives nothing in the prenucleolus.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.19. -/
theorem IsNullPlayer.eq_zero_of_mem_prenucleolus (h : G.IsNullPlayer i) (hx : x ∈ G.prenucleolus) :
    x i = 0 := by
  obtain ⟨S, hS, h₁⟩ := exists_excess_insert_le hx i
  obtain ⟨T, hT, h₂⟩ := exists_excess_le_insert hx i
  rw [excess_insert hS, h, excess] at h₁
  rw [excess_insert hT, h, excess] at h₂
  linarith

/-- A null player receives nothing in the nucleolus.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.19. -/
theorem IsNullPlayer.eq_zero_of_mem_nucleolus (h : G.IsNullPlayer i) (hx : x ∈ G.nucleolus) :
    x i = 0 := by
  have hw : G.worth {i} = 0 := by simpa using h ∅
  have h₀ : 0 ≤ x i := hw.symm.trans_le (hx.1.2 i)
  by_contra hne
  have hpos := h₀.lt_of_ne' hne
  have hins (S : Finset N) (hS : i ∉ S) : G.excess x (insert i S) = G.excess x S - x i := by
    rw [excess_insert hS, h, excess]
    ring
  have huniv : G.excess x Finset.univ = 0 := sub_eq_zero.mpr hx.1.1.symm
  -- The largest excess is positive, and only coalitions without player `i` have it.
  obtain ⟨S, hS⟩ := Finite.exists_max (G.excess x)
  have hi (T : Finset N) (hT : G.excess x S ≤ G.excess x T) : i ∉ T := fun hiT => by
    have h₁ := hins (T.erase i) (Finset.notMem_erase i T)
    rw [Finset.insert_erase hiT] at h₁
    linarith [hS (T.erase i)]
  have hSpos : 0 < G.excess x S := by
    have h₁ := hins (Finset.univ.erase i) (Finset.notMem_erase i _)
    rw [Finset.insert_erase (Finset.mem_univ i), huniv] at h₁
    linarith [hS (Finset.univ.erase i)]
  -- So player `i` could pay something to all players.
  let y : N → ℝ := 1 - Pi.single i (Fintype.card N : ℝ)
  have hy (T : Finset N) (hT : i ∉ T) : ∑ k ∈ T, y k = T.card := by
    simp [y, Finset.sum_sub_distrib, Finset.sum_pi_single', hT]
  have h₁ := sum_eq_zero_of_mem_nucleolusOn hx (a := G.excess x S) (y := y) ?_
    (fun T hT => (Nat.cast_nonneg _).trans_eq (hy T (hi T hT)).symm) (S := S) le_rfl
  · rw [hy S (hi S le_rfl), Nat.cast_eq_zero, Finset.card_eq_zero] at h₁
    rw [h₁, excess_empty] at hSpos
    exact hSpos.false
  · have hcont : Continuous fun ε : ℝ => x i + ε * y i := by fun_prop
    have h₂ := (hcont.tendsto 0).eventually_const_lt (u := 0) (by simpa using hpos)
    filter_upwards [h₂.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hε₀
    refine ⟨add_smul_mem_preimputations hx.1.1 (by simp [y]) ε, fun k => ?_⟩
    change _ ≤ x k + ε * y k
    by_cases hk : k = i
    · rw [hk, hw]
      exact hε.le
    · have hyk : y k = 1 := by simp [y, hk]
      rw [hyk, mul_one]
      exact (hx.1.2 k).trans (le_add_of_nonneg_right (le_of_lt hε₀))

/-- If every player adds at least their own worth to every coalition, the prenucleolus is the
nucleolus.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.32. -/
theorem nucleolus_eq_prenucleolus_of_forall
    (h : ∀ i S, i ∉ S → G.worth S + G.worth {i} ≤ G.worth (insert i S)) :
    G.nucleolus = G.prenucleolus := by
  obtain ⟨x, hx, huniq⟩ := G.existsUnique_mem_prenucleolus
  have hx' : x ∈ G.nucleolus := mem_nucleolus_of_mem_prenucleolus hx fun i => by
    obtain ⟨S, hS, h₁⟩ := exists_excess_insert_le hx i
    have := h i S hS
    rw [excess_insert hS, excess] at h₁
    linarith
  obtain ⟨_, _, huniq'⟩ := existsUnique_mem_nucleolus ⟨x, hx'.1⟩
  ext y
  exact ⟨fun hy => (huniq' y hy).trans (huniq' x hx').symm ▸ hx, fun hy => huniq y hy ▸ hx'⟩

end Players

end

end GameTheoryLib.CoalitionalGame
