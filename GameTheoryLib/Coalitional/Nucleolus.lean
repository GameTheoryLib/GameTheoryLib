module

public import GameTheoryLib.Coalitional.Core
public import GameTheoryLib.Coalitional.ShapleyAxioms
public import GameTheoryLib.MathlibExtras.SortedValues

import GameTheoryLib.Coalitional.MarginalVector
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The nucleolus

The excess of a coalition is the part of its worth that its members do not receive. It measures
their complaint. The nucleolus first makes the largest excess as small as possible, then the second
largest excess, and so on. Among the imputations, there is exactly one such payoff vector, if there
are any imputations. Among all efficient payoff vectors, there is always exactly one. It is called
the prenucleolus. If the core is not empty, both are the same and lie in the core.
-/

namespace GameTheoryLib.CoalitionalGame

public section

open MathlibExtras

variable {N : Type*}

/-- The part of the worth of a coalition that its members do not receive.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.1. -/
@[expose]
def excess (G : CoalitionalGame N ℝ) (x : N → ℝ) (S : Finset N) : ℝ := G.worth S - ∑ i ∈ S, x i

@[simp]
theorem excess_empty (G : CoalitionalGame N ℝ) (x : N → ℝ) : G.excess x ∅ = 0 := by simp [excess]

variable [Fintype N] (G : CoalitionalGame N ℝ)

/-- The payoff vectors in `K` for which the excesses, in decreasing order, are lexicographically
smallest.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.4. -/
@[expose]
def nucleolusOn (K : Set (N → ℝ)) : Set (N → ℝ) :=
  {x ∈ K | ∀ y ∈ K, sortedValues (G.excess x) ≤ sortedValues (G.excess y)}

/-- The payoff vectors that share the worth of all players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (21.17). -/
@[expose]
def preimputations : Set (N → ℝ) := {x | ∑ i, x i = G.worth Finset.univ}

/-- The nucleolus relative to the imputations.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.6, for the
coalition of all players. -/
@[expose]
def nucleolus : Set (N → ℝ) := G.nucleolusOn G.imputations

/-- The nucleolus relative to all payoff vectors that share the worth of all players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.6, for the
coalition of all players. -/
@[expose]
def prenucleolus : Set (N → ℝ) := G.nucleolusOn G.preimputations

variable {G} {K : Set (N → ℝ)} {x y : N → ℝ}

omit [Fintype N] in
/-- The excesses of all single players determine the payoffs. -/
theorem excess_injective : Function.Injective G.excess := by
  intro x y h
  funext i
  simpa [excess] using congrFun h {i}

/-- A vector is worse if one of its excesses is larger than all excesses of another one. -/
private theorem sortedValues_lt_of_excess {S : Finset N} (h : ∀ T, G.excess x T < G.excess y S) :
    sortedValues (G.excess x) < sortedValues (G.excess y) :=
  sortedValues_lt_of_forall (D := {S}) (by simpa using (h S).le) (by simpa using h S)
    (by simpa using fun T _ => h T)

/-- Relative to a convex set, there is at most one vector in the nucleolus.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.13. -/
theorem nucleolusOn_subsingleton (hK : Convex ℝ K) : (G.nucleolusOn K).Subsingleton := by
  intro x hx y hy
  refine excess_injective (G := G)
    (eq_of_sortedValues_le_midpoint (le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)) ?_)
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ K :=
    hK hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  refine (hx.2 _ hm).trans_eq (congrArg sortedValues (funext fun S => ?_))
  simp only [excess, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- Relative to a nonempty closed set of vectors with the same sum, the nucleolus is not empty.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.11. -/
theorem nucleolusOn_nonempty (hK : IsClosed K) (hne : K.Nonempty) {c : ℝ}
    (hc : ∀ x ∈ K, ∑ i, x i = c) : (G.nucleolusOn K).Nonempty := by
  classical
  obtain ⟨y, hy⟩ := hne
  have hcont (S : Finset N) : Continuous fun x : N → ℝ => G.excess x S :=
    continuous_const.sub (continuous_finsetSum S fun i _ => continuous_apply i)
  -- Only consider vectors whose excesses are at most the largest excess at `y`.
  obtain ⟨S₀, hS₀⟩ := Finite.exists_max (G.excess y)
  let K' : Set (N → ℝ) := {x ∈ K | ∀ S, G.excess x S ≤ G.excess y S₀}
  have hcl : IsClosed {x | ∀ S, G.excess x S ≤ G.excess y S₀} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun S => isClosed_le (hcont S) continuous_const
  have hK' : IsCompact K' := by
    refine (isCompact_Icc (a := fun i => G.worth {i} - G.excess y S₀)
      (b := fun i => c - G.worth (Finset.univ.erase i) + G.excess y S₀)).of_isClosed_subset
        (hK.inter hcl) fun x hx => ⟨fun i => ?_, fun i => ?_⟩
    · have := hx.2 {i}
      simp only [excess, Finset.sum_singleton] at this ⊢
      linarith
    · have h₁ := hx.2 (Finset.univ.erase i)
      have h₂ := hc x hx.1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h₂
      simp only [excess] at h₁ ⊢
      linarith
  obtain ⟨x, hx, hmin⟩ := exists_forall_sortedValues_le hK' ⟨y, hy, hS₀⟩ (F := G.excess)
    fun S => (hcont S).continuousOn
  refine ⟨x, hx.1, fun z hz => ?_⟩
  by_cases hz' : ∀ S, G.excess z S ≤ G.excess y S₀
  · exact hmin z ⟨hz, hz'⟩
  · push Not at hz'
    obtain ⟨S, hS⟩ := hz'
    exact (hmin y ⟨hy, hS₀⟩).trans (sortedValues_lt_of_excess fun T => (hS₀ T).trans_lt hS).le

variable (G)

private theorem isClosed_sum_eq (c : ℝ) : IsClosed {x : N → ℝ | ∑ i, x i = c} :=
  isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const

private theorem convex_preimputations : Convex ℝ G.preimputations := by
  intro x hx y hy a b _ _ hab
  change ∑ i, x i = _ at hx
  change ∑ i, y i = _ at hy
  change ∑ i, (a * x i + b * y i) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy, ← add_mul, hab, one_mul]

private theorem convex_imputations : Convex ℝ G.imputations := by
  intro x hx y hy a b ha hb hab
  refine ⟨G.convex_preimputations hx.1 hy.1 ha hb hab, fun i => ?_⟩
  change _ ≤ a * x i + b * y i
  calc G.worth {i} = a * G.worth {i} + b * G.worth {i} := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha)
      (mul_le_mul_of_nonneg_left (hy.2 i) hb)

variable {G} in
/-- There is at most one prenucleolus. -/
theorem prenucleolus_subsingleton : G.prenucleolus.Subsingleton :=
  nucleolusOn_subsingleton G.convex_preimputations

variable {G} in
/-- There is at most one nucleolus. -/
theorem nucleolus_subsingleton : G.nucleolus.Subsingleton :=
  nucleolusOn_subsingleton G.convex_imputations

/-- Every game has exactly one prenucleolus.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Corollary 21.14. -/
theorem existsUnique_mem_prenucleolus : ∃! x, x ∈ G.prenucleolus := by
  classical
  have hne : G.preimputations.Nonempty := by
    rcases isEmpty_or_nonempty N with hN | ⟨⟨j⟩⟩
    · exact ⟨0, by simp [preimputations, Finset.univ_eq_empty]⟩
    · exact ⟨Pi.single j (G.worth Finset.univ), by simp [preimputations]⟩
  obtain ⟨x, hx⟩ := nucleolusOn_nonempty (G := G) (K := G.preimputations)
    (isClosed_sum_eq _) hne fun x hx => hx
  exact ⟨x, hx, fun y hy => prenucleolus_subsingleton hy hx⟩

variable {G}

/-- A game with an imputation has exactly one nucleolus.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Corollary 21.14. -/
theorem existsUnique_mem_nucleolus (h : G.imputations.Nonempty) : ∃! x, x ∈ G.nucleolus := by
  have hcl : IsClosed G.imputations := by
    have h₁ : IsClosed {x : N → ℝ | ∀ i, G.worth {i} ≤ x i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact (isClosed_sum_eq _).inter h₁
  obtain ⟨x, hx⟩ := nucleolusOn_nonempty (G := G) hcl h fun x hx => hx.1
  exact ⟨x, hx, fun y hy => nucleolus_subsingleton hy hx⟩

/-- If the prenucleolus gives every player what they are worth alone, it is the nucleolus.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.15. -/
theorem mem_nucleolus_of_mem_prenucleolus (hx : x ∈ G.prenucleolus) (h : ∀ i, G.worth {i} ≤ x i) :
    x ∈ G.nucleolus :=
  ⟨⟨hx.1, h⟩, fun y hy => hx.2 y hy.1⟩

/-- If the core is not empty, the prenucleolus lies in the core.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.20. -/
theorem mem_core_of_mem_prenucleolus (h : G.core.Nonempty) (hx : x ∈ G.prenucleolus) :
    x ∈ G.core := by
  obtain ⟨c, hc⟩ := h
  refine ⟨hx.1, fun S => ?_⟩
  by_contra! hS
  refine (hx.2 c hc.1).not_gt (sortedValues_lt_of_excess (S := S) fun T => ?_)
  have := hc.2 T
  simp only [excess]
  linarith

/-- If the core is not empty, the nucleolus is the prenucleolus, and it lies in the core.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.20. -/
theorem nucleolus_eq_prenucleolus (h : G.core.Nonempty) : G.nucleolus = G.prenucleolus := by
  obtain ⟨x, hx, -⟩ := G.existsUnique_mem_prenucleolus
  have hx' := mem_nucleolus_of_mem_prenucleolus hx
    (core_subset_imputations (mem_core_of_mem_prenucleolus h hx)).2
  ext y
  constructor
  · intro hy
    rwa [nucleolus_subsingleton hy hx']
  · intro hy
    rwa [prenucleolus_subsingleton hy hx]

section Symmetry

variable [DecidableEq N] {i j : N}

private theorem comp_swap_mem_nucleolusOn (h : G.AreInterchangeable i j)
    (hK : ∀ x ∈ K, x ∘ Equiv.swap i j ∈ K) (hx : x ∈ G.nucleolusOn K) :
    x ∘ Equiv.swap i j ∈ G.nucleolusOn K := by
  refine ⟨hK x hx.1, fun y hy => (le_of_eq ?_).trans (hx.2 y hy)⟩
  rw [← sortedValues_comp_equiv (G.excess x) (Equiv.finsetCongr (Equiv.swap i j))]
  refine congrArg sortedValues (funext fun S => ?_)
  simp only [excess, Function.comp_apply, Equiv.finsetCongr_apply, h.worth_map_swap,
    Finset.sum_map, Equiv.coe_toEmbedding]

/-- Interchangeable players receive the same payoff in the prenucleolus.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.17. -/
theorem AreInterchangeable.eq_of_mem_prenucleolus (h : G.AreInterchangeable i j)
    (hx : x ∈ G.prenucleolus) : x i = x j := by
  have h' := comp_swap_mem_nucleolusOn (K := G.preimputations) h
    (fun x hx => (Equiv.sum_comp _ x).trans hx) hx
  simpa using congrFun (prenucleolus_subsingleton hx h') i

/-- Interchangeable players receive the same payoff in the nucleolus.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.17. -/
theorem AreInterchangeable.eq_of_mem_nucleolus (h : G.AreInterchangeable i j)
    (hx : x ∈ G.nucleolus) : x i = x j := by
  have h₁ (k : N) : G.worth {Equiv.swap i j k} = G.worth {k} := by
    simpa using h.worth_map_swap {k}
  have h' := comp_swap_mem_nucleolusOn (K := G.imputations) h (fun x hx =>
    ⟨(Equiv.sum_comp _ x).trans hx.1, fun k => (h₁ k).symm.trans_le (hx.2 _)⟩) hx
  simpa using congrFun (nucleolus_subsingleton hx h') i

end Symmetry

end

end GameTheoryLib.CoalitionalGame
