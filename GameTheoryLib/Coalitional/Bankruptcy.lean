module

public import GameTheoryLib.Coalitional.Nucleolus

import GameTheoryLib.Coalitional.Kohlberg
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bankruptcy problems and the rule of the Talmud

An estate is divided among creditors, and their claims together exceed it. For two creditors, the
Talmud has the contested garment rule. Each creditor first receives the part that the other one does
not claim, and the rest is divided equally. For more creditors, there is exactly one division such
that every two creditors divide what they receive together in this way. This division is the
nucleolus of the game in which a coalition is worth what remains after all other creditors are paid.
It pays at most half of each claim if the estate is small, and at least half if it is large.
-/

namespace GameTheoryLib

public section

/-- What a creditor with claim `a` receives from an estate `E` if the only other claim is `b`.
Each creditor receives the part that the other one does not claim, and half of the rest.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (21.166). -/
@[expose]
noncomputable def contestedGarment (E a b : ℝ) : ℝ := (E + max (E - b) 0 - max (E - a) 0) / 2

/-- The two creditors receive the whole estate. -/
theorem contestedGarment_add (E a b : ℝ) :
    contestedGarment E a b + contestedGarment E b a = E := by
  unfold contestedGarment
  ring

/-- A creditor does not lose if the estate grows.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Section 21.8.2. -/
theorem contestedGarment_mono (a b : ℝ) : Monotone fun E => contestedGarment E a b := by
  intro E E' h
  have h₁ : max (E - b) 0 ≤ max (E' - b) 0 := by gcongr
  have h₂ : max (E' - a) 0 ≤ max (E - a) 0 + (E' - E) :=
    max_le (by linarith [le_max_left (E - a) 0]) (by linarith [le_max_right (E - a) 0])
  simp only [contestedGarment]
  linarith

/-- Two amounts divide their sum by the contested garment rule if and only if two minima are equal.
-/
private theorem eq_contestedGarment_iff {s t a b : ℝ} :
    s = contestedGarment (s + t) a b ↔ min s (b - t) = min t (a - s) := by
  have h₁ : min s (b - t) = s - max (s + t - b) 0 := by
    rcases le_total s (b - t) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring
  have h₂ : min t (a - s) = t - max (s + t - a) 0 := by
    rcases le_total t (a - s) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring
  rw [h₁, h₂, contestedGarment]
  constructor <;> intro h <;> linarith

variable {N : Type*} [Fintype N] {E : ℝ} {d x : N → ℝ}

/-- Every two creditors divide what they receive together by the contested garment rule.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 21.58. -/
@[expose]
def IsContestedGarmentConsistent (d x : N → ℝ) : Prop :=
  ∀ i j, i ≠ j → x i = contestedGarment (x i + x j) (d i) (d j)

/-- At most one division of an estate is consistent with the contested garment rule.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 21.59, uniqueness. -/
theorem IsContestedGarmentConsistent.eq {y : N → ℝ} (hx : IsContestedGarmentConsistent d x)
    (hy : IsContestedGarmentConsistent d y) (h : ∑ i, x i = ∑ i, y i) : x = y := by
  have key {x y : N → ℝ} (hx : IsContestedGarmentConsistent d x)
      (hy : IsContestedGarmentConsistent d y) (h : ∑ i, x i = ∑ i, y i) (i : N) : x i ≤ y i := by
    by_contra! hi
    obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, x j < y j := by
      by_contra! hle
      exact h.not_gt (Finset.sum_lt_sum hle ⟨i, Finset.mem_univ i, hi⟩)
    have hij : i ≠ j := fun hij => (hij ▸ hi).not_gt hj
    rcases le_total (x i + x j) (y i + y j) with hle | hle
    · have := contestedGarment_mono (d i) (d j) hle
      simp only [← hx i j hij, ← hy i j hij] at this
      exact this.not_gt hi
    · rw [add_comm (x i), add_comm (y i)] at hle
      have := contestedGarment_mono (d j) (d i) hle
      simp only [← hx j i hij.symm, ← hy j i hij.symm] at this
      exact this.not_gt hj
  exact funext fun i => (key hx hy h i).antisymm (key hy hx h.symm i)

namespace CoalitionalGame

variable [DecidableEq N]

/-- A coalition is worth what remains of the estate after all other creditors receive their claims.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (21.172). -/
@[expose]
noncomputable def bankruptcy (E : ℝ) (d : N → ℝ) (h : E ≤ ∑ i, d i) : CoalitionalGame N ℝ where
  worth S := max (E - ∑ i ∈ Sᶜ, d i) 0
  worth_empty := by simpa using h

variable (hE : E ≤ ∑ i, d i)

@[simp]
theorem bankruptcy_worth (S : Finset N) :
    (bankruptcy E d hE).worth S = max (E - ∑ i ∈ Sᶜ, d i) 0 := rfl

variable {hE}

private theorem bankruptcy_worth_univ (h₀ : 0 ≤ E) :
    (bankruptcy E d hE).worth Finset.univ = E := by simpa using h₀

private theorem bankruptcy_excess (hx : ∑ i, x i = E) (S : Finset N) :
    (bankruptcy E d hE).excess x S = max (-∑ i ∈ Sᶜ, (d i - x i)) (-∑ i ∈ S, x i) := by
  have := Finset.sum_add_sum_compl S x
  rw [excess, bankruptcy_worth, ← max_sub_sub_right, zero_sub, Finset.sum_sub_distrib]
  congr 1
  linarith

/-- The core consists of all divisions of the estate that pay each creditor at most their claim, and
nobody a negative amount.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Section 21.8.4. -/
theorem mem_core_bankruptcy_iff (h₀ : 0 ≤ E) :
    x ∈ (bankruptcy E d hE).core ↔ ∑ i, x i = E ∧ ∀ i, 0 ≤ x i ∧ x i ≤ d i := by
  constructor
  · rintro ⟨hx, h⟩
    rw [bankruptcy_worth_univ h₀] at hx
    refine ⟨hx, fun i => ⟨?_, ?_⟩⟩
    · simpa using (le_max_right _ _).trans (h {i})
    · have h₁ := (le_max_left _ _).trans (h {i}ᶜ)
      rw [compl_compl, Finset.sum_singleton] at h₁
      have h₂ := Finset.sum_add_sum_compl {i} x
      rw [Finset.sum_singleton] at h₂
      linarith
  · rintro ⟨hx, h⟩
    refine ⟨hx.trans (bankruptcy_worth_univ h₀).symm, fun S => max_le ?_ ?_⟩
    · have h₁ := Finset.sum_add_sum_compl S x
      have h₂ := Finset.sum_le_sum fun i (_ : i ∈ Sᶜ) => (h i).2
      linarith
    · exact Finset.sum_nonneg fun i _ => (h i).1

/-- The core is not empty, because it contains the proportional division. -/
private theorem core_bankruptcy_nonempty (h₀ : 0 ≤ E) (hd : ∀ i, 0 ≤ d i) :
    (bankruptcy E d hE).core.Nonempty := by
  have hs : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => hd i
  refine ⟨fun i => d i * (E / ∑ i, d i), (mem_core_bankruptcy_iff h₀).mpr ⟨?_, fun i =>
    ⟨mul_nonneg (hd i) (div_nonneg h₀ hs),
      mul_le_of_le_one_right (hd i) (div_le_one_of_le₀ hE hs)⟩⟩⟩
  rw [← Finset.sum_mul]
  rcases hs.eq_or_lt with hs | hs
  · rw [← hs, zero_mul]
    exact h₀.antisymm (hE.trans_eq hs.symm)
  · exact mul_div_cancel₀ _ hs.ne'

private theorem isContestedGarmentConsistent_of_mem (h₀ : 0 ≤ E) (hd : ∀ i, 0 ≤ d i)
    (hx : x ∈ (bankruptcy E d hE).nucleolus) :
    ∑ i, x i = E ∧ IsContestedGarmentConsistent d x := by
  have hcore := core_bankruptcy_nonempty (hE := hE) h₀ hd
  rw [nucleolus_eq_prenucleolus hcore] at hx
  obtain ⟨hsum, hbd⟩ :=
    (mem_core_bankruptcy_iff h₀).mp (mem_core_of_mem_prenucleolus hcore hx)
  refine ⟨hsum, fun i j hij => eq_contestedGarment_iff.mpr ?_⟩
  -- Two creditors have equally strong complaints against each other.
  have key (i j : N) (hij : i ≠ j) (S : Finset N) (hi : i ∈ S) (hj : j ∉ S) :
      min (x j) (d i - x i) ≤ -(bankruptcy E d hE).excess x S := by
    obtain ⟨T, hjT, hiT, hT⟩ := exists_excess_le_of_mem_prenucleolus hx hi hj
    refine le_trans ?_ (neg_le_neg hT)
    rw [bankruptcy_excess hsum, max_neg_neg, neg_neg, min_comm]
    exact min_le_min
      (Finset.single_le_sum (f := fun k => d k - x k) (fun k _ => sub_nonneg.mpr (hbd k).2)
        (Finset.mem_compl.mpr hiT))
      (Finset.single_le_sum (fun k _ => (hbd k).1) hjT)
  have key' (i j : N) (hij : i ≠ j) : min (x j) (d i - x i) ≤ min (x i) (d j - x j) := by
    refine le_min ?_ ?_
    · refine (key i j hij {i} (by simp) (by simpa using hij.symm)).trans ?_
      rw [bankruptcy_excess hsum, max_neg_neg, neg_neg, Finset.sum_singleton]
      exact min_le_right _ _
    · refine (key i j hij {j}ᶜ (by simpa using hij) (by simp)).trans ?_
      rw [bankruptcy_excess hsum, max_neg_neg, neg_neg, compl_compl, Finset.sum_singleton]
      exact min_le_left _ _
  exact (key' j i hij.symm).antisymm (key' i j hij)

/-- **The nucleolus is the rule of the Talmud.** A division of the estate is the nucleolus if and
only if every two creditors divide what they receive together by the contested garment rule.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorems 21.59 and 21.66. -/
theorem mem_nucleolus_bankruptcy_iff (h₀ : 0 ≤ E) (hd : ∀ i, 0 ≤ d i) :
    x ∈ (bankruptcy E d hE).nucleolus ↔ ∑ i, x i = E ∧ IsContestedGarmentConsistent d x := by
  refine ⟨isContestedGarmentConsistent_of_mem h₀ hd, fun ⟨hx, hc⟩ => ?_⟩
  obtain ⟨y, hy, -⟩ := existsUnique_mem_nucleolus
    ((core_bankruptcy_nonempty (hE := hE) h₀ hd).mono core_subset_imputations)
  obtain ⟨hy₁, hy₂⟩ := isContestedGarmentConsistent_of_mem h₀ hd hy
  rwa [hc.eq hy₂ (hx.trans hy₁.symm)]

private theorem min_half_eq (a b l : ℝ) :
    min (min (a / 2) l) (b - min (b / 2) l) = min (min (b / 2) l) (a - min (a / 2) l) := by
  have h₁ := min_le_left (a / 2) l
  have h₂ := min_le_left (b / 2) l
  rcases le_total (a / 2) l with h | h <;> rcases le_total (b / 2) l with h' | h' <;>
    simp only [min_eq_left h, min_eq_right h, min_eq_left h', min_eq_right h'] <;>
    first
      | (rw [sub_half, sub_half, min_comm])
      | (rw [min_eq_left (by linarith), min_eq_left (by linarith)])
      | (rw [min_eq_left (by linarith), min_eq_right (by linarith)]; linarith)
      | (rw [min_eq_right (by linarith), min_eq_left (by linarith)]; linarith)

/-- If the estate is divided equally, but no creditor receives more than half of their claim, the
division is the nucleolus.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Section 21.8.3. -/
theorem min_half_mem_nucleolus_bankruptcy (h₀ : 0 ≤ E) (hd : ∀ i, 0 ≤ d i) {l : ℝ}
    (hl : ∑ i, min (d i / 2) l = E) :
    (fun i => min (d i / 2) l) ∈ (bankruptcy E d hE).nucleolus :=
  (mem_nucleolus_bankruptcy_iff h₀ hd).mpr
    ⟨hl, fun _ _ _ => eq_contestedGarment_iff.mpr (min_half_eq _ _ _)⟩

/-- If the missing amount is divided equally, but no creditor loses more than half of their claim,
the division is the nucleolus.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Section 21.8.3. -/
theorem sub_min_half_mem_nucleolus_bankruptcy (h₀ : 0 ≤ E) (hd : ∀ i, 0 ≤ d i) {l : ℝ}
    (hl : ∑ i, (d i - min (d i / 2) l) = E) :
    (fun i => d i - min (d i / 2) l) ∈ (bankruptcy E d hE).nucleolus := by
  refine (mem_nucleolus_bankruptcy_iff h₀ hd).mpr
    ⟨hl, fun _ _ _ => eq_contestedGarment_iff.mpr ?_⟩
  simp only [sub_sub_cancel]
  exact (min_comm _ _).trans ((min_half_eq _ _ _).trans (min_comm _ _))

omit [DecidableEq N] in
/-- Some equal amount divides an estate of at most half of all claims. -/
private theorem exists_sum_min_half_eq (h₀ : 0 ≤ E) (hd : ∀ i, 0 ≤ d i)
    (h : E ≤ (∑ i, d i) / 2) : ∃ l, ∑ i, min (d i / 2) l = E := by
  have hcont : Continuous fun l : ℝ => ∑ i, min (d i / 2) l := by fun_prop
  have hs : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => hd i
  have h₁ : ∑ i, min (d i / 2) 0 ≤ E :=
    (Finset.sum_nonpos fun i _ => min_le_right _ _).trans h₀
  have h₂ : E ≤ ∑ i, min (d i / 2) (∑ j, d j) := by
    refine h.trans_eq ((Finset.sum_div _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
    have := Finset.single_le_sum (fun k _ => hd k) (Finset.mem_univ i)
    exact (min_eq_left (by linarith [hd i])).symm
  obtain ⟨l, -, hl⟩ := intermediate_value_Icc hs hcont.continuousOn ⟨h₁, h₂⟩
  exact ⟨l, hl⟩

/-- An estate of at most half of all claims is divided equally, but no creditor receives more than
half of their claim.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Section 21.8.3. -/
theorem exists_mem_nucleolus_bankruptcy_of_le (h₀ : 0 ≤ E) (hd : ∀ i, 0 ≤ d i)
    (h : E ≤ (∑ i, d i) / 2) :
    ∃ l, (fun i => min (d i / 2) l) ∈ (bankruptcy E d hE).nucleolus :=
  (exists_sum_min_half_eq h₀ hd h).imp fun _ => min_half_mem_nucleolus_bankruptcy h₀ hd

/-- If the estate is at least half of all claims, the missing amount is divided equally, but no
creditor loses more than half of their claim.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Section 21.8.3. -/
theorem exists_mem_nucleolus_bankruptcy_of_ge (hd : ∀ i, 0 ≤ d i) (h : (∑ i, d i) / 2 ≤ E) :
    ∃ l, (fun i => d i - min (d i / 2) l) ∈ (bankruptcy E d hE).nucleolus := by
  have hs : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => hd i
  obtain ⟨l, hl⟩ := exists_sum_min_half_eq (sub_nonneg.mpr hE) hd (by linarith)
  exact ⟨l, sub_min_half_mem_nucleolus_bankruptcy (by linarith) hd
    (by rw [Finset.sum_sub_distrib, hl, sub_sub_cancel])⟩

end CoalitionalGame

end

end GameTheoryLib
