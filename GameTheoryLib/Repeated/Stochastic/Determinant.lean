module

public import GameTheoryLib.NormalForm.ZeroSum.MatrixValue
public import Mathlib.Algebra.Polynomial.Bivariate

import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# The discounted value as a root of a polynomial

Weigh the stage costs of a finite zero-sum stochastic game by `l * (1 - l) ^ n`, for `0 < l ≤ 1`.
For a state `k` and a number `z`, consider the matrix game in which the players choose one action
for every state in advance, and the costs are the determinants `gameMatrix`. Its value is zero at
the discounted value `z = v k`.

The entries are polynomials in `l` and `z`. So one nonzero polynomial `P` satisfies `P (l, v k) = 0`
for all discount rates `l`. No theory of semialgebraic sets is needed.
-/

namespace GameTheoryLib.StochasticValue

public section

open Matrix MatrixGame Polynomial Topology
open scoped Polynomial.Bivariate

variable {S U W : Type*} [Fintype S] [Fintype U] [Fintype W]

/-- The costs of the current stage and of the continuation `v`, with weights `l` and `1 - l`. -/
@[expose]
def stageMatrix (g : S → U → W → ℝ) (q : S → U → W → S → ℝ) (l : ℝ) (v : S → ℝ) (s : S) :
    Matrix U W ℝ :=
  fun u w => l * g s u w + (1 - l) * ∑ t, q s u w t * v t

/-- The Shapley equations: `v s` is the value of the stage game at every state `s`. -/
@[expose]
def IsDiscountedValue (g : S → U → W → ℝ) (q : S → U → W → S → ℝ) (l : ℝ) (v : S → ℝ) : Prop :=
  ∀ s, IsValue (stageMatrix g q l v s) (v s)

variable [DecidableEq S]

section Matrices

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The row of state `s` of the matrix `1 - (1 - l) * q`, in which column `k` is replaced by
`l * g - z * (1 - (1 - l) * q)`. -/
@[expose]
def entry (g : S → U → W → ℝ) (q : S → U → W → S → ℝ) (k : S) (l z : R) (s : S) (u : U) (w : W)
    (t : S) : R :=
  let a := (if s = t then 1 else 0) - (1 - l) * algebraMap ℝ R (q s u w t)
  if t = k then l * algebraMap ℝ R (g s u w) - z * a else a

/-- The determinants for all choices of one action per state.

Reference: Attia & Oliu-Barton, *A Formula for the Value of a Stochastic Game* (2019). -/
@[expose]
def gameMatrix (g : S → U → W → ℝ) (q : S → U → W → S → ℝ) (k : S) (l z : R) :
    Matrix (S → U) (S → W) R :=
  fun i j => det fun s t => entry g q k l z s (i s) (j s) t

omit [Fintype U] [Fintype W] in
private theorem map_gameMatrix (g : S → U → W → ℝ) (q : S → U → W → S → ℝ) (k : S) (l z : R)
    (f : R →+* ℝ) (hf : ∀ r, f (algebraMap ℝ R r) = r) :
    (gameMatrix g q k l z).map f = gameMatrix g q k (f l) (f z) := by
  ext i j
  refine (RingHom.map_det f _).trans (congrArg det ?_)
  ext s t
  change f (entry g q k l z s (i s) (j s) t) = _
  simp [entry, apply_ite f, hf]

end Matrices

variable {g : S → U → W → ℝ} {q : S → U → W → S → ℝ} {l : ℝ} {v : S → ℝ} {k : S}

/-- The determinant is affine in every row, so it can be averaged over independent choices. -/
private theorem sum_prod_mul_det {A : Type*} [Fintype A] (x : S → A → ℝ) (B : S → A → S → ℝ) :
    ∑ i : S → A, (∏ s, x s (i s)) * det (fun s t => B s (i s) t) =
      det fun s t => ∑ a, x s a * B s a t := by
  have h := (detRowAlternating (R := ℝ) (n := S)).toMultilinearMap.map_sum
    fun s a => x s a • B s a
  have h₁ : (fun s => ∑ a, x s a • B s a) = fun s t => ∑ a, x s a * B s a t := by
    ext s t
    simp
  rw [h₁] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
  exact ((detRowAlternating (R := ℝ) (n := S)).toMultilinearMap.map_smul_univ
    (fun s => x s (i s)) fun s => B s (i s)).symm

/-- The matrix of a stationary pair, with transition matrix `Q`. -/
private def resolvent (l : ℝ) (Q : S → S → ℝ) : Matrix S S ℝ :=
  fun s t => (if s = t then 1 else 0) - (1 - l) * Q s t

private theorem resolvent_mulVec (l : ℝ) (Q : S → S → ℝ) (c : S → ℝ) (s : S) :
    (resolvent l Q *ᵥ c) s = c s - (1 - l) * ∑ t, Q s t * c t := by
  simp [resolvent, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- The maximum principle. -/
private theorem nonneg_of_resolvent_mulVec (hl : 0 < l) (hl₁ : l ≤ 1) {Q : S → S → ℝ}
    (hQ : ∀ s t, 0 ≤ Q s t) (hQ₁ : ∀ s, ∑ t, Q s t = 1) {c : S → ℝ}
    (hc : ∀ s, 0 ≤ (resolvent l Q *ᵥ c) s) (s : S) : 0 ≤ c s := by
  have := Nonempty.intro s
  obtain ⟨m, hm⟩ := Finite.exists_min c
  refine le_trans ?_ (hm s)
  have h₁ := hc m
  rw [resolvent_mulVec] at h₁
  have h₂ : c m ≤ ∑ t, Q m t * c t :=
    calc c m = ∑ t, Q m t * c m := by rw [← Finset.sum_mul, hQ₁, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hm t) (hQ m t)
  have h₃ : (1 - l) * c m ≤ (1 - l) * ∑ t, Q m t * c t :=
    mul_le_mul_of_nonneg_left h₂ (by linarith)
  by_contra! hneg
  nlinarith

private theorem det_resolvent_ne_zero (hl : 0 < l) (hl₁ : l ≤ 1) {Q : S → S → ℝ}
    (hQ : ∀ s t, 0 ≤ Q s t) (hQ₁ : ∀ s, ∑ t, Q s t = 1) : (resolvent l Q).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, h₀⟩ := exists_mulVec_eq_zero_iff.mpr h
  refine hc (funext fun s => le_antisymm ?_ ?_)
  · have := nonneg_of_resolvent_mulVec hl hl₁ hQ hQ₁ (c := -c)
      (fun s => by rw [mulVec_neg, h₀]; simp) s
    simpa using this
  · exact nonneg_of_resolvent_mulVec hl hl₁ hQ hQ₁ (fun s => by rw [h₀]; rfl) s

private theorem det_resolvent_pos (hl : 0 < l) (hl₁ : l ≤ 1) {Q : S → S → ℝ}
    (hQ : ∀ s t, 0 ≤ Q s t) (hQ₁ : ∀ s, ∑ t, Q s t = 1) : 0 < (resolvent l Q).det := by
  -- The determinant is one at `l = 1` and never zero in between.
  have hc : ContinuousOn (fun l => (resolvent l Q).det) (Set.Icc l 1) := by
    refine Continuous.continuousOn (Continuous.matrix_det ?_)
    unfold resolvent
    fun_prop
  by_contra! hneg
  have h₁ : (resolvent 1 Q).det = 1 := by
    have : resolvent 1 Q = 1 := by
      ext s t
      simp [resolvent, Matrix.one_apply]
    rw [this, det_one]
  obtain ⟨m, hm, h₀⟩ := intermediate_value_Icc hl₁ hc ⟨hneg, zero_le_one.trans_eq h₁.symm⟩
  exact det_resolvent_ne_zero (hl.trans_le hm.1) hm.2 hQ hQ₁ h₀

/-- The determinants compare `v k` with the cost of a stationary pair. -/
private theorem det_entry_eq (Q : S → S → ℝ) (b : S → ℝ) (z : ℝ) :
    det (fun s t => if t = k then b s - z * resolvent l Q s t else resolvent l Q s t) =
      cramer (resolvent l Q) b k - z * (resolvent l Q).det := by
  have h : (fun s t => if t = k then b s - z * resolvent l Q s t else resolvent l Q s t) =
      (resolvent l Q).updateCol k (b + (-z) • fun s => resolvent l Q s k) := by
    ext s t
    rcases eq_or_ne t k with rfl | ht
    · simp [updateCol_self, sub_eq_add_neg]
    · simp [ht]
  rw [h, det_updateCol_add, det_updateCol_smul, cramer_apply, sub_eq_add_neg, neg_mul]
  congr 3
  exact congrArg det (updateCol_eq_self _ _)

private theorem cramer_sub (Q : S → S → ℝ) (b v : S → ℝ) :
    cramer (resolvent l Q) b k - v k * (resolvent l Q).det =
      -(cramer (resolvent l Q) (resolvent l Q *ᵥ v - b) k) := by
  have h := congrFun ((resolvent l Q).cramer_eq_adjugate_mulVec (resolvent l Q *ᵥ v)) k
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at h
  rw [map_sub, Pi.sub_apply, h]
  ring

/-- Cramer's rule keeps the sign. -/
private theorem cramer_nonneg (hl : 0 < l) (hl₁ : l ≤ 1) {Q : S → S → ℝ}
    (hQ : ∀ s t, 0 ≤ Q s t) (hQ₁ : ∀ s, ∑ t, Q s t = 1) {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) :
    0 ≤ cramer (resolvent l Q) b k :=
  nonneg_of_resolvent_mulVec hl hl₁ hQ hQ₁ (fun s => by
    rw [mulVec_cramer]
    exact mul_nonneg (det_resolvent_pos hl hl₁ hQ hQ₁).le (hb s)) k

private theorem sum_prod_eq_one {A : Type*} [Fintype A] {x : S → A → ℝ}
    (hx : ∀ s, ∑ a, x s a = 1) : ∑ i : S → A, ∏ s, x s (i s) = 1 := by
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp [hx]

omit [Fintype S] [Fintype U] [Fintype W] in
private theorem sum_mul_entry {A : Type*} [Fintype A] {x : A → ℝ} (hx : ∑ a, x a = 1)
    (f : A → U × W) (z : ℝ) (s t : S) :
    ∑ a, x a * entry g q k l z s (f a).1 (f a).2 t =
      if t = k then l * ∑ a, x a * g s (f a).1 (f a).2 -
        z * ((if s = t then 1 else 0) - (1 - l) * ∑ a, x a * q s (f a).1 (f a).2 t)
      else (if s = t then 1 else 0) - (1 - l) * ∑ a, x a * q s (f a).1 (f a).2 t := by
  have h : ∑ a, x a * ((if s = t then 1 else 0) - (1 - l) * q s (f a).1 (f a).2 t) =
      (if s = t then 1 else 0) - (1 - l) * ∑ a, x a * q s (f a).1 (f a).2 t := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  by_cases ht : t = k
  · simp only [entry, ht, ite_true, Algebra.algebraMap_self, RingHom.id_apply] at h ⊢
    rw [← h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  · simp only [entry, ht, ite_false, Algebra.algebraMap_self, RingHom.id_apply] at h ⊢
    exact h

omit [Fintype U] [Fintype W] [DecidableEq S] in
private theorem mix_transition {A : Type*} [Fintype A] {x : S → A → ℝ}
    (hq : ∀ s u w t, 0 ≤ q s u w t) (hq₁ : ∀ s u w, ∑ t, q s u w t = 1)
    (hx₀ : ∀ s a, 0 ≤ x s a) (hx₁ : ∀ s, ∑ a, x s a = 1) (f : S → A → U × W) :
    (∀ s t, 0 ≤ ∑ a, x s a * q s (f s a).1 (f s a).2 t) ∧
      ∀ s, ∑ t, ∑ a, x s a * q s (f s a).1 (f s a).2 t = 1 := by
  refine ⟨fun s t => Finset.sum_nonneg fun a _ => mul_nonneg (hx₀ s a) (hq _ _ _ _), fun s => ?_⟩
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hq₁, hx₁]

omit [Fintype U] [Fintype W] [DecidableEq S] in
private theorem mix_stage {A : Type*} [Fintype A] (x : S → A → ℝ) (f : S → A → U × W) (s : S) :
    ∑ a, x s a * stageMatrix g q l v s (f s a).1 (f s a).2 =
      l * ∑ a, x s a * g s (f s a).1 (f s a).2 +
        (1 - l) * ∑ t, (∑ a, x s a * q s (f s a).1 (f s a).2 t) * v t := by
  simp only [stageMatrix, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => by ring

/-- **At the discounted value the matrix of determinants has value zero.**

Reference: Attia & Oliu-Barton, *A Formula for the Value of a Stochastic Game* (2019),
Theorem 1. -/
theorem isValue_gameMatrix_zero (hq : ∀ s u w t, 0 ≤ q s u w t)
    (hq₁ : ∀ s u w, ∑ t, q s u w t = 1) (hl : 0 < l) (hl₁ : l ≤ 1)
    (h : IsDiscountedValue g q l v) (k : S) : IsValue (gameMatrix g q k l (v k)) 0 := by
  choose hx hy using h
  choose x hx₀ hx₁ hxv using hx
  choose y hy₀ hy₁ hyv using hy
  refine ⟨⟨fun i => ∏ s, x s (i s), fun i => Finset.prod_nonneg fun s _ => hx₀ s _,
    sum_prod_eq_one hx₁, fun j => ?_⟩, fun j => ∏ s, y s (j s),
    fun j => Finset.prod_nonneg fun s _ => hy₀ s _, sum_prod_eq_one hy₁, fun i => ?_⟩
  · obtain ⟨hQ, hQ₁⟩ := mix_transition hq hq₁ hx₀ hx₁ fun s u => (u, j s)
    rw [show ∑ i, (∏ s, x s (i s)) * gameMatrix g q k l (v k) i j = _ from
      sum_prod_mul_det x fun s u t => entry g q k l (v k) s u (j s) t]
    simp only [fun s t => sum_mul_entry (g := g) (q := q) (k := k) (l := l) (hx₁ s)
      (fun u => (u, j s)) (v k) s t]
    refine (det_entry_eq (k := k) (l := l) _ (fun s => l * ∑ u, x s u * g s u (j s)) _).trans_le ?_
    rw [cramer_sub, neg_nonpos]
    refine cramer_nonneg hl hl₁ hQ hQ₁ fun s => ?_
    have := hxv s (j s)
    rw [mix_stage x (fun s u => (u, j s)) s] at this
    rw [Pi.sub_apply, resolvent_mulVec]
    linarith
  · obtain ⟨hQ, hQ₁⟩ := mix_transition hq hq₁ hy₀ hy₁ fun s w => (i s, w)
    simp only [mul_comm (gameMatrix g q k l (v k) i _)]
    rw [show ∑ j, (∏ s, y s (j s)) * gameMatrix g q k l (v k) i j = _ from
      sum_prod_mul_det y fun s w t => entry g q k l (v k) s (i s) w t]
    simp only [fun s t => sum_mul_entry (g := g) (q := q) (k := k) (l := l) (hy₁ s)
      (fun w => (i s, w)) (v k) s t]
    refine le_of_le_of_eq ?_
      (det_entry_eq (k := k) (l := l) _ (fun s => l * ∑ w, y s w * g s (i s) w) _).symm
    rw [cramer_sub, ← Pi.neg_apply, ← map_neg]
    refine cramer_nonneg hl hl₁ hQ hQ₁ fun s => ?_
    have := hyv s (i s)
    simp only [mul_comm (stageMatrix g q l v s (i s) _)] at this
    rw [mix_stage y (fun s w => (i s, w)) s] at this
    rw [Pi.neg_apply, Pi.sub_apply, resolvent_mulVec]
    linarith

omit [Fintype U] [Fintype W] in
private theorem gameMatrix_eq (i : S → U) (j : S → W) (z : ℝ) :
    gameMatrix g q k l z i j =
      cramer (resolvent l fun s => q s (i s) (j s)) (fun s => l * g s (i s) (j s)) k -
        z * (resolvent l fun s => q s (i s) (j s)).det := by
  rw [← det_entry_eq]
  rfl

omit [DecidableEq S] in
/-- **One nonzero polynomial vanishes at the discounted values for all discount rates.** -/
theorem exists_polynomial [Nonempty U] [Nonempty W] (hq : ∀ s u w t, 0 ≤ q s u w t)
    (hq₁ : ∀ s u w, ∑ t, q s u w t = 1) (k : S) :
    ∃ P : ℝ[X][Y], P ≠ 0 ∧ ∀ (l : ℝ) (v : S → ℝ), 0 < l → l ≤ 1 → IsDiscountedValue g q l v →
      P.evalEval l (v k) = 0 := by
  classical
  let M : Matrix (S → U) (S → W) ℝ[X][Y] := gameMatrix g q k (C X) X
  let E := {e : (S → U) ⊕ Unit → (S → W) ⊕ (S → U) ⊕ Unit // numerator M e ≠ 0}
  refine ⟨∏ e : E, numerator M e.val, Finset.prod_ne_zero_iff.mpr fun e _ => e.2,
    fun l v hl hl₁ h => ?_⟩
  have hmap (z : ℝ) : M.map (evalEvalRingHom l z) = gameMatrix g q k l z := by
    refine (map_gameMatrix g q k _ _ _ fun r => ?_).trans ?_
    · change evalEval l z (C (C r)) = r
      simp
    · congr <;> simp
  have hN (z : ℝ) (e) : (numerator M e).evalEval l z = numerator (gameMatrix g q k l z) e := by
    rw [← hmap, ← map_numerator]
    rfl
  have hD (z : ℝ) (e) : (denominator M e).evalEval l z = denominator (gameMatrix g q k l z) e := by
    rw [← hmap, ← map_denominator]
    rfl
  have h₀ := isValue_gameMatrix_zero hq hq₁ hl hl₁ h k
  have hdet (i : S → U) (j : S → W) : 0 < (resolvent l fun s => q s (i s) (j s)).det :=
    det_resolvent_pos hl hl₁ (fun s t => hq _ _ _ _) fun s => hq₁ _ _ _
  choose f hf using fun z => exists_isValue (gameMatrix g q k l z)
  -- The value of the matrix changes strictly and continuously with `z`.
  obtain ⟨c, hc, hcdet⟩ : ∃ c > (0 : ℝ), ∀ (i : S → U) (j : S → W),
      c ≤ (resolvent l fun s => q s (i s) (j s)).det := by
    obtain ⟨p, hp⟩ := Finite.exists_min fun p : (S → U) × (S → W) =>
      (resolvent l fun s => q s (p.1 s) (p.2 s)).det
    exact ⟨_, hdet _ _, fun i j => hp (i, j)⟩
  obtain ⟨d, hddet⟩ : ∃ d, ∀ (i : S → U) (j : S → W),
      (resolvent l fun s => q s (i s) (j s)).det ≤ d := by
    obtain ⟨p, hp⟩ := Finite.exists_max fun p : (S → U) × (S → W) =>
      (resolvent l fun s => q s (p.1 s) (p.2 s)).det
    exact ⟨_, fun i j => hp (i, j)⟩
  have hstrict {z z' : ℝ} (hz : z < z') : f z' < f z := by
    have := (hf z').le_add (hf z) (d := -(c * (z' - z))) fun i j => by
      rw [gameMatrix_eq, gameMatrix_eq]
      nlinarith [hcdet i j, sub_pos.mpr hz]
    nlinarith [mul_pos hc (sub_pos.mpr hz)]
  have hf₀ : f (v k) = 0 := (hf _).unique h₀
  have hd₀ : 0 ≤ d :=
    (hdet (fun _ => Classical.arbitrary U) fun _ => Classical.arbitrary W).le.trans (hddet _ _)
  have hlip (z : ℝ) : |f z| ≤ d * |z - v k| := by
    have habs (i : S → U) (j : S → W) :
        |z - v k| * (resolvent l fun s => q s (i s) (j s)).det ≤ d * |z - v k| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hddet i j) (abs_nonneg _)
    rw [abs_le]
    constructor
    · have := h₀.le_add (hf z) (d := d * |z - v k|) fun i j => by
        rw [gameMatrix_eq, gameMatrix_eq]
        nlinarith [habs i j, le_abs_self (z - v k), hdet i j]
      linarith
    · have := (hf z).le_add h₀ (d := d * |z - v k|) fun i j => by
        rw [gameMatrix_eq, gameMatrix_eq]
        nlinarith [habs i j, neg_abs_le (z - v k), hdet i j]
      linarith
  -- If no numerator vanished at `v k`, then the value could not tend to zero there.
  rw [← coe_evalEvalRingHom, map_prod]
  by_contra hne
  rw [← ne_eq, Finset.prod_ne_zero_iff] at hne
  have hev (p : ℝ[X][Y]) : Continuous fun z => p.evalEval l z :=
    (p.map (evalRingHom l)).continuous.congr fun z => map_evalRingHom_eval l z p
  have hev' (p : ℝ[X][Y]) := tendsto_nhdsWithin_of_tendsto_nhds (s := {v k}ᶜ)
      ((hev p).tendsto (v k))
  have hfz : Filter.Tendsto f (𝓝[≠] (v k)) (𝓝 0) := by
    refine squeeze_zero_norm hlip (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have : Continuous fun z => d * |z - v k| := by fun_prop
    simpa using this.tendsto (v k)
  have hall : ∀ᶠ z in 𝓝[≠] (v k), ∀ e : E,
      f z * (denominator M e.val).evalEval l z - (numerator M e.val).evalEval l z ≠ 0 := by
    refine Filter.eventually_all.mpr fun e => Filter.Tendsto.eventually_ne
      ((hfz.mul (hev' _)).sub (hev' _)) ?_
    rw [zero_mul, zero_sub, neg_ne_zero]
    exact hne e (Finset.mem_univ e)
  obtain ⟨z, hz, hzk⟩ := (hall.and self_mem_nhdsWithin).exists
  obtain ⟨e, he, heq⟩ := (hf z).exists_mul_denominator_eq
  have hfz₀ : f z ≠ 0 := by
    rcases lt_or_gt_of_ne hzk with h | h
    · exact (hf₀ ▸ hstrict h).ne'
    · exact (hf₀ ▸ hstrict h).ne
  have heN : numerator M e ≠ 0 := fun h₀ => mul_ne_zero hfz₀ he (by
    rw [heq, ← hN, h₀, evalEval_zero])
  refine hz ⟨e, heN⟩ ?_
  rw [hN, hD, heq, sub_self]

end

end GameTheoryLib.StochasticValue
