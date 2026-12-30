module

public import GameTheoryLib.NormalForm.ZeroSum.MixedStrategy
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.ZeroSum.Minimax
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The value of a matrix game as a ratio of determinants

An optimal mixture of the minimizing player solves linear inequalities. If as many of them as
possible hold with equality, then these equalities determine the mixture and the value. By Cramer's
rule the value is a ratio of two determinants, chosen from finitely many pairs. The entries of the
matrices are entries of the game, zeros and signs. So if the costs are polynomials in some
parameters, then the value is piecewise a rational function of them.

Shapley and Snow (1950) choose a square submatrix of the game instead. The version here needs the
optimal mixtures of one player only.
-/

namespace GameTheoryLib

public section

open Convexity Matrix

namespace MatrixGame

variable {U W : Type*} [Fintype U] [Fintype W]

/-- The number `v` is the value of the cost matrix `M`: the row player has a mixture that costs at
most `v` against every column, and the column player has one that yields at least `v` against
every row. -/
@[expose]
def IsValue (M : Matrix U W ℝ) (v : ℝ) : Prop :=
  (∃ x : U → ℝ, (∀ u, 0 ≤ x u) ∧ ∑ u, x u = 1 ∧ ∀ w, ∑ u, x u * M u w ≤ v) ∧
    ∃ y : W → ℝ, (∀ w, 0 ≤ y w) ∧ ∑ w, y w = 1 ∧ ∀ u, v ≤ ∑ w, M u w * y w

variable {M M' : Matrix U W ℝ} {v v' : ℝ}

/-- What the column player can secure is at most what the row player can secure, also for costs
that differ by a constant. -/
private theorem le_of_guarantees {d : ℝ} {x : U → ℝ} (hx : ∀ u, 0 ≤ x u) (hx₁ : ∑ u, x u = 1)
    (hxv : ∀ w, ∑ u, x u * M' u w ≤ v') {y : W → ℝ} (hy : ∀ w, 0 ≤ y w) (hy₁ : ∑ w, y w = 1)
    (hyv : ∀ u, v ≤ ∑ w, M u w * y w) (hM : ∀ u w, M u w ≤ M' u w + d) : v ≤ v' + d :=
  calc v = ∑ u, x u * v := by rw [← Finset.sum_mul, hx₁, one_mul]
    _ ≤ ∑ u, x u * ∑ w, (M' u w + d) * y w := by
        gcongr with u _
        · exact hx u
        · exact (hyv u).trans (Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_right (hM u w) (hy w))
    _ = ∑ w, (∑ u, x u * M' u w) * y w + d := by
        simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hy₁, mul_add, mul_one,
          ← Finset.sum_mul, hx₁, one_mul]
        rw [add_left_inj]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ ≤ ∑ w, v' * y w + d := by
        gcongr with w _
        · exact hy w
        · exact hxv w
    _ = v' + d := by rw [← Finset.mul_sum, hy₁, mul_one]

/-- The value changes by at most the largest change of a cost. -/
theorem IsValue.le_add (h : IsValue M v) (h' : IsValue M' v') {d : ℝ}
    (hM : ∀ u w, M u w ≤ M' u w + d) : v ≤ v' + d := by
  obtain ⟨-, y, hy, hy₁, hyv⟩ := h
  obtain ⟨⟨x, hx, hx₁, hxv⟩, -⟩ := h'
  exact le_of_guarantees hx hx₁ hxv hy hy₁ hyv hM

/-- A matrix has at most one value. -/
theorem IsValue.unique (h : IsValue M v) (h' : IsValue M v') : v = v' :=
  le_antisymm (by simpa using h.le_add h' (d := 0) (by simp))
    (by simpa using h'.le_add h (d := 0) (by simp))

/-- The expected cost at a mixed saddle point is the value. -/
theorem isValue_of_isSaddlePoint {G : ZeroSumGame U W ℝ} {p : MixedStrategy U}
    {q : MixedStrategy W} (h : G.mixedExtension.IsSaddlePoint p q) :
    IsValue G.cost (G.expectedCost p q) := by
  refine ⟨⟨p.weights, fun u => p.nonneg u, ?_, fun w => ?_⟩,
    q.weights, fun w => q.nonneg w, ?_, fun u => ?_⟩
  · simp
  · have := h p (.single w)
    rw [ZeroSumGame.mixedExtension_cost, ZeroSumGame.mixedExtension_cost,
      ZeroSumGame.expectedCost_eq_iConvexComb_right, iConvexComb_single,
      MathlibExtras.iConvexComb_eq_univ_sum] at this
    exact this
  · simp
  · have := h (.single u) q
    rw [ZeroSumGame.mixedExtension_cost, ZeroSumGame.mixedExtension_cost,
      ZeroSumGame.expectedCost.eq_def G (.single u), iConvexComb_single,
      MathlibExtras.iConvexComb_eq_univ_sum] at this
    exact this.trans_eq (Finset.sum_congr rfl fun w _ => mul_comm _ _)

/-- Von Neumann's theorem: every matrix has a value. -/
theorem exists_isValue [Nonempty U] [Nonempty W] (M : Matrix U W ℝ) : ∃ v, IsValue M v :=
  let ⟨_, _, h⟩ := ZeroSumGame.exists_mixed_saddlePoint ⟨M⟩
  ⟨_, isValue_of_isSaddlePoint h⟩

/-- The value scales with nonnegative factors. -/
theorem IsValue.const_mul (h : IsValue M v) {c : ℝ} (hc : 0 ≤ c) :
    IsValue (fun u w => c * M u w) (c * v) := by
  obtain ⟨⟨x, hx, hx₁, hxv⟩, y, hy, hy₁, hyv⟩ := h
  refine ⟨⟨x, hx, hx₁, fun w => ?_⟩, y, hy, hy₁, fun u => ?_⟩
  · simpa only [Finset.mul_sum, mul_left_comm] using mul_le_mul_of_nonneg_left (hxv w) hc
  · simpa only [Finset.mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left (hyv u) hc

/-! ### Linear equations for an optimal mixture -/

section Equations

variable {R : Type*} [CommRing R] [DecidableEq U]

/-- The equations that can determine an optimal mixture `x` and the value `v`. A column `w` is
indifferent, `∑ u, x u * M u w - v = 0`, a row is not used, `x u = 0`, and the total is one. -/
@[expose]
def equations (M : Matrix U W R) : Matrix (W ⊕ U ⊕ Unit) (U ⊕ Unit) R
  | .inl w, .inl u => M u w
  | .inl _, .inr _ => -1
  | .inr (.inl u'), .inl u => if u' = u then 1 else 0
  | .inr (.inl _), .inr _ => 0
  | .inr (.inr _), .inl _ => 1
  | .inr (.inr _), .inr _ => 0

/-- The right-hand side of the equations. -/
@[expose]
def total : W ⊕ U ⊕ Unit → R
  | .inr (.inr _) => 1
  | _ => 0

/-- The numerator of the value for a choice `e` of equations. -/
@[expose]
def numerator (M : Matrix U W R) (e : U ⊕ Unit → W ⊕ U ⊕ Unit) : R :=
  (((equations M).submatrix e id).updateCol (.inr ()) (total ∘ e)).det

/-- The denominator of the value for a choice `e` of equations. -/
@[expose]
def denominator (M : Matrix U W R) (e : U ⊕ Unit → W ⊕ U ⊕ Unit) : R :=
  ((equations M).submatrix e id).det

omit [Fintype W] in
/-- Ring homomorphisms act on the entries. -/
theorem map_numerator {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix U W R)
    (e : U ⊕ Unit → W ⊕ U ⊕ Unit) : f (numerator M e) = numerator (M.map f) e := by
  rw [numerator, numerator, RingHom.map_det]
  congr 1
  ext i j
  rcases j with j | ⟨⟩ <;> rcases h : e i with w | u | _ <;>
    simp [equations, total, h, apply_ite f]

omit [Fintype W] in
/-- Ring homomorphisms act on the entries. -/
theorem map_denominator {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix U W R)
    (e : U ⊕ Unit → W ⊕ U ⊕ Unit) : f (denominator M e) = denominator (M.map f) e := by
  rw [denominator, denominator, RingHom.map_det]
  congr 1
  ext i j
  rcases j with j | ⟨⟩ <;> rcases h : e i with w | u | _ <;>
    simp [equations, h, apply_ite f]

end Equations

/-- A matrix with trivial kernel has a square submatrix with nonzero determinant. -/
private theorem exists_submatrix_det_ne_zero {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : ∀ z, A *ᵥ z = 0 → z = 0) :
    ∃ e : n → m, (A.submatrix e id).det ≠ 0 := by
  have hspan : Submodule.span ℝ (Set.range A.row) = ⊤ := by
    by_contra h
    obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr h)
      inferInstance
    refine hf (LinearMap.pi_ext' fun j => ?_)
    have hz := hA (fun j => f (Pi.single j 1)) (funext fun i => ?_)
    · ext
      simpa using congrFun hz j
    · have hi : f (A.row i) = 0 := by
        have : f (A.row i) ∈ (Submodule.span ℝ (Set.range A.row)).map f :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
        rwa [hker, Submodule.mem_bot] at this
      rw [LinearMap.pi_apply_eq_sum_univ f] at hi
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hi
      exact congrArg (fun g => A i j * f g) (funext fun k => by simp [Pi.single_apply, eq_comm])
  obtain ⟨κ, a, -, hs, hli⟩ := exists_linearIndependent' ℝ A.row
  rw [hspan] at hs
  let b := Module.Basis.mk hli hs.ge
  let e : κ ≃ n := b.indexEquiv (Pi.basisFun ℝ n)
  refine ⟨a ∘ e.symm, fun h => ?_⟩
  have hli' : LinearIndependent ℝ (A.submatrix (a ∘ e.symm) id).row :=
    hli.comp _ e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (linearIndependent_row_iff_isUnit.mp hli')).ne_zero h

/-- Moving along a direction that keeps the equalities, one reaches a further equality or can move
on forever. -/
private theorem exists_step {ι : Type*} [Finite ι] {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i = 0 → b i = 0) :
    ∃ t > 0, (∀ i, 0 ≤ a i + t * b i) ∧ ((∃ i, b i < 0) → ∃ i, a i ≠ 0 ∧ a i + t * b i = 0) := by
  by_cases h : ∃ i, b i < 0
  · obtain ⟨i₀, hi₀⟩ := h
    have : Nonempty {i // b i < 0} := ⟨⟨i₀, hi₀⟩⟩
    obtain ⟨⟨i, hi⟩, hmin⟩ := Finite.exists_min fun i : {i // b i < 0} => a i / -b i
    have hai : 0 < a i := (ha i).lt_of_ne' fun h => hi.ne (hab i h)
    refine ⟨a i / -b i, div_pos hai (neg_pos.mpr hi), fun j => ?_, fun _ => ⟨i, hai.ne', ?_⟩⟩
    · rcases lt_or_ge (b j) 0 with hj | hj
      · have := (le_div_iff₀ (neg_pos.mpr hj)).mp (hmin ⟨j, hj⟩)
        dsimp only at this
        linarith
      · exact add_nonneg (ha j) (mul_nonneg (div_nonneg (ha i) (neg_pos.mpr hi).le) hj)
    · have := hi.ne
      field_simp
      ring
  · push Not at h
    exact ⟨1, one_pos, fun i => add_nonneg (ha i) (mul_nonneg zero_le_one (h i)),
      fun ⟨i, hi⟩ => absurd hi (h i).not_gt⟩

/-- The slack of a column or of a row weight. -/
private def slack (M : Matrix U W ℝ) (x : U → ℝ) (v : ℝ) : W ⊕ U → ℝ
  | .inl w => v - ∑ u, x u * M u w
  | .inr u => x u

/-- **The value of a matrix game is a ratio of determinants.** For some choice of equations the
denominator is nonzero, and the value times the denominator is the numerator. There are finitely
many choices, and they do not depend on the costs.

Reference: Shapley & Snow, *Basic Solutions of Discrete Games* (1950), for a submatrix of the
game. -/
theorem IsValue.exists_mul_denominator_eq [DecidableEq U] (h : IsValue M v) :
    ∃ e, denominator M e ≠ 0 ∧ v * denominator M e = numerator M e := by
  obtain ⟨hx, y, hy, hy₁, hyv⟩ := h
  -- Take an optimal mixture with as many equalities as possible.
  let O : Set (U → ℝ) := {x | (∀ r, 0 ≤ slack M x v r) ∧ ∑ u, x u = 1}
  have hO : O.Nonempty := by
    obtain ⟨x, hx, hx₁, hxv⟩ := hx
    refine ⟨x, ?_, hx₁⟩
    rintro (w | u)
    exacts [sub_nonneg.mpr (hxv w), hx u]
  let N (x : U → ℝ) : ℕ := {r | slack M x v r = 0}.ncard
  have hbdd : BddAbove (N '' O) :=
    ⟨Nat.card (W ⊕ U), by rintro _ ⟨x, -, rfl⟩; exact Set.ncard_le_card _⟩
  obtain ⟨x, hxO, hmax⟩ : ∃ x ∈ O, ∀ x' ∈ O, N x' ≤ N x := by
    obtain ⟨x, hx, hN⟩ := Nat.sSup_mem (hO.image N) hbdd
    exact ⟨x, hx, fun x' hx' => hN ▸ le_csSup hbdd ⟨x', hx', rfl⟩⟩
  let z : U ⊕ Unit → ℝ := Sum.elim x fun _ => v
  let T : Set (W ⊕ U ⊕ Unit) := {r | (equations M *ᵥ z) r = total r}
  have hrow (d : U ⊕ Unit → ℝ) (r : W ⊕ U) :
      (equations M *ᵥ d) (r.elim .inl fun u => .inr (.inl u)) =
        r.elim (fun _ => -1) (fun _ => 1) * slack M (d ∘ .inl) (d (.inr ())) r := by
    rcases r with w | u
    · simp [mulVec, dotProduct, equations, slack, mul_comm, sub_eq_add_neg]
    · simp [mulVec, dotProduct, equations, slack]
  have hlast (d : U ⊕ Unit → ℝ) : (equations M *ᵥ d) (.inr (.inr ())) = ∑ u, d (.inl u) := by
    simp [mulVec, dotProduct, equations]
  have hsign (r : W ⊕ U) : r.elim (fun _ => (-1 : ℝ)) (fun _ => 1) ≠ 0 := by
    rcases r with _ | _ <;> simp
  have hT (r : W ⊕ U) (hr : slack M x v r = 0) :
      (r.elim .inl fun u => .inr (.inl u) : W ⊕ U ⊕ Unit) ∈ T := by
    change (equations M *ᵥ z) _ = _
    rw [hrow z r]
    rcases r with _ | _ <;> exact mul_eq_zero_of_right _ hr
  have hTlast : (.inr (.inr ()) : W ⊕ U ⊕ Unit) ∈ T := (hlast z).trans hxO.2
  -- The equalities determine the mixture and the value.
  have hker (d : U ⊕ Unit → ℝ) (hd : ∀ r ∈ T, (equations M *ᵥ d) r = 0)
      (hneg : d (.inr ()) ≤ 0) : d = 0 := by
    by_contra hd₀
    have hsum : ∑ u, d (.inl u) = 0 := (hlast d).symm.trans (hd _ hTlast)
    obtain ⟨t, ht, hge, hzero⟩ := exists_step hxO.1 fun r hr =>
      (mul_eq_zero.mp ((hrow d r).symm.trans (hd _ (hT r hr)))).resolve_left (hsign r)
    let x' : U → ℝ := fun u => x u + t * d (.inl u)
    have hs (r : W ⊕ U) : slack M x' (v + t * d (.inr ())) r =
        slack M x v r + t * slack M (d ∘ .inl) (d (.inr ())) r := by
      rcases r with w | u
      · simp only [slack, x', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
          Function.comp_apply]
        ring
      · rfl
    have hge' (r : W ⊕ U) : 0 ≤ slack M x' (v + t * d (.inr ())) r := (hs r).symm ▸ hge r
    have hx'₁ : ∑ u, x' u = 1 := by
      simp only [x', Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hxO.2, mul_zero, add_zero]
    have hval : v ≤ v + t * d (.inr ()) + 0 := le_of_guarantees (fun u => hge' (.inr u)) hx'₁
      (fun w => sub_nonneg.mp (hge' (.inl w))) hy hy₁ hyv fun _ _ => (add_zero _).ge
    have hd₁ : d (.inr ()) = 0 := by nlinarith
    have hv : v + t * d (.inr ()) = v := by rw [hd₁, mul_zero, add_zero]
    rw [hv] at hge' hs
    -- Some weight falls, so a new equality appears, against the choice of `x`.
    obtain ⟨u, hu⟩ : ∃ u, d (.inl u) < 0 := by
      by_contra! hall
      refine hd₀ (funext fun j => ?_)
      rcases j with u | ⟨⟩
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hall u).mp hsum u (Finset.mem_univ u)
      · exact hd₁
    obtain ⟨r, hr, hr₀⟩ := hzero ⟨.inr u, hu⟩
    refine (hmax x' ⟨hge', hx'₁⟩).not_gt (Set.ncard_lt_ncard ⟨fun r' hr' => ?_, fun hsub => ?_⟩)
    · have hr' : slack M x v r' = 0 := hr'
      change slack M x' v r' = 0
      rw [hs, hr', (mul_eq_zero.mp ((hrow d r').symm.trans (hd _ (hT r' hr')))).resolve_left
        (hsign r'), mul_zero, add_zero]
    · exact hr (hsub ((hs r).trans hr₀))
  obtain ⟨e, he⟩ := exists_submatrix_det_ne_zero ((equations M).submatrix (Subtype.val : T → _) id)
    fun d hd => by
      have hd' : ∀ r ∈ T, (equations M *ᵥ d) r = 0 := fun r hr => congrFun hd ⟨r, hr⟩
      rcases le_total (d (.inr ())) 0 with h | h
      · exact hker d hd' h
      · refine neg_eq_zero.mp (hker (-d) (fun r hr => ?_) (neg_nonpos.mpr h))
        rw [mulVec_neg, Pi.neg_apply, hd' r hr, neg_zero]
  refine ⟨fun i => (e i).val, he, ?_⟩
  -- Cramer's rule
  let A := (equations M).submatrix (fun i => (e i).val) id
  have hAz : A *ᵥ z = total ∘ fun i => (e i).val := funext fun i => (e i).property
  have hc := congrFun (A.cramer_eq_adjugate_mulVec (A *ᵥ z)) (.inr ())
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, cramer_apply, hAz] at hc
  exact (mul_comm v _).trans hc.symm

end MatrixGame

end

end GameTheoryLib
