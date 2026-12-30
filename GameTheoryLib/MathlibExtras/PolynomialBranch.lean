module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Limits of continuous branches of a polynomial equation

Let `v` be bounded and continuous on `(0, 1]`, and let `P (x, v x) = 0` for one nonzero polynomial
`P` in two variables. Then `v` has a limit at zero, and the distance to the limit is at most
`C * x ^ a` for some `a > 0`. The expansion of `v` in fractional powers of `x` would give more,
but it is not needed here.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Polynomial Set
open scoped Polynomial.Bivariate

private theorem evalEval_eq_sum (P : ℝ[X][Y]) (x y : ℝ) :
    P.evalEval x y = ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).eval x * y ^ i := by
  rw [← eval₂_evalRingHom, eval₂_eq_sum_range]
  rfl

private theorem continuous_evalEval (P : ℝ[X][Y]) :
    Continuous fun p : ℝ × ℝ => P.evalEval p.1 p.2 := by
  simp only [evalEval_eq_sum]
  exact continuous_finsetSum _ fun i _ =>
    ((P.coeff i).continuous.comp continuous_fst).mul (continuous_snd.pow i)

/-- The factors `x` can be cancelled. -/
private theorem exists_not_dvd {P : ℝ[X][Y]} (hP : P ≠ 0) :
    ∃ Q : ℝ[X][Y], Q.map (evalRingHom 0) ≠ 0 ∧
      ∀ x y : ℝ, x ≠ 0 → P.evalEval x y = 0 → Q.evalEval x y = 0 := by
  have hu : ¬ IsUnit (C X : ℝ[X][Y]) := isUnit_C.not.mpr not_isUnit_X
  obtain ⟨Q, hPQ, hdvd⟩ := (FiniteMultiplicity.of_not_isUnit hu hP).exists_eq_pow_mul_and_not_dvd
  refine ⟨Q, fun h => hdvd ?_, fun x y hx h => ?_⟩
  · refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => X_dvd_iff.mpr ?_
    have := congrArg (fun p => p.coeff i) h
    simpa [coeff_map, coeff_zero_eq_eval_zero] using this
  · rw [hPQ, ← coe_evalEvalRingHom, map_mul, map_pow] at h
    refine (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ?_)
    simpa using hx

/-- On a bounded set, a solution at `x` nearly solves the equation at zero. -/
private theorem exists_abs_eval_le (Q : ℝ[X][Y]) (B : ℝ) :
    ∃ K, ∀ x y : ℝ, x ∈ Ioc 0 1 → |y| ≤ B → Q.evalEval x y = 0 →
      |(Q.map (evalRingHom 0)).eval y| ≤ K * x := by
  obtain ⟨R, hR⟩ : C X ∣ Q - (Q.map (evalRingHom 0)).map C := by
    refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => X_dvd_iff.mpr ?_
    simp [coeff_map, coeff_zero_eq_eval_zero]
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-B) B) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn (continuous_evalEval R).continuousOn
  refine ⟨K, fun x y hx hy h => ?_⟩
  have h₁ := congrArg (evalEvalRingHom x y) hR
  rw [map_sub, map_mul] at h₁
  have h₂ : evalEvalRingHom x y ((Q.map (evalRingHom 0)).map C) =
      (Q.map (evalRingHom 0)).eval y := by
    rw [coe_evalEvalRingHom, ← eval₂_evalRingHom, eval₂_map]
    have : (evalRingHom x).comp C = RingHom.id ℝ := RingHom.ext fun _ => eval_C
    rw [this, eval₂_id]
  rw [h₂, coe_evalEvalRingHom, h, zero_sub] at h₁
  have h₃ : |(Q.map (evalRingHom 0)).eval y| = x * |R.evalEval x y| := by
    rw [← abs_neg, h₁, abs_mul, evalEval_C, eval_X, abs_of_pos hx.1]
  rw [h₃, mul_comm]
  exact mul_le_mul_of_nonneg_right (hK (x, y) ⟨⟨hx.1.le, hx.2⟩, abs_le.mp hy⟩) hx.1.le

/-- A small value of a polynomial forces a complex root nearby. -/
private theorem exists_root_near {p : ℝ[X]} (hp : p ≠ 0) (y : ℝ) (hroot : p.natDegree ≠ 0) :
    ∃ z ∈ (p.map (algebraMap ℝ ℂ)).roots,
      ‖(y : ℂ) - z‖ ^ p.natDegree ≤ |p.eval y| / |p.leadingCoeff| := by
  let P := p.map (algebraMap ℝ ℂ)
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = p.natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map]
  have hne : P.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hcard]
    exact Nat.pos_of_ne_zero hroot
  obtain ⟨z, hz, hmin⟩ := P.roots.toFinset.exists_min_image (fun z => ‖(y : ℂ) - z‖) hne
  refine ⟨z, Multiset.mem_toFinset.mp hz, ?_⟩
  have hlead : 0 < |p.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  rw [le_div_iff₀ hlead]
  have heval : |p.eval y| = |p.leadingCoeff| * (P.roots.map fun z => ‖(y : ℂ) - z‖).prod := by
    have h₁ : P.eval (y : ℂ) = ((p.eval y : ℝ) : ℂ) := by
      rw [eval_map]
      exact eval₂_at_apply (algebraMap ℝ ℂ) y
    have h₂ := congrArg norm (hsplit.eval_eq_prod_roots (y : ℂ))
    rw [h₁, Complex.norm_real, norm_mul] at h₂
    rw [← Real.norm_eq_abs, h₂]
    congr 1
    · simp [P]
    · exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).trans (by simp [Multiset.map_map])
  rw [heval, mul_comm]
  gcongr
  rw [← hcard, ← Multiset.prod_replicate, ← Multiset.map_const']
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
    fun w hw => hmin w (Multiset.mem_toFinset.mpr hw)

/-- **A bounded continuous branch of a polynomial equation converges at a power rate.** -/
theorem exists_abs_sub_le_mul_rpow {P : ℝ[X][Y]} (hP : P ≠ 0) {v : ℝ → ℝ} {B : ℝ}
    (hv : ContinuousOn v (Ioc 0 1)) (hB : ∀ x ∈ Ioc (0 : ℝ) 1, |v x| ≤ B)
    (h : ∀ x ∈ Ioc (0 : ℝ) 1, P.evalEval x (v x) = 0) :
    ∃ y C a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ x ∈ Ioc (0 : ℝ) 1, |v x - y| ≤ C * x ^ a := by
  obtain ⟨Q, hQ, hPQ⟩ := exists_not_dvd hP
  obtain ⟨K, hK⟩ := exists_abs_eval_le Q B
  set p := Q.map (evalRingHom 0)
  have hlead : 0 < |p.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hQ)
  have hsmall (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : |p.eval (v x)| ≤ |K| * x :=
    (hK x (v x) hx (hB x hx) (hPQ x _ hx.1.ne' (h x hx))).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) hx.1.le)
  have hm : p.natDegree ≠ 0 := by
    intro hm
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hm
    have hc₀ : 0 < |c| := abs_pos.mpr fun h₀ => hQ (by rw [← hc, h₀, C_0])
    let x := min 1 (|c| / (2 * (|K| + 1)))
    have hx : 0 < x := by positivity
    have h₁ := hsmall x ⟨hx, min_le_left _ _⟩
    rw [← hc, eval_C] at h₁
    have h₂ : x * (2 * (|K| + 1)) ≤ |c| := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [abs_nonneg K]
  let m := p.natDegree
  let D := |K| / |p.leadingCoeff|
  have hD : 0 ≤ D := by positivity
  let ρ (x : ℝ) : ℝ := (D * x) ^ (m : ℝ)⁻¹
  have hmpos : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
  let Z := (p.map (algebraMap ℝ ℂ)).roots.toFinset
  have hnear (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : ∃ z ∈ Z, ‖(v x : ℂ) - z‖ ≤ ρ x := by
    obtain ⟨z, hz, hle⟩ := exists_root_near hQ (v x) hm
    refine ⟨z, Multiset.mem_toFinset.mpr hz, ?_⟩
    rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (mul_nonneg hD hx.1.le) (by positivity),
      Real.rpow_natCast]
    refine hle.trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    exact hsmall x hx
  -- Close to zero, the branch stays near one root.
  obtain ⟨η, hη, hsep⟩ : ∃ η > (0 : ℝ), ∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → 2 * η ≤ dist z w := by
    by_cases hne : (Z.offDiag).Nonempty
    · obtain ⟨⟨z, w⟩, hzw, hmin⟩ := Z.offDiag.exists_min_image (fun p => dist p.1 p.2) hne
      have hzw' := Finset.mem_offDiag.mp hzw
      refine ⟨dist z w / 2, half_pos (dist_pos.mpr hzw'.2.2), fun z' hz' w' hw' hne' => ?_⟩
      have := hmin (z', w') (Finset.mem_offDiag.mpr ⟨hz', hw', hne'⟩)
      dsimp only at this
      linarith
    · refine ⟨1, one_pos, fun z hz w hw hzw => absurd ⟨(z, w), ?_⟩ hne⟩
      exact Finset.mem_offDiag.mpr ⟨hz, hw, hzw⟩
  obtain ⟨x₀, hx₀, hx₀₁, hρ⟩ : ∃ x₀ > (0 : ℝ), x₀ ≤ 1 ∧ ∀ x ∈ Ioc 0 x₀, ρ x < η := by
    have hc : Filter.Tendsto ρ (nhds 0) (nhds 0) := by
      have : Continuous ρ := by
        refine Continuous.rpow_const (by fun_prop) fun x => .inr hmpos.le
      simpa [ρ, Real.zero_rpow hmpos.ne'] using this.tendsto 0
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually_lt_const hη)
    refine ⟨min 1 (ε / 2), by positivity, min_le_left _ _, fun x hx => hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
    linarith [hx.2.trans (min_le_right _ _)]
  have hsub : Ioc 0 x₀ ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right hx₀₁
  obtain ⟨z, hz, hz₀⟩ := hnear x₀ ⟨hx₀, hx₀₁⟩
  have hbranch (x : ℝ) (hx : x ∈ Ioc 0 x₀) : ‖(v x : ℂ) - z‖ ≤ ρ x := by
    let V := ⋃ w ∈ Z.erase z, Metric.ball w η
    have hdisj : Disjoint (Metric.ball z η) V := by
      simp only [V, disjoint_iUnion_right]
      intro w hw
      have hw := Finset.mem_erase.mp hw
      exact Metric.ball_disjoint_ball ((two_mul η).symm.trans_le (hsep z hz w hw.2 hw.1.symm))
    have himage : (fun x => (v x : ℂ)) '' Ioc 0 x₀ ⊆ Metric.ball z η := by
      refine ((isPreconnected_Ioc).image _
        (Complex.continuous_ofReal.comp_continuousOn (hv.mono hsub))).subset_left_of_subset_union
        Metric.isOpen_ball (isOpen_biUnion fun _ _ => Metric.isOpen_ball) hdisj ?_
        ⟨v x₀, ⟨x₀, ⟨hx₀, le_rfl⟩, rfl⟩, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨w, hw, hle⟩ := hnear x (hsub hx)
        have hmem : (v x : ℂ) ∈ Metric.ball w η := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact hle.trans_lt (hρ x hx)
        by_cases hwz : w = z
        · exact .inl (hwz ▸ hmem)
        · exact .inr (mem_biUnion (Finset.mem_erase.mpr ⟨hwz, hw⟩) hmem)
      · rw [Metric.mem_ball, dist_eq_norm]
        exact hz₀.trans_lt (hρ x₀ ⟨hx₀, le_rfl⟩)
    have hxz := himage ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hle⟩ := hnear x (hsub hx)
    by_cases hwz : w = z
    · exact hwz ▸ hle
    · have h₁ := hsep z hz w hw (Ne.symm hwz)
      have h₂ := dist_triangle_left z w (v x : ℂ)
      rw [Metric.mem_ball] at hxz
      have h₃ : dist (v x : ℂ) w < η := by
        rw [dist_eq_norm]
        exact hle.trans_lt (hρ x hx)
      linarith
  have hreal (x : ℝ) : |v x - z.re| ≤ ‖(v x : ℂ) - z‖ := by
    simpa using Complex.abs_re_le_norm ((v x : ℂ) - z)
  refine ⟨z.re, max (D ^ (m : ℝ)⁻¹) ((B + |z.re|) / x₀ ^ (m : ℝ)⁻¹), (m : ℝ)⁻¹, hmpos,
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm), fun x hx => ?_⟩
  rcases le_or_gt x x₀ with hxx | hxx
  · refine ((hreal x).trans (hbranch x ⟨hx.1, hxx⟩)).trans ?_
    rw [show ρ x = D ^ (m : ℝ)⁻¹ * x ^ (m : ℝ)⁻¹ from Real.mul_rpow hD hx.1.le]
    gcongr
    · exact Real.rpow_nonneg hx.1.le _
    · exact le_max_left _ _
  · have hB₀ : 0 ≤ B + |z.re| := add_nonneg ((abs_nonneg _).trans (hB x hx)) (abs_nonneg _)
    calc |v x - z.re| ≤ B + |z.re| := (abs_sub _ _).trans (by gcongr; exact hB x hx)
      _ = (B + |z.re|) / x₀ ^ (m : ℝ)⁻¹ * x₀ ^ (m : ℝ)⁻¹ :=
          (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx₀ _).ne').symm
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _

end

end GameTheoryLib.MathlibExtras
