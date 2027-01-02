module

public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Field

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Limits of finitely supported probability distributions

On a fixed finite face of the simplex it suffices to check the individual weights.
On a finite type we can approximate any distribution by strictly positive ones
with prescribed first-order rates at its zero coordinates.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Filter Topology

variable {X I : Type*} {l : Filter I}

/-- Coordinate convergence suffices when all distributions are supported on the
same finite set, even if the ambient type is infinite. -/
theorem tendsto_of_tendsto_weights_of_support_subset {R : Type*} [Ring R]
    [PartialOrder R] [IsStrictOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {s : Finset X} {f : I → StdSimplex R X} {p : StdSimplex R X}
    (hf : ∀ i, (f i).weights.support ⊆ s) (hp : p.weights.support ⊆ s)
    (h : ∀ x, Tendsto (fun i => (f i).weights x) l (𝓝 (p.weights x))) :
    Tendsto f l (𝓝 p) := by
  let e : s → X := Subtype.val
  have lift (q : StdSimplex R X) (hq : q.weights.support ⊆ s) :
      ∃ r : StdSimplex R s, r.map e = q := by
    refine (StdSimplex.mem_range_map_iff e q).mpr fun x hx => ?_
    exact Finsupp.notMem_support_iff.mp fun hx' => hx ⟨⟨x, hq hx'⟩, rfl⟩
  choose g hg using fun i => lift (f i) (hf i)
  obtain ⟨r, hr⟩ := lift p hp
  have hg' : Tendsto g l (𝓝 r) := by
    refine (StdSimplex.isEmbedding_toFun_comp_weights R s).tendsto_nhds_iff.mpr
      (tendsto_pi_nhds.mpr fun x => ?_)
    have he : Function.Injective e := Subtype.val_injective
    simpa only [Function.comp_apply, ← hg, ← hr, StdSimplex.weights_map,
      Finsupp.mapDomain_apply_of_injective he] using h (e x)
  simpa only [Function.comp_def, hg, hr] using
    ((StdSimplex.continuous_map R e).tendsto r).comp hg'

/-- Approximate a lottery by positive lotteries. At each zero coordinate the
weight divided by the perturbation size tends to the given nonnegative rate.
A second-order term keeps even coordinates with rate zero strictly positive. -/
theorem exists_tendsto_pos_weights {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
    [Finite X] (p : StdSimplex K X)
    (r : X → K) (hr : ∀ x, 0 ≤ r x) {t : I → K} (ht : ∀ i, 0 < t i)
    (hzero : Tendsto t l (𝓝 0)) :
    ∃ f : I → {q : StdSimplex K X // ∀ x, 0 < q.weights x},
      Tendsto (fun i => (f i).val) l (𝓝 p) ∧
      ∀ x, p.weights x = 0 →
        Tendsto (fun i => (f i).val.weights x / t i) l (𝓝 (r x)) := by
  let := Fintype.ofFinite X
  let := p.nonempty
  let w (i : I) (x : X) := p.weights x + t i * (r x + t i)
  let d (i : I) := ∑ x, w i x
  have hw (i : I) (x : X) : 0 < w i x :=
    add_pos_of_nonneg_of_pos (p.weights_nonneg x)
      (mul_pos (ht i) (add_pos_of_nonneg_of_pos (hr x) (ht i)))
  have hd (i : I) : 0 < d i := Finset.sum_pos (fun x _ => hw i x) Finset.univ_nonempty
  have hlim (x : X) : Tendsto (fun i => w i x) l (𝓝 (p.weights x)) := by
    simpa [w] using (hzero.mul (hzero.const_add (r x))).const_add (p.weights x)
  have hsum : Tendsto d l (𝓝 1) := by
    simpa [d] using tendsto_finsetSum Finset.univ (fun x _ => hlim x)
  have hrow (i : I) : ∃ q : StdSimplex K X, ∀ x, q.weights x = w i x / d i := by
    have hh : (fun x => w i x / d i) ∈ Set.range (fun q : StdSimplex K X => ⇑q.weights) := by
      rw [StdSimplex.range_toFun_comp_weights]
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun x => (div_pos (hw i x) (hd i)).le, by rw [← Finset.sum_div, div_self (hd i).ne']⟩
    obtain ⟨q, hq⟩ := hh
    exact ⟨q, congrFun hq⟩
  choose q hq using hrow
  refine ⟨fun i => ⟨q i, fun x => (hq i x).symm ▸ div_pos (hw i x) (hd i)⟩, ?_, ?_⟩
  · refine (StdSimplex.isEmbedding_toFun_comp_weights K X).tendsto_nhds_iff.mpr
      (tendsto_pi_nhds.mpr fun x => ?_)
    simp only [Function.comp_def, hq]
    simpa [Pi.div_def] using (hlim x).div hsum one_ne_zero
  · intro x hx
    have he (i : I) : (q i).weights x / t i = (r x + t i) / d i := by
      rw [hq, show w i x = t i * (r x + t i) by simp [w, hx]]
      rw [div_right_comm, mul_div_cancel_left₀ _ (ht i).ne']
    simp only [he]
    simpa [Pi.div_def] using (hzero.const_add (r x)).div hsum one_ne_zero

end

end GameTheoryLib.MathlibExtras
