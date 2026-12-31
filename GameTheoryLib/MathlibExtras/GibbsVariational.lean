module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

import Mathlib.Tactic.Linarith

/-!
# The Gibbs variational principle for probability measures

Let `ρ` be a reference probability measure and `f` a payoff function. The Gibbs measure
`ρ.tilted f` has the density `exp f / ∫ exp f ∂ρ` with respect to `ρ`. Among all probability
measures `ν`, it is the only maximizer of the average payoff `∫ f ∂ν` minus the Kullback–Leibler
divergence of `ν` from `ρ`. The maximum is `log (∫ exp f ∂ρ)`.
-/

namespace GameTheoryLib.MathlibExtras

public section

open InformationTheory MeasureTheory Real

variable {X : Type*} [MeasurableSpace X] {ρ ν : Measure X} [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure ν] {f : X → ℝ}

/-- The payoff minus the divergence from `ρ` is a constant minus the divergence from the Gibbs
measure. -/
theorem integral_sub_toReal_klDiv (hν : klDiv ν ρ ≠ ⊤) (hf : Integrable f ν)
    (hexp : Integrable (fun x => exp (f x)) ρ) :
    ∫ x, f x ∂ν - (klDiv ν ρ).toReal =
      log (∫ x, exp (f x) ∂ρ) - (klDiv ν (ρ.tilted f)).toReal := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hν
  have := isProbabilityMeasure_tilted hexp
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    toReal_klDiv_of_measure_eq (hac.trans (absolutelyContinuous_tilted hexp)) (by simp),
    integral_llr_tilted_right hac hf hexp hint]
  ring

/-- The Gibbs variational principle: the payoff minus the divergence from `ρ` is at most
`log (∫ exp f ∂ρ)`. -/
theorem integral_sub_toReal_klDiv_le (hν : klDiv ν ρ ≠ ⊤) (hf : Integrable f ν)
    (hexp : Integrable (fun x => exp (f x)) ρ) :
    ∫ x, f x ∂ν - (klDiv ν ρ).toReal ≤ log (∫ x, exp (f x) ∂ρ) := by
  rw [integral_sub_toReal_klDiv hν hf hexp]
  exact sub_le_self _ ENNReal.toReal_nonneg

/-- Only the Gibbs measure reaches the maximum in the Gibbs variational principle. -/
theorem eq_tilted_of_le (hν : klDiv ν ρ ≠ ⊤) (hf : Integrable f ν)
    (hexp : Integrable (fun x => exp (f x)) ρ)
    (h : log (∫ x, exp (f x) ∂ρ) ≤ ∫ x, f x ∂ν - (klDiv ν ρ).toReal) : ν = ρ.tilted f := by
  have := isProbabilityMeasure_tilted hexp
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hν
  rw [integral_sub_toReal_klDiv hν hf hexp] at h
  have h₀ : (klDiv ν (ρ.tilted f)).toReal = 0 :=
    le_antisymm (by linarith) ENNReal.toReal_nonneg
  refine klDiv_eq_zero_iff.mp ((ENNReal.toReal_eq_zero_iff _).mp h₀ |>.resolve_right ?_)
  exact klDiv_ne_top (hac.trans (absolutelyContinuous_tilted hexp))
    (integrable_llr_tilted_right hac hf hint hexp)

omit [IsProbabilityMeasure ν] in
/-- If the payoff is integrable for the Gibbs measure, then this measure has a finite divergence
from `ρ`. -/
theorem klDiv_tilted_ne_top (hf : Integrable f (ρ.tilted f))
    (hexp : Integrable (fun x => exp (f x)) ρ) : klDiv (ρ.tilted f) ρ ≠ ⊤ := by
  have := isProbabilityMeasure_tilted hexp
  have hm : AEMeasurable f ρ := aemeasurable_of_aemeasurable_exp hexp.1.aemeasurable
  refine klDiv_ne_top (tilted_absolutelyContinuous ρ f) ?_
  have h : llr (ρ.tilted f) ρ =ᵐ[ρ] fun x => f x - log (∫ x, exp (f x) ∂ρ) := by
    filter_upwards [llr_tilted_left .rfl hexp hm, llr_self ρ] with x hx hx'
    simpa [hx'] using hx
  exact (hf.sub (integrable_const _)).congr ((tilted_absolutelyContinuous ρ f).ae_le h.symm)

omit [IsProbabilityMeasure ν] in
/-- The Gibbs measure reaches the maximum in the Gibbs variational principle. -/
theorem integral_tilted_sub_toReal_klDiv (hf : Integrable f (ρ.tilted f))
    (hexp : Integrable (fun x => exp (f x)) ρ) :
    ∫ x, f x ∂(ρ.tilted f) - (klDiv (ρ.tilted f) ρ).toReal = log (∫ x, exp (f x) ∂ρ) := by
  have := isProbabilityMeasure_tilted hexp
  rw [integral_sub_toReal_klDiv (klDiv_tilted_ne_top hf hexp) hf hexp, klDiv_self]
  simp

end

end GameTheoryLib.MathlibExtras
