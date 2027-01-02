module

public import GameTheoryLib.Information.Experiments.Defs
public import GameTheoryLib.MathlibExtras.StdSimplexPMF
public import Mathlib.Probability.Kernel.Basic

/-!
# Discrete experiments as Markov kernels

On a countable discrete input space each experiment defines a Markov kernel.
For a finite discrete output space all Markov kernels arise this way.
-/

namespace GameTheoryLib.Experiment

public section

open MathlibExtras MeasureTheory ProbabilityTheory

variable {Θ Y : Type*} [MeasurableSpace Θ] [Countable Θ] [MeasurableSingletonClass Θ]
  [MeasurableSpace Y]

/-- Interpret the probability weights in each row as a measure. -/
@[expose]
noncomputable def toKernel (P : Experiment Θ Y) : Kernel Θ Y :=
  Kernel.ofFunOfCountable fun θ => (toPMF (P θ)).toMeasure

@[simp]
theorem toKernel_apply (P : Experiment Θ Y) (θ : Θ) :
    P.toKernel θ = (toPMF (P θ)).toMeasure := rfl

instance (P : Experiment Θ Y) : IsMarkovKernel P.toKernel :=
  ⟨fun θ => by rw [toKernel_apply]; infer_instance⟩

/-- Finite discrete outputs ensure that every row has a finite support. -/
theorem exists_toKernel_eq [Finite Y] [MeasurableSingletonClass Y] (κ : Kernel Θ Y)
    [IsMarkovKernel κ] : ∃ P : Experiment Θ Y, P.toKernel = κ := by
  choose P hP using fun θ => exists_toPMF_toMeasure_eq (κ θ)
  exact ⟨P, Kernel.ext fun θ => hP θ⟩

end

end GameTheoryLib.Experiment
