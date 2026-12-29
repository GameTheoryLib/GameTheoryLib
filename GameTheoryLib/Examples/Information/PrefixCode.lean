module

public import GameTheoryLib.MathlibExtras.SourceCoding

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A shortest code for three letters

A source draws the letters `0`, `1` and `2` with the probabilities `1/2`, `1/4` and `1/4`. The words
`0`, `10` and `11` need one and a half bits on average. This is the entropy, so no code that can be
read in only one way is shorter on average.
-/

namespace GameTheoryLib.Examples.PrefixCode

public section

open Convexity MathlibExtras Real InformationTheory

/-- The probabilities are `1/2`, `1/4` and `1/4`. -/
@[expose] noncomputable def source : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 4, 1 / 4]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    norm_num

/-- The likely letter has the short word. -/
@[expose] def word : Fin 3 → List Bool := ![[false], [true, false], [true, true]]

/-- The entropy is one and a half bits. -/
theorem entropy_source : entropy source = 3 / 2 * log 2 := by
  have h : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rw [entropy, iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  simp [source, h]
  ring

/-- The average length is one and a half. -/
theorem length_word : (source.iConvexComb fun a => ((word a).length : ℝ)) = 3 / 2 := by
  rw [iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  simp [source, word]
  norm_num

/-- No code that can be read in only one way has shorter words on average. -/
theorem length_word_le {word' : Fin 3 → List Bool} (hinj : Function.Injective word')
    (h : IsUniquelyDecodable (Set.range word')) :
    (source.iConvexComb fun a => ((word a).length : ℝ)) ≤
      source.iConvexComb fun a => ((word' a).length : ℝ) := by
  have h := Coding.entropy_le_iConvexComb_length_mul_log source hinj h
  rw [entropy_source, Fintype.card_bool, Nat.cast_two] at h
  rw [length_word]
  exact le_of_mul_le_mul_right h (log_pos one_lt_two)

/-- Sequences of the words can be read in only one way. -/
theorem isUniquelyDecodable_word : IsUniquelyDecodable (Set.range word) := by
  refine IsPrefixFree.isUniquelyDecodable ?_ ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    revert a b
    decide
  · rintro ⟨a, h⟩
    revert a
    decide

end

end GameTheoryLib.Examples.PrefixCode
