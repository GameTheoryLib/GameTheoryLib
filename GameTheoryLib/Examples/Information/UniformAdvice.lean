module

public import GameTheoryLib.Information.Communication.UniformCheapTalk

import GameTheoryLib.Information.Communication.UniformBinCount
import Mathlib.Tactic.NormNum

/-!
# Biased advice from a uniform source

The sender wants the state plus one eighth. The lower quarter of the source
interval induces action one eighth and the rest induces five eighths. At bias
one quarter the lower bin would collapse.
-/

namespace GameTheoryLib.Examples.UniformAdvice

public section

open SenderReceiverGame SenderReceiverGame.IntervalPartition

/-- Two positive-length bins at bias one eighth. -/
@[expose]
noncomputable def bins : IntervalPartition 2 :=
  uniformPartition (b := 1 / 8) (by decide) (by norm_num)

/-- A sender at the interior cut uses the lower message. -/
theorem encode_quarter : bins.encode (1 / 4) = 0 := by
  apply bins.encode_eq
  norm_num [bins, bin, uniformPartition, uniformCut]

/-- At the center of the source interval the sender uses the upper message. -/
theorem encode_half : bins.encode (1 / 2) = 1 := by
  apply bins.encode_eq
  norm_num [bins, bin, uniformPartition, uniformCut]

/-- The decoder's two actions. -/
theorem replies : bins.midpoint 0 = 1 / 8 ∧ bins.midpoint 1 = 5 / 8 := by
  norm_num [bins, IntervalPartition.midpoint, uniformPartition, uniformCut]

/-- Both policies are optimal against arbitrary unilateral Markov deviations. -/
theorem equilibrium :
    (quadratic id (1 / 8 : ℝ)).IsKernelCheapTalkEquilibrium uniformPrior bins.encoder
      (decoder bins.midpoint) 0 0 :=
  uniformPartition_equilibrium (n := 2) (by decide) (by norm_num)

private theorem loss_eq : bins.distortion = 7 / 192 := by
  rw [(hasIndifferentCuts_of_equilibrium equilibrium).distortion_eq]
  norm_num

/-- The receiver incurs less loss than the one-bin benchmark of one twelfth. -/
theorem receiverRisk_eq :
    kernelRisk uniformPrior bins.encoder (decoder bins.midpoint) 0
      (quadratic id (1 / 8 : ℝ)).receiverPayoff = ENNReal.ofReal (7 / 192) := by
  rw [receiverRisk_midpoint, loss_eq]

/-- The sender incurs an additional one sixty-fourth of expected loss. -/
theorem senderRisk_eq :
    kernelRisk uniformPrior bins.encoder (decoder bins.midpoint) 0
      (quadratic id (1 / 8 : ℝ)).senderPayoff = ENNReal.ofReal (5 / 96) := by
  rw [senderRisk_midpoint, loss_eq]
  norm_num

/-- At the critical bias two positive-length bins are impossible. -/
theorem no_two_bins_at_quarter :
    ¬ ∃ (P : IntervalPartition 2) (g : Fin 2 → ℝ),
      (quadratic id (1 / 4 : ℝ)).IsKernelCheapTalkEquilibrium uniformPrior P.encoder
        (decoder g) 0 0 := by
  rw [exists_two_bin_equilibrium_iff]
  norm_num

end

end GameTheoryLib.Examples.UniformAdvice
