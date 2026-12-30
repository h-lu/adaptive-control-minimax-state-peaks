module

public import PeakReview.Proofs.GridMixNode

/-! Four primitive mixed roots for the small Z, long V domain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace GridCalc


set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem mixed8 : verifyTree (StatePeaks.mixNode 8) 120 (StatePeaks.mixRoot 8) = true := by
  rw [← mix_verify]
  decide +kernel

theorem mixed9 : verifyTree (StatePeaks.mixNode 9) 120 (StatePeaks.mixRoot 9) = true := by
  rw [← mix_verify]
  decide +kernel

theorem mixed10 : verifyTree (StatePeaks.mixNode 10) 120 (StatePeaks.mixRoot 10) = true := by
  rw [← mix_verify]
  decide +kernel

theorem mixed11 : verifyTree (StatePeaks.mixNode 11) 120 (StatePeaks.mixRoot 11) = true := by
  rw [← mix_verify]
  decide +kernel

theorem mixLong (i : Fin 12) (hi : i.val / 4 = 2) :
    verifyTree (StatePeaks.mixNode i) 120 (StatePeaks.mixRoot i) = true := by
  have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact mixed8
  · exact mixed9
  · exact mixed10
  · exact mixed11

