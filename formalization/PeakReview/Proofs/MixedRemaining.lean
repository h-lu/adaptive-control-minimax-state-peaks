module

public import PeakReview.Proofs.MixLong
public import PeakReview.Proofs.MixM1.Part0056
public import PeakReview.Proofs.MixM2.Part0051
public import PeakReview.Proofs.MixM3.Part0000
public import PeakReview.Proofs.MixM5.Part0014
public import PeakReview.Proofs.MixM6.Part0015
public import PeakReview.Proofs.MixM7.Part0000

/-! The four long-regressor checks and six sign pairs from the other two regions. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

def mixedOK (i : Fin 12) := verifyTree (mixNode i) 120 (mixRoot i) = true

theorem mixed_remaining (h₀ : mixedOK 0) (h₄ : mixedOK 4) : Claim.mixTrees := by
  intro i
  by_cases h : i.val/4 = 2
  · exact GridCalc.mixLong i h
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₀
  · exact Fast.M1.checked
  · exact Fast.M2.checked
  · exact Fast.M3.checked
  · exact h₄
  · exact Fast.M5.checked
  · exact Fast.M6.checked
  exact Fast.M7.checked

