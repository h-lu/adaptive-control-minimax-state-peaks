module

public import PeakReview.Proofs.GridT00.Part004
public import PeakReview.Proofs.GridT01.Part001
public import PeakReview.Proofs.GridT02.Part002
public import PeakReview.Proofs.GridT03.Part000
public import PeakReview.Proofs.GridT04.Part005
public import PeakReview.Proofs.GridT05.Part001
public import PeakReview.Proofs.GridT06.Part002
public import PeakReview.Proofs.GridT07.Part000

/-! All eight sign orientations for the first of the four terminal domains. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem smallCheck (i : Fin 32) (hi : i.val / 8 = 0) :
    verifyTree (termNode i) 144 (termRoot i) = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact GridCalc.T00Check.checked
  · exact GridCalc.T01Check.checked
  · exact GridCalc.T02Check.checked
  · exact GridCalc.T03Check.checked
  · exact GridCalc.T04Check.checked
  · exact GridCalc.T05Check.checked
  · exact GridCalc.T06Check.checked
  exact GridCalc.T07Check.checked

