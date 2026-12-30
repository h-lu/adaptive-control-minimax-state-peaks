module

public import PeakReview.Proofs.Finish
public import PeakReview.Proofs.Group

/-! Lower bounds before and after grouping. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem dimension : Claim.dimension := by
  intro n hn D hD
  refine ⟨?_,fun k hk hkn => gamma_group k hk hkn hD,gamma_lower hn hD,
    fun E he => gamma_mono n he⟩
  refine le_iInf fun K => ?_
  obtain ⟨A,w,ha,hw,_,ht⟩ := gaussianCompletion n hn D hD K
  exact (ENNReal.ofReal_le_ofReal ht).trans (state_le_allCost ha hw (n+1))

