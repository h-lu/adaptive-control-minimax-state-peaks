module

public import PeakReview.Proofs.SecConflicts

/-! The primitive capped split computes the frozen first-conflict argument, with the last allowed loss choice. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

def controlled : EdgeRule := fun z root s =>
  if z.family = .capped then
    if small root s then
      some (conflictEdge s (firstConflict ((evalForms z root z.allowAlt s).flatMap conflicts)))
    else none
  else some (longest s)

theorem controlled_valid : validRule controlled := by
  intro z root s ij h
  unfold controlled at h
  unfold sectionEdge
  split at h
  next he =>
    rw [ite_eq_left he]
    split at h
    next hs =>
      rw [← Option.some.inj h,← code_forms,List.flatMap_map]
      apply congrArg (conflictEdge s)
      apply congrArg firstConflict
      apply List.flatMap_congr
      intro r hr
      exact conflicts_eq (row_ok hs hr)
    contradiction
  next he => rw [ite_eq_right he]; exact Option.some.inj h

