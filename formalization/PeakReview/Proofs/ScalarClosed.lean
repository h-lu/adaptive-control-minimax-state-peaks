module

public import PeakReview.Proofs.ScalarResult
public import PeakReview.Proofs.PivotProof
public import PeakReview.Proofs.TableProof

/-! Clipped and damped gains with both finite antecedents proved in the kernel. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

theorem ratio : Claim.ratio := ratio_of_trees Sparse.Pack.Quartic.pivotTrees
theorem gains : Claim.gains :=
  gains_of_tables Sparse.Pack.Quartic.pivotTrees Sparse.Pack.Table.positiveTable

