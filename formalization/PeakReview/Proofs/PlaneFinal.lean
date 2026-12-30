module

public import PeakReview.Proofs.BoxResult
public import PeakReview.Proofs.MixedDone
public import PeakReview.Proofs.MiddleFull

/-! From all three real bounds to the named policies, the minimax identities, and both first-action equivalences. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

theorem switchBounds : Claim.switchBounds :=
  Blocks.switch_of_inputs Mesh.mixed Mesh.Normal.terminal

theorem largeSelection : Claim.largeSelection :=
  Blocks.large_of_trees Sparse.Pack.Section.sectionTrees

theorem completeSwitch : Claim.completeSwitch :=
  Blocks.complete switchBounds largeSelection

theorem branches : Claim.branches :=
  Blocks.branches boxCover switchBounds largeSelection

theorem storage : Claim.storage :=
  Blocks.store branches

theorem plane : Claim.plane :=
  plane_of_storage boxCover storage

theorem firstActions : Claim.firstActions :=
  first_of_storage storage
