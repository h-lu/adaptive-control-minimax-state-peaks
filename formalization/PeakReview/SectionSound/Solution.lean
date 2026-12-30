module

public import PeakReview.Proofs.SectionEntry
public import PeakReview.Proofs.SecAll

/-! Real base coverage and soundness for the section certificates. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Covers every real base and response, including ties, vanishing interval
lengths and the faces of cells removed by clipping. -/
theorem Target.sectionEntry :
  ∀ z w, sectionDomain z w →
    ∃ root ∈ sectionRoots z, coveredSection z root w := by
  exact Proof.Plane.Zone.sectionEntry

/-- D.4, interpolation on any child. The same multiplier pair must work
simultaneously for all signs, endpoints and monomials in this leaf. -/
theorem Target.sectionLocal :
  ∀ z root s m w, sectionDomain z w → coveredSection z root w →
    positiveLast s → represents s w.base → sectionLeaf z root s m = true →
      0 ≤ sectionGap z w m.alternate := by
  exact Proof.Plane.Zone.sectionLocal

/-- The split test and both children transfer the verified leaf inequality
to the initial simplex. No assumption on the source of the multipliers. -/
theorem Target.sectionSound :
  ∀ z root w, sectionDomain z w → coveredSection z root w →
    ∀ proof, checkSection z root 8 root.vertices proof = true → sectionGoal z w := by
  exact Proof.Plane.Zone.sectionSound

/-- (D.2), first proved on k > 0. A separate limit is needed at k = 0. -/
theorem Target.sectionPositive :
  ∀ z w, sectionDomain z w → sectionGoal z w := by
  exact Proof.Plane.Zone.positive Proof.Sparse.Pack.Section.sectionTrees
