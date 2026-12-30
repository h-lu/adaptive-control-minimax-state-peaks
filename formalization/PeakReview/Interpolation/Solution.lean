module

public import PeakReview.Proofs.SectionLeaves

/-! Interpolation of the same certified multipliers to the given real response pair. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Restore the same real point after interpolation in y,x, the sign of s,
and q. The auxiliary retrieved here must match the leaf's column. -/
theorem Target.interpolate :
  ∀ z root s m w, sectionDomain z w → coveredSection z root w →
    positiveLast s → represents s w.base → sectionLeaf z root s m = true →
    (m.alternate = true → z.allowAlt = true) ∧ 0 < m.dDen ∧ 0 < m.zDen ∧ 0 ≤ m.zNum ∧
    ∃ g, sectionAux z w m.column = some g ∧
      0 ≤ 2*w.k*w.p * sectionGap z w m.alternate +
        ((m.dNum : ℝ)/m.dDen) * transferZero z w + ((m.zNum : ℝ)/m.zDen) * g := by
  exact Proof.Plane.Zone.interpolate
