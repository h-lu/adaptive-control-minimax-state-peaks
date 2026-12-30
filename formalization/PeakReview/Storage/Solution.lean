module

public import PeakReview.Proofs.PlaneFinal

/-! Bounded storage, peak attainment and the overlapping controller regimes. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Theorem 1.2 and Proposition 5.9. The named online controller is the witness.
The last clause is the bounded-storage version of functional centering. -/
theorem Target.storage :
  ∀ D : ℝ, 0 ≤ D →
    let K := online D (boundedStep D)
    K [0] = 0 ∧ retained D (boundedStep D) ∧
    through D K 3 = V 2 3 D ∧ peak D K = gamma 2 D ∧
    peak D K = ENNReal.ofReal (P D) ∧
    retained D recordStep ∧ peak D (online D recordStep) = ENNReal.ofReal (passivePeak D) := by
  exact Proof.Plane.storage

/-- Both constructions on each shared endpoint, including the all-zero history. -/
theorem Target.branches :
  ∀ D : ℝ, 0 ≤ D →
    let works := fun r => retained D r ∧ peak D (online D r) = ENNReal.ofReal (P D)
    (D ≤ 4/3 → works (smallStep D)) ∧ (4/3 ≤ D ∧ D ≤ 2 → works (mediumStep D)) ∧
    (2 ≤ D → works (largeStep D)) := by
  exact Proof.Plane.branches
