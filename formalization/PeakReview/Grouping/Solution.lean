module

public import PeakReview.Proofs.Group

/-! Reconstruction of full histories from grouped observations. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Lemma 6.5 at the policy level. The induced law is fixed before the
small matrix and the noise, even with unused coordinates in the lift. -/
theorem Target.groupPolicy :
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ D : ℝ, 0 ≤ D → ∀ K : Policy n,
    ∃ L : Policy k, ∀ (B : Plant k) (w : Noise k),
      fits (prior k (((n/k : ℕ) : ℝ)*D)) B → legal w →
      let A := groupPlant n B
      let v := fun t => replicateGroups n (w t)
      fits (prior n D) A ∧ legal v ∧ ∀ t : ℕ,
        path L B w 0 t = (path K A v 0 t).map (groupMean k) ∧
        L (path L B w 0 t) = groupMean k (K (path K A v 0 t)) ∧
        ‖state L B w 0 t‖ ≤ ‖state K A v 0 t‖ := by
  exact Proof.groupPolicy
