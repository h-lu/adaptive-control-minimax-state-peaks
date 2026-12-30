module

public import PeakReview.Proofs.RecordedPeak

/-! The three-strip recorder and the prediction sets over a short block. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The bounded version of functional centering from rest retains every
prediction needed for the three-action block. No early switch is assumed. -/
theorem Target.recorded :
  ∀ D : ℝ, 0 ≤ D → ∀ (A : Plant 2) (w : Noise 2), fits (prior 2 D) A → legal w →
    let K := online D recordStep
    let x := state K A w 0
    let F := fun j => readRows (memory D recordStep (path K A w 0 j)).files
    (∀ j ≤ 3, F j = rowsAt (prior 2 D) K (path K A w 0 j) ∧
      x j = state (functional 2 D) A w 0 j ∧ K (path K A w 0 j) =
        functional 2 D (path (functional 2 D) A w 0 j)) ∧
    ∀ j,
      let U := fun l i => convexHull ℝ (⋃ k ∈ Set.Icc (j+l) (j+2), F k i)
      centerBlock U (fun l => x (j+l)) A ∧ spanBound D (U 0) := by
  exact Proof.Plane.Store.recorded
