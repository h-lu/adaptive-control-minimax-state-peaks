module

public import PeakReview.Proofs.PlaneFinal

/-! The full-history switching law and the true plant at every time. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- All-time upper bounds, including paths which never switch or restart.
Both versions at D = 2 are asserted. -/
theorem Target.completeSwitch :
  ∀ (large : Bool) (D : ℝ), (if large then 2 ≤ D else 4/3 ≤ D ∧ D ≤ 2) →
    let K := completePolicy large D
    K [0] = 0 ∧ peak D K = ENNReal.ofReal (P D) ∧
    ∀ A w, fits (prior 2 D) A → legal w → ∀ t,
      fits (completeBook large D (path K A w 0 t)).F A := by
  exact Proof.Plane.completeSwitch
