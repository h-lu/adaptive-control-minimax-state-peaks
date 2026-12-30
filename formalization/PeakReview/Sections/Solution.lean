module

public import PeakReview.Proofs.FirstLoss
public import PeakReview.Proofs.AllSections
public import PeakReview.Proofs.SecAll

/-! Endpoint loss and the large-switch prediction bound. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- From the two endpoint distances in (D.2) to (D.1). -/
theorem Target.firstLoss :
  ∀ b : SwitchPair, b.valid →
    0 < ‖b.Z‖ ∧
    (b.ν = 2 → 2+2*b.D < b.R b.i) ∧
    (∀ loss, loss ≤ b.distance → 0 ≤ b.gap loss → b.prediction) := by
  exact Proof.Plane.Pick.firstLoss

/-- (D.1) for every pair, with no restriction on a zero regressor coordinate. -/
theorem Target.allSections :
  ∀ b : SwitchPair, b.valid → b.prediction := by
  exact Proof.Plane.Pick.all_of_trees Proof.Sparse.Pack.Section.sectionTrees

/-- Lemma 5.7, normalization cancels a known translation for each row.
After the actual observation both prediction radii are bounded. -/
theorem Target.sections :
  ∀ D Z V E, picked D Z V E → ∀ c A w, fits (physical D c E) A → ‖w‖ ≤ 1 →
    let F := physical D c E
    let u := predict F V
    let W := A *ᵥ V + u + w
    let G := update F V (W-u)
    fits G A ∧ ∀ i, rad (evals (G i) W) ≤ P D-1 := by
  exact Proof.Plane.Pick.sections_of_trees Proof.Sparse.Pack.Section.sectionTrees
