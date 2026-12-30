module

public import PeakReview.Proofs.BeforeBounds
public import PeakReview.Proofs.LargeSelection
public import PeakReview.Proofs.SecAll

/-! Pre-switch and selection estimates on the true records. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Lemmas 5.4 and 5.5 before selection, with the actual previous data.
The all-time statements allow a segment that never leaves the waiting phase. -/
theorem Target.beforeSwitch :
  ∀ r : Run, r.valid → ∀ j, let m := r.atTime j
    (r.large = false ∧ m.phase = .waiting) ∨ (r.large = true ∧ m.phase = .delayed) →
      let y := r.x (j+1)
      let E := update m.F (r.x j) (y-m.u)
      ‖y‖ ≤ P r.D ∧ fits E r.A ∧ ∀ i, rad (evals (E i) y) ≤ P r.D-1 := by
  exact Proof.Plane.Blocks.beforeSwitch

/-- Lemma 5.7 applies to both records. The first new strip still fits,
so that no approximation of the next prediction interval is being used. -/
theorem Target.largeSelection :
  ∀ r : Run, r.valid → r.large = true → ∀ t, r.switch t →
    let m := r.atTime t
    let v := r.x t
    let y := r.x (t+1)
    (∃ E c, picked r.D (r.Z t) v E ∧ m.F = physical r.D c E) ∧
    fits m.F r.A ∧ m.u = predict m.F v ∧ ‖y‖ ≤ P r.D ∧
    (1 < ‖y‖ → (r.atTime (t+1)).F = update m.F v (y-m.u)) ∧
    (r.untilState t (t+2) → ‖r.x (t+2)‖ ≤ P r.D) := by
  exact Proof.Plane.Blocks.large_of_trees Proof.Sparse.Pack.Section.sectionTrees
