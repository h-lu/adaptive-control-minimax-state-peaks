module

public import PeakReview.Proofs.ScalarClosed
public import PeakReview.Proofs.Translation

/-! The two-transition estimates and translation of the observed square. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Lemma 5.3 and Lemma C.1. The clipped ratio uses the largest coordinate. -/
theorem Target.ratio :
  ∀ b : Probe, b.data →
    (|b.z b.i| ≤ 1 → b.aim 0) ∧
    (1 ≤ |b.z 0| → |b.z 1| ≤ |b.z 0| → |b.s| ≤ 1/2 → b.aim (clip (b.x 0/b.z 0))) := by
  exact Proof.Scalar.ratio

/-- Lemmas 5.4 and 5.5 with both surviving disturbances in the chosen row. -/
theorem Target.gains :
  ∀ (b : Probe) (D : ℝ),
    (b.data → 4/3 ≤ D → D ≤ 2 → waitTest D b.z b.x → |b.s| ≤ 1/D →
      ∀ w', b.survives D w' → |D*dotProduct b.d (b.second D 0 w')| ≤ P D-1) ∧
    (b.exitData D →
      let l := gain b.z b.x
      b.aim l ∧ ∀ w', b.survives D w' → |D*dotProduct b.d (b.second D l w')| ≤ P D-1) := by
  exact Proof.Scalar.gains

/-- The scalar translation holds simultaneously for all consistent normalized rows. -/
theorem Target.translated :
  ∀ (D : ℝ) (z v : Point), 2 ≤ D → ‖z‖ ≤ D → 1 < ‖v‖ → ¬nowTest D z v →
    let c := translation z v
    (∀ i, dotProduct (c i) v = gain z v * v i) ∧
    (∀ i, ∀ f ∈ single z v i, f - c i ∈ box 2 1) ∧
    ∀ (H : Plant 2) (w : Point), fits (single z v) H → ‖w‖ ≤ 1 →
      ‖D • (H *ᵥ v - gain z v • v) + w‖ ≤ P D := by
  exact Proof.Plane.Gain.translated
