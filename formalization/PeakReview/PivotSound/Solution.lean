module

public import PeakReview.Proofs.PivotIdentity

/-! Closed tetrahedron tree soundness and reduction of the clipped ratio. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- C.1 uses generic coefficients for the endpoint checks. A separate
strict-violation reduction carries the original closed data to this case. -/
theorem Target.pivotEntry :
  ∀ c ep x, pivotDomain c ep x →
    ∃ s ∈ pivotRoots c ep, positiveLast s ∧ represents s x := by
  exact Proof.Pivot.pivotEntry

/-- Every closed endpoint simplex. The equality is the homogeneous substitution. -/
theorem Target.pivotLocal :
  ∀ c ep j (s : Simplex 4) w, (∀ i, 0 ≤ w i) →
    let x := fun i => ∑ l, w l * (s l i : ℝ)
    (pivotForm c ep SP.coord j).value x = (pivotForm c ep (inputs s) j).value w ∧
    (positiveLast s → verifyTree (pivotNode c ep j) 4 s = true →
      0 ≤ (pivotForm c ep SP.coord j).value x) := by
  exact Proof.Sparse.pivotLocal

/-- Boundary perturbation, the analytic first case and reduction to the
affine endpoint tests including the two one-sided k = 0 choices. -/
theorem Target.pivotReduction :
  ∀ b : Probe, b.data → 1 ≤ |b.z 0| → |b.z 1| ≤ |b.z 0| → |b.s| ≤ 1/2 →
    ¬b.aim (clip (b.x 0/b.z 0)) →
      ∃ c ep x j, pivotDomain c ep x ∧ (pivotForm c ep SP.coord j).value x < 0 := by
  exact Proof.Pivot.pivotReduction
