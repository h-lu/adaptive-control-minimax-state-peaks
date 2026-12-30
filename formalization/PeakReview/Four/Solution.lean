module

public import PeakReview.Proofs.FourLimit

/-! Symmetric sections and the fourth observation in dimension four. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Every point of the central section is a half-difference on the
translated section, including when the latter is a supporting face. -/
theorem Target.offCenter :
  ∀ n : ℕ, ∀ (V₀ : Finset (Vec n)) (l : Vec n →ₗ[ℝ] ℝ) (t : ℝ),
    let Q := convexHull ℝ (V₀ : Set (Vec n))
    (∀ v ∈ Q, -v ∈ Q) → (∀ v ∈ V₀, |t| ≤ |l v|) →
    halfDiff (levelSet Q l t) = levelSet Q l 0 := by
  exact Proof.offCenter

/-- Appendix F, projected separation after the fourth observation.
The factor D is restored in the half-difference of rows. -/
theorem Target.fourPair :
  ∀ D : ℝ, 0 < D → ∀ K : Policy 4,
    ∃ (A : Plant 4) (w : Noise 4), fits (prior 4 D) A ∧ legal w ∧
      (let F := rowsAt (prior 4 D) K (path K A w 0 4)
       ∃ i, ∃ d ∈ halfDiff (F i), D + D^2 + D^3 + 16*D^4 ≤ |dotProduct d (state K A w 0 4)|) := by
  exact Proof.fourPair
