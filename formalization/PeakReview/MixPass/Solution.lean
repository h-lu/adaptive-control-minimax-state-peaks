module

public import PeakReview.Proofs.MixPass

/-! Soundness of the main and axial comparisons for mixed observations. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The endpoint substitution in the first acceptance test is made at
the true q before lowering it. The axial test uses a strictly positive b. -/
theorem Target.mixAcceptance :
  ∀ d p, mixDomain d p → ∀ (A B g : ZI) (f h r q : ℤ),
    let N := mScale
    magIn N A p.a → magIn N B p.b → A.hi ≤ N → B.hi ≤ N →
    magIn N g |dotProduct (planePair p.a p.b) p.z| → g.hi ≤ N →
    (N : ℝ)*p.F ≤ f → (N : ℝ)*p.G ≤ h →
    (r : ℝ) ≤ N*|dotProduct (planePair p.a p.b) p.v| →
    0 ≤ q → (q : ℝ) ≤ N*p.q → mixPass A B f h r q g = true → mixGoal p := by
  exact Proof.Mesh.mixAcceptance
