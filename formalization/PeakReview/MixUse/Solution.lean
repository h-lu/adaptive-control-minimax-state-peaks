module

public import PeakReview.Proofs.AxisEstimate

/-! Selecting the real mixed domain, physical rescaling and the axis estimate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- At the first switch, either choice of history in either row is allowed. -/
theorem Target.mixSelection :
  ∀ D z v x p l a b F, atSwitch D z v x p l a b F →
    ∃ d, mixDomain d (switchPoint D z v p l a b F) := by
  exact Proof.Plane.Cuts.mixSelection

/-- Applying the scalar inequality bounds the actual prediction difference. -/
theorem Target.mixUse :
  ∀ D z v x p l a b F, atSwitch D z v x p l a b F →
    mixGoal (switchPoint D z v p l a b F) → |D * dotProduct (planePair a b) x| ≤ P D - 1 := by
  exact Proof.Plane.Cuts.mixUse

/-- (E.6), including the coordinate case z = 0 without division by z. -/
theorem Target.mixAxis :
  ∀ d p, mixDomain d p → 0 < p.b →
    let g := |dotProduct (planePair p.a p.b) p.z|
    let e := 1-p.b
    p.a*(p.F-2*g+2*e+2*e*g/p.b) ≤ e*(p.q+2*(1-g)) → mixGoal p := by
  exact Proof.Plane.Cuts.mixAxis
