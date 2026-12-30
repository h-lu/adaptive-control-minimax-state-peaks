module

public import PeakReview.Proofs.TermBound

/-! Terminal observation bounds and return to physical units. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Outward inputs from (E.2), (E.10) and the two successive strips. -/
theorem Target.laterBounds :
  ∀ d h, termDomain d h →
    h.a ≤ 1 ∧ h.b ≤ 1 ∧ h.g ≤ 1 ∧ h.r ≤ h.q ∧ h.s/2 ≤ h.F ∧
    |h.v 0| ≤ 1+(1-h.a/2)*|h.z 0|+(1-h.b/2)*|h.z 1|-3*h.g/2 ∧
    |h.v 1| ≤ 1+oneNorm h.z ∧
    (d ≠ 2 → |h.v 0| ≤ 1+(1-h.a)*|h.z 0|+(1-h.b)*|h.z 1|-h.g) ∧
    |dev h.next 0 h.p h.x| ≤ h.F-h.s/2 ∧ |dev h.next 1 h.l h.x| ≤ h.G := by
  exact Proof.Plane.Terminal.laterBounds

/-- (E.7) returns to the actual prediction at y with the factor D². -/
theorem Target.terminalUse :
  ∀ d h y, termDomain d h → lastSurvival h y → termGoal h →
    |(1/h.q) * dotProduct h.dir y| ≤ P (1/h.q) - 1 := by
  exact Proof.Plane.Terminal.terminalUse
