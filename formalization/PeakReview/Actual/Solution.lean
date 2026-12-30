module

public import PeakReview.Proofs.Actual

/-! Widths, minimizing rows and signed differences of the actual row sets. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- (E.11) and (E.12). The radii in this statement are the actual radii. -/
theorem Target.laterWidths :
  ∀ d h, termDomain d h →
    h.g ≤ widthZ h 0 ∧ h.r ≤ widthV h 0 ∧
    |h.x 0| ≤ h.q + radiusV h 0-2*h.r ∧ |h.x 1| ≤ h.q + radiusV h 1 ∧
    |dotProduct (h.p-h.u) h.v|/2 ≤ widthV h 0 - h.r/2 ∧
    |dotProduct (h.l-h.k) h.v|/2 ≤ widthV h 1 ∧
    (d ≠ 2 →
      (∀ i, radiusV h i = measuredRad h.v h.z |h.v i|) ∧
      |h.x 0| ≤ h.q-h.r+biasBound h.v h.z |h.v 0| h.a h.b h.g) := by
  exact Proof.Plane.Terminal.laterWidths

/-- (E.13), with one common signed minimizing row in each difference. -/
theorem Target.terminalPair :
  ∀ d h, termDomain d h →
    pairedWitness h .star h.p h.u h.r h.F ∧ pairedWitness h .second h.l h.k 0 h.G := by
  exact Proof.Plane.Terminal.terminalPair

/-- (E.16) and (E.17). The second bound is required only for actual differences.
A support maximizer in the outer slab need not be an actual difference. -/
theorem Target.actual :
  ∀ d h, termDomain d h →
    (∀ i, difference h i ⊆ relaxed h i ∧
      ∀ L ∈ [h.v,h.x], ∀ f ∈ difference h i, |dotProduct f L| ≤ beta d h i L) ∧
    radiusV h 0 ≤ beta d h .first h.v ∧ radiusV h 1 ≤ beta d h .second h.v ∧
    |h.x 0| ≤ h.q-3*h.r/2+beta d h .star h.v ∧
    h.F ≤ beta d h .star h.x ∧ h.G ≤ beta d h .second h.x := by
  exact Proof.Plane.Terminal.actual
