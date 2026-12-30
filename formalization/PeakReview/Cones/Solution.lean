module

public import PeakReview.Proofs.SimplexEdge
public import PeakReview.Proofs.Cones

/-! Homogeneous clipping, triangulation, and the two closed children of an edge split. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- A full-dimensional closed clipping region must be covered by its cones.
Strict interior is tested relative to nonzero cutting planes. -/
theorem Target.cones :
  ∀ d (planes : List (HVec (d+1))),
    (∃ z : Vec (d+1), z (Fin.last d) = 1 ∧ (∀ i : Fin d, 0 < z i.castSucc ∧ z i.castSucc < 1) ∧
      ∀ f ∈ planes, f ≠ 0 → 0 < onForm f z) →
    ∀ x : Vec (d+1), x (Fin.last d) = 1 → (∀ i : Fin d, x i.castSucc ∈ Set.Icc (0 : ℝ) 1) →
    (∀ f ∈ planes, 0 ≤ onForm f x) →
      ∃ cell, clipAll (startCube d) planes = some cell ∧
        ∃ s ∈ StatePeaks.cones cell, positiveLast s ∧ represents s x := by
  exact Proof.Poly.cones

/-- Both closed children of every legal edge split are needed. -/
theorem Target.simplexSplit :
  ∀ d (s : Simplex (d+1)), positiveLast s → ∀ i j, i ≠ j →
    let (l,r) := splitEdge s i j
    positiveLast l ∧ positiveLast r ∧ ∀ x, represents s x ↔ represents l x ∨ represents r x := by
  exact Proof.Poly.simplexSplit
