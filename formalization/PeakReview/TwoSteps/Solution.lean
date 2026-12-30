module

public import PeakReview.Proofs.ToProbe

/-! From two actual observations to the signed scalar calculation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Every pair from a real pre-switch update instantiates the scalar estimates.
A restart permits a virtual zero regressor. The coordinates are signed once. -/
theorem Target.toProbe :
  ∀ r : Run, r.valid → ∀ j,
    let m := r.atTime j
    ((r.large = false ∧ m.phase = .waiting) ∨ (r.large = true ∧ m.phase = .delayed)) →
    let y := r.x (j+1)
    let E := update m.F (r.x j) (y-m.u)
    ∀ i, ∀ f ∈ E i, ∀ g ∈ E i, ∃ (ε : Point) (b : Probe) (w' : Point) (l : ℝ),
      signs ε ∧ b.i = i ∧ (b.z = signed ε (r.Z j) ∨ b.z = 0) ∧
      b.x = signed ε (r.x j) ∧ b.data ∧ |b.s| ≤ 1/r.D ∧ b.survives r.D w' ∧
      signed ε y = b.second r.D l w' ∧
      (r.large = false → waitTest r.D b.z b.x ∧ l = 0) ∧
      (r.large = true → b.exitData r.D ∧ l = gain b.z b.x) ∧
      |dotProduct (f-g) y|/2 = |r.D * dotProduct b.d (b.second r.D l w')| := by
  exact Proof.Plane.Blocks.toProbe
