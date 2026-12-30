module

public import PeakReview.Proofs.CoeffAttack
public import PeakReview.Proofs.CoeffTrace
public import PeakReview.Proofs.BoxResult

/-! Coefficient centering on full and bounded histories and the fourth-state attack. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The abstract tape conditions hold for full and two-strip uncorrected histories. -/
theorem Target.coeffTrace :
  ∀ D : ℝ, 0 < D → D ≤ 4/3 → ∀ A w, fits (prior 2 D) A → legal w →
    ∀ b t, (makeTape D A w b false).trace t := by
  exact Proof.Plane.Store.coeffTrace

/-- At the first trigger the *new* row sets are the same for that step
because the residual is invariant. All later updates use actual successors. -/
theorem Target.afterTrigger :
  ∀ D : ℝ, 0 < D → D ≤ 4/3 → ∀ A w, fits (prior 2 D) A → legal w →
  ∀ b, let r := makeTape D A w b false
       let u := makeTape D A w b true
       (∀ j, (∀ l < j, ∀ i, ¬r.event l i) → r.invariant j ∧ r.x j = u.x j ∧ r.F j = u.F j) ∧
       ∀ t i, r.first t i →
         u.F (t+1) = r.F (t+1) ∧
         u.x (t+1) = r.x (t+1) - shift D (r.x (t-1)) (r.x t) i • axis i ∧
         ∀ j, t < j → u.later j i := by
  exact Proof.afterTrigger

/-- Proposition 4.1, a four-step fixed-plant witness for coefficient centering. -/
theorem Target.coeffAttack :
  ∀ D : ℝ, 1 < D →
    let q := min D ((1+Real.sqrt 3)/2)
    let L := P D + D*((4*q^2-2*q)*D-2*q-2)/(1+4*q)
    (threshold < D → P D < L) ∧
    ((1+Real.sqrt 3)/2 ≤ D → L = 1+(3-Real.sqrt 3)*D+(1+Real.sqrt 3)*D^2) ∧
    ∃ A w, fits (prior 2 D) A ∧ legal w ∧ L ≤ ‖state (coefficient 2 D) A w 0 4‖ := by
  exact Proof.Plane.Coeff.coeffAttack
