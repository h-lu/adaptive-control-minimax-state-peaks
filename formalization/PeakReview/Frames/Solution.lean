module

public import PeakReview.Proofs.TermRun

/-! Actual blocks in the mixed and terminal signed frames. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Every actual row pair at the second centering action gives a point
of the mixed estimate with the same physical half-difference. -/
theorem Target.toMixed :
  ∀ r : Run, r.valid → r.large = false → ∀ t, r.untilState t (t+2) →
  ∀ i, ∀ f ∈ (r.atTime (t+1)).F i, ∀ g ∈ (r.atTime (t+1)).F i,
    ∃ ε p l a b F, signs ε ∧
      (let R := frame i ε
       atSwitch r.D (R (r.Z t)) (R (r.x t)) (R (r.x (t+1))) p l a b F ∧
       |dotProduct (f-g) (r.x (t+1))|/2 =
         |r.D * dotProduct (planePair a b) (R (r.x (t+1)))|) := by
  exact Proof.Plane.Rebase.toMixed

/-- A single signed coordinate frame is used throughout the block.
All four domains use the row pair still possible after observing y. -/
theorem Target.toTerminal :
  ∀ r : Run, r.valid → ∀ t j, t ≤ j → r.untilState t (j+3) →
  (if r.large then j = t ∧ (r.atTime (t-1)).phase = .waiting ∧ ‖r.Z t‖ < 2
    else ‖r.Z j‖ ≤ 3/(2-1/r.D)) →
  ∀ i, ∀ f ∈ (r.atTime (j+2)).F i, ∀ g ∈ (r.atTime (j+2)).F i,
    ∃ ε d h, signs ε ∧ termDomain d h ∧ (d = 3 ↔ r.large = true) ∧
      (let R := frame i ε
       h.q = 1/r.D ∧ h.z = R (r.Z j) ∧ h.v = R (r.x j) ∧
       h.x = h.q • R (r.x (j+1)) ∧ lastSurvival h (R (r.x (j+2))) ∧
       |dotProduct (f-g) (r.x (j+2))|/2 =
         |r.D * dotProduct h.dir (R (r.x (j+2)))|) := by
  exact Proof.Plane.Rebase.toTerminal
