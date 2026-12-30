module

public import PeakReview.Proofs.PlaneFinal

/-! Prediction hulls and post-switch bounds on the actual trajectory. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- (5.16) and the final block argument of Proposition 5.9. Each strip
giving a current prediction is retained through three more actions. -/
theorem Target.hulls :
  ∀ r : Run, r.valid → ∀ k l, k ≤ l → l ≤ k+3 →
  (∀ j ∈ Set.Icc k l, (r.atTime j).phase = .centering) →
    (∀ j ∈ Set.Icc k l, fits (r.hull j l) r.A ∧
     (r.atTime j).u = predict (r.hull j l) (r.x j) ∧
     ∀ i, IsCompact (r.hull j l i) ∧ Convex ℝ (r.hull j l i) ∧
       evals (r.hull j l i) (r.x j) = evals ((r.atTime j).F i) (r.x j)) ∧
    (∀ i, ∃ c : Point, ∀ f ∈ r.hull k l i, f-c ∈ box 2 r.D) ∧
    (∀ j ∈ Set.Ico k l, ∀ i, r.hull (j+1) l i ⊆
      update (r.hull j l) (r.x j) (r.x (j+1)-(r.atTime j).u) i) := by
  exact Proof.Plane.Blocks.hulls

/-- Lemmas 5.6 and 5.8 on the actual histories. -/
theorem Target.switchBounds :
  ∀ r : Run, r.valid → ∀ t,
    (r.large = false → ∀ l, t+2 ≤ l → r.untilState t l → ‖r.x l‖ ≤ P r.D) ∧
    (r.large = true → r.untilState t (t+3) → (r.atTime (t-1)).phase = .waiting →
      ‖r.Z t‖ < 2 → ‖r.x (t+3)‖ ≤ P r.D) := by
  exact Proof.Plane.switchBounds

/-- (5.15) at the required three-action block. For the large construction
the bound can be applied with a retained observation at the switch or later. -/
theorem Target.lateBlock :
  ∀ r : Run, r.valid → ∀ t j, t ≤ j → r.untilState t (j+3) →
    3/(2-1/r.D) ≤ ‖r.Z j‖ →
    ‖r.x (j+3)‖ ≤ 1+3*r.D^2/‖r.Z j‖+3*r.D ∧
    1+3*r.D^2/‖r.Z j‖+3*r.D ≤ P r.D := by
  exact Proof.Plane.Blocks.lateBlock
