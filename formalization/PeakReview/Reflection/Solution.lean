module

public import PeakReview.Proofs.Loss

/-! Reflection in prediction intervals and the exact peak of functional centering. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Proposition 3.2, including both choices of enclosing parallelogram. -/
theorem Target.reflections :
  ∀ D : ℝ, 0 < D → ∀ F x A, centerBlock F x A → spanBound D (F 0) →
    (∀ M, parallelBox M (F 0) → ‖x 3‖ ≤ 1+3*|M.det|+3*D) ∧
    (∃ M, parallelBox M (F 0) ∧ |M.det| = D^2) ∧
    (∀ z y : Point, 0 < ‖z‖ → (∀ i, ∀ r ∈ F 0 i, |dotProduct r z - y i| ≤ 1) →
      ∃ M, parallelBox M (F 0) ∧ |M.det| = D/‖z‖) := by
  exact Proof.Plane.Reflect.reflections

/-- Proposition 3.3, together with the sharp limiting family (3.1). -/
theorem Target.passive :
  ∀ D : ℝ, 0 < D →
    (∀ F x A, centerBlock F x A → spanBound D (F 0) → ‖x 3‖ ≤ passivePeak D) ∧
    ∀ ε : ℝ, 0 < ε → ε < min 1 (min (1/(2*D)) (1/(2*D^2))) →
    ∃ (A : Plant 2) (w : Noise 2), fits (prior 2 D) A ∧ legal w ∧
      (let x := state (functional 2 D) A w 0
       x 1 = ![ε,ε] ∧ x 2 = ![1,1-2*D*ε] ∧
       x 3 = ![-1-D+4*D^2*ε,1+2*D-2*D^2*ε] ∧ passivePeak D-6*D^3*ε ≤ ‖x 4‖) := by
  exact Proof.Plane.passive
