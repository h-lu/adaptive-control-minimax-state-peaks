module

public import PeakReview.Proofs.Corner

/-! The optimal three-step value and necessary commands at signed corners. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Proposition 2.1, restrictions at every signed corner and both row orders. -/
theorem Target.cornerCommands :
  ∀ D : ℝ, 0 < D → ∀ K : Policy 2, K [0] = 0 → through D K 3 = V 2 3 D →
    ∀ x : Point, (∀ i, |x i| = 1) →
      let u := K [0,x]
      (∃ a : ℝ, u = a • x) ∧
      ∀ (i : Fin 2) (σ : ℝ), |σ| = 1 →
        let y : Point := fun j => σ*x j*(if i = j then 1 else -(1+2*D))
        K [0,x,u+y] i = 0 := by
  exact Proof.Plane.cornerCommands

/-- Planar part of Theorem 2.2, including the attaining three-step law.
The same pair bound works for one-observation sets at an immediate switch. -/
theorem Target.thirdState :
  ∀ D : ℝ, 0 ≤ D →
    through D (functional 2 D) 3 = ENNReal.ofReal (P D) ∧
    ∀ x v : Point, ‖x‖ ≤ 1 → populated (update (prior 2 D) x v) →
    ‖v‖ ≤ 1+2*D ∧ ∀ i, rad (evals (update (prior 2 D) x v i) v) ≤ P D-1 := by
  exact Proof.Plane.thirdState
