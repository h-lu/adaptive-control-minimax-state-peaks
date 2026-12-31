module

public import PeakReview.Proofs.PlaneAttack
public import PeakReview.Proofs.Start

/-! The fixed-plant attack and the one-step override. Stand-alone verification entry. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Proposition 2.1. For every policy a fixed plant and an admissible disturbance
force the lower bound, strictly for a forbidden first move. -/
theorem Target.planeAttack :
  ∀ D : ℝ, 0 ≤ D → ∀ K : Policy 2,
    ∃ (A : Plant 2) (w : Noise 2) (t : ℕ), fits (prior 2 D) A ∧ legal w ∧ t ≤ 3 ∧
      P D ≤ ‖state K A w 0 t‖ ∧
      (¬ allowedFirst D (K [0]) → P D < ‖state K A w 0 t‖) := by
  exact Proof.Plane.attack

/-- Proposition 4.3. Only the initial action is overridden. -/
theorem Target.start :
  ∀ D : ℝ, 0 < D → D < 1/2 → ∀ u : Point, allowedFirst D u →
    let K : Policy 2 := fromRule fun o x =>
      if o = [] then u else onRows (posterior (prior 2 D) o) coefficients x
    through D K 3 = ENNReal.ofReal (P D) ∧ peak D K = ENNReal.ofReal (P D) := by
  exact Proof.Plane.Coeff.Start.start
