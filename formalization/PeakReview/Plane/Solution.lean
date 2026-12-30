module

public import PeakReview.Proofs.PlaneAttack
public import PeakReview.Proofs.PlaneFinal

/-! The planar game and the necessary and sufficient first commands. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Theorem 1.2, exact unrestricted value, attainment and both named laws.
The storage and one-correction assertions have separate, concrete witnesses. -/
theorem Target.plane :
  0 < threshold ∧ cubic threshold = 0 ∧
  (∀ d : ℝ, 0 < d → cubic d = 0 → d = threshold) ∧
  ∀ D : ℝ, 0 ≤ D →
    V 2 3 D = ENNReal.ofReal (P D) ∧ gamma 2 D = ENNReal.ofReal (P D) ∧
    (∃ K : Policy 2, K [0] = 0 ∧ through D K 3 = V 2 3 D ∧ peak D K = gamma 2 D) ∧
    peak D (functional 2 D) = ENNReal.ofReal (passivePeak D) ∧
    (peak D (coefficient 2 D) = ENNReal.ofReal (P D) ↔ D ≤ threshold) ∧
    (threshold < D → ENNReal.ofReal (P D) < peak D (coefficient 2 D)) := by
  exact Proof.Plane.plane

/-- Theorem 1.2, both implications at each horizon, including D = 0. -/
theorem Target.firstActions :
  ∀ D : ℝ, 0 ≤ D → ∀ u : Point,
    ((∃ K : Policy 2, K [0] = u ∧ through D K 3 = V 2 3 D) ↔ allowedFirst D u) ∧
    ((∃ K : Policy 2, K [0] = u ∧ peak D K = gamma 2 D) ↔ allowedFirst D u) := by
  exact Proof.Plane.firstActions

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
