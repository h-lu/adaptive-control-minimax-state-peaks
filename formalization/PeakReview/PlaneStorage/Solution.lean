module

public import PeakReview.PlanarProof.Assemble

/-! Four planar and storage conclusions with shared dependencies. -/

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
  exact Proof.PlanarProof.plane

/-- Theorem 1.2, both implications at each horizon, including D = 0. -/
theorem Target.firstActions :
  ∀ D : ℝ, 0 ≤ D → ∀ u : Point,
    ((∃ K : Policy 2, K [0] = u ∧ through D K 3 = V 2 3 D) ↔ allowedFirst D u) ∧
    ((∃ K : Policy 2, K [0] = u ∧ peak D K = gamma 2 D) ↔ allowedFirst D u) := by
  exact Proof.PlanarProof.firstActions

/-- Theorem 1.2 and Proposition 5.9. The named online controller is the witness.
The last clause is the bounded-storage version of functional centering. -/
theorem Target.storage :
  ∀ D : ℝ, 0 ≤ D →
    let K := online D (boundedStep D)
    K [0] = 0 ∧ retained D (boundedStep D) ∧
    through D K 3 = V 2 3 D ∧ peak D K = gamma 2 D ∧
    peak D K = ENNReal.ofReal (P D) ∧
    retained D recordStep ∧ peak D (online D recordStep) = ENNReal.ofReal (passivePeak D) := by
  exact Proof.PlanarProof.storage

/-- Both constructions on each shared endpoint, including the all-zero history. -/
theorem Target.branches :
  ∀ D : ℝ, 0 ≤ D →
    let works := fun r => retained D r ∧ peak D (online D r) = ENNReal.ofReal (P D)
    (D ≤ 4/3 → works (smallStep D)) ∧ (4/3 ≤ D ∧ D ≤ 2 → works (mediumStep D)) ∧
    (2 ≤ D → works (largeStep D)) := by
  exact Proof.PlanarProof.branches
