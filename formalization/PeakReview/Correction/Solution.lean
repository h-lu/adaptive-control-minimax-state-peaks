module

public import PeakReview.CorrectionProof.Connect
public import PeakReview.CorrectionProof.High
public import PeakReview.CorrectionProof.Low

/-! The single correction on the actual trajectory. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Theorem 1.2. Count (time, component) pairs along each path against
coefficient centering in the row sets of the actual corrected policy. -/
theorem Target.oneCorrection :
  ∀ D : ℝ, threshold < D → D ≤ 4/3 →
    let K := corrected D
    K [0] = 0 ∧ peak D K = gamma 2 D ∧ peak D K = ENNReal.ofReal (P D) ∧
    ∀ (A : Plant 2) (w : Noise 2), fits (prior 2 D) A → legal w →
      (differences D K A w).Subsingleton ∧
      ∀ (t : ℕ) (i : Fin 2),
        let h := path K A w 0 t
        let o := past K h
        let z := lastState h
        let F := rowsAt (prior 2 D) K h
        fits F A ∧
        K h i = coefficients F z i -
          if ¬ already D o ∧ fires D o z i then shift D (previous o) z i else 0 := by
  exact Proof.CorrectionProof.finish Proof.CorrectionProof.HighTree.check_root
    Proof.CorrectionProof.LowTree.check_root
