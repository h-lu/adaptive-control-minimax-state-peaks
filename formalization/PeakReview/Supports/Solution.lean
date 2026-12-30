module

public import PeakReview.Proofs.Sliced

/-! Attained support by interval intersection and the signed elimination bounds. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- (E.1). The empty inner minimum leaves the box support unchanged. -/
theorem Target.slab :
  ∀ (L z : Point) (C A B e : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ e →
  (sliced z C A B e).Nonempty →
    let m := A*|L 0| + B*|L 1|
    IsGreatest (evals (sliced z C A B e) L)
      (axisSupport L z C e A (axisSupport L z C e B m 0) 1) := by
  exact Proof.Plane.Slab.slab

/-- (E.14), including signed multipliers, (E.18) and (E.19). -/
theorem Target.eliminations :
  ∀ (L v z f : Point) (A B m h low ε : ℝ), |ε| = 1 →
  |f 0| ≤ A → |f 1| ≤ B → |dotProduct f z| ≤ m → |dotProduct f v| ≤ h →
  low ≤ dotProduct f v →
    (∀ t ∈ ([(L 0,v 0,B),(L 1,v 1,A),(cross L z,cross v z,m)] : List (ℝ × ℝ × ℝ)),
      t.2.1 ≠ 0 → ε*t.1/t.2.1 ≤ 0 →
        ε*dotProduct f L ≤ (t.2.2*|cross L v|-low*|t.1|)/|t.2.1|) ∧
    (cross v z ≠ 0 → |dotProduct f L| ≤ (|cross L z| *h+|cross L v| *m)/|cross v z|) ∧
    |f 0| *|cross v z| ≤ h*|z 1| + m*|v 1| ∧
    |f 1| *|cross v z| ≤ h*|z 0| + m*|v 0| := by
  exact Proof.Plane.Slab.eliminations
