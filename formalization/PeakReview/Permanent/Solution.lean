module

public import PeakReview.Proofs.Extend

/-! Realization of signed segments and the all-time bound. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Every retained segment, including an artificial first transition, has
one compatible conjugate of the actual plant and its own local policy. -/
theorem Target.segmentReplay :
  ∀ n : ℕ, 2 ≤ n → ∀ D : ℝ, 0 < D → factor n / D ≤ 1 →
  ∀ (K : Policy n) (A : Plant n) (w : Noise n), fits (prior n D) A → legal w → ∀ t,
    let h := path (extend D K) A w 0 t
    let m := localPlay D K h
    let L := localLaw D K m.switchTime
    let B := conjugate m.signs A
    (∀ i, |m.signs i| = 1) ∧ lastState m.xs = signed m.signs (lastState h) ∧
    m.u = L m.xs ∧ m.F = rowsAt (prior n D) L m.xs ∧ fits m.F B ∧
    (∃ v : Noise n, legal v ∧ path L B v 0 (m.xs.length-1) = m.xs) ∧
    ∀ s, m.switchTime = some s →
      let x := fun j : ℕ => m.xs[j]?.getD 0
      s < m.xs.length ∧ (∃ j < s, factor n / D ≤ ‖x j‖) ∧ ready D x s := by
  exact Proof.segmentReplay

/-- Step 2 of Theorem 7.2. Even if the construction changes the finite policy
early, the bound depends on it only via optimality and its first command. -/
theorem Target.extension :
  ∀ n : ℕ, 2 ≤ n → ∀ᶠ D : ℝ in atTop,
  ∀ K : Policy n, through D K (horizon n) = V n (horizon n) D →
    peak D (extend D K) ≤ ENNReal.ofReal (prefixScale D K) * V n (horizon n) D := by
  exact Proof.extension
