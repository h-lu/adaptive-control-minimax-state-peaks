module

public import PeakReview.Proofs.CrossBound

/-! The augmented cross-product estimate for two reflections. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Lemma 3.1 with the two row alternatives and the signed final noise component. -/
theorem Target.crossBound :
  ∀ P₀ B U Q V₀ : Vec 3, 0 ≤ B 2 →
  P₀+B ∈ box 3 1 → P₀-B ∈ box 3 1 → U ∈ box 3 1 → Q ∈ box 3 1 → V₀ ∈ box 3 1 →
    let K := halfCross (P₀-U) B
    let L := halfCross (Q-V₀) B
    let T := dotProduct L U - dotProduct K Q + L 2*(P₀ 2 - B 2*U 2) - K 2*Q 2
    |T|+|K 0|+|K 1|+|L 0|+|L 1| ≤ 6 := by
  exact Proof.Plane.Cross.crossBound
