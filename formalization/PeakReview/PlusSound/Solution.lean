module

public import PeakReview.Proofs.PositiveReduction

/-! The negative projection and the four positive-projection endpoint tests. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- C.2–C.4. Given both clipped endpoints, the negative projection is
excluded analytically. A positive projection failure reaches (C.10). -/
theorem Target.positiveReduction :
  ∀ (b : Probe) (D : ℝ), b.exitData D →
    (1 ≤ ‖b.z‖ → b.aim (clip (b.x (dominant b.z)/b.z (dominant b.z)))) →
    (|b.z b.i| ≤ 1 → b.aim 0) → ¬b.aim (gain b.z b.x) →
      ∃ (k : PlusKey) (x : Vec 4), k.used = true ∧ (k.short = true ↔ ‖b.z‖ ≤ 2) ∧
        (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (positiveForm k).value x < 0 := by
  exact Proof.Plus.positiveReduction
