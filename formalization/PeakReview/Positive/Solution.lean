module

public import PeakReview.Proofs.TableProof

/-! Exact kernel verification of the positive projection polynomials. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The 32 short and 20 long polynomials, including both signs at the fourth test. -/
theorem Target.positiveTable :
  ∀ k : PlusKey, k.used = true → (positiveForm k).cubeCheck = true := by
  exact Proof.Sparse.Pack.Table.positiveTable
