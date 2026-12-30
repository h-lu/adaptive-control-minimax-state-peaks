module

public import PeakReview.Proofs.Sparse

/-! Sparse arithmetic, homogeneous substitution, and closed cube verification. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The expansion and coefficient tests have real semantics. -/
theorem Target.sparse :
  ∀ d (p q : SP d) (x : Vec d),
    (p+q).value x = p.value x + q.value x ∧
    (p-q).value x = p.value x - q.value x ∧
    (p*q).value x = p.value x * q.value x ∧
    (∀ i, (SP.coord i).value x = x i) ∧
    (∀ k : ℤ, (SP.byInt k p).value x = k*p.value x) ∧
    (∀ (s : Simplex d) (f : HVec d), (linearSP s f).value x =
      ∑ j, x j * (hdProd f (s j) : ℝ)) ∧
    (p.nonneg = true → (∀ i, 0 ≤ x i) → 0 ≤ p.value x) ∧
    (p.cubeCheck = true → (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → 0 ≤ p.value x) := by
  exact Proof.Sparse.sparse
