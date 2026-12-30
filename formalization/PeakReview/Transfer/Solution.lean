module

public import PeakReview.Proofs.ZoneTransfer

/-! Section transfer identities and the sign of every allowed auxiliary. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- (D.10)–(D.13) on the actual domain, also when the ambiguity vanishes. -/
theorem Target.transfer :
  ∀ z w, sectionDomain z w →
    transferZero z w = 0 ∧
    w.p*w.a z*w.η z = (z.e : ℝ)*z.τ*(w.k*w.p*w.s-z.σ*z.ε*w.v*w.y) ∧
    w.p*w.b*w.η z = (z.τ : ℝ)*(w.p*w.s-z.σ*w.v*w.x) ∧
    ∀ col g, sectionAux z w col = some g → g ≤ 0 := by
  exact Proof.Plane.Zone.transfer
