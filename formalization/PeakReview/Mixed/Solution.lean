module

public import PeakReview.Proofs.MixedDone

/-! Signed roots and contraction of the mixed domain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Every candidate point belongs to the initial box for at least one
compatible sign pair of that very region, including zero components. -/
theorem Target.mixEntry :
  ∀ d p, mixDomain d p →
    ∃ i : Fin 12, i.val / 4 = d ∧ mixSign i p ∧ inCell mScale (mixRoot i) (mixCoords p) := by
  exact Proof.Mesh.mixEntry

/-- Leaf safety and preservation of the same real counterexample on contraction. -/
theorem Target.mixLocal :
  ∀ (i : Fin 12) (p : Mix),
    (∀ c, mixBad i p c → ∃ b, mixContract i c = some b ∧ mixBad i p b) ∧
    conserves (mixNode i) (mixBad i p) := by
  exact Proof.Mesh.mixLocal

/-- The real inequality is a separate, unconditional target. -/
theorem Target.mixed :
  ∀ d p, mixDomain d p → mixGoal p := by
  exact Proof.Mesh.mixed
