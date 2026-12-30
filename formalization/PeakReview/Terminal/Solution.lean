module

public import PeakReview.Proofs.MiddleFull

/-! Signed roots and contraction of the later domain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- All four real domains and all compatible signs, including equality faces. -/
theorem Target.termEntry :
  ∀ d h, termDomain d h →
    ∃ i : Fin 32, i.val / 8 = d ∧ termSign i h ∧ inCell tScale (termRoot i) (termCoords h) := by
  exact Proof.Mesh.termEntry

/-- A strict violation survives even the reverse cuts that apply only to violations. -/
theorem Target.termLocal :
  ∀ (i : Fin 32) (h : Later),
    (∀ c, termBad i h c → ∃ b, termContract i c = some b ∧ termBad i h b) ∧
    conserves (termNode i) (termBad i h) := by
  exact Proof.Mesh.termLocal

/-- The real inequality in all four domains is a separate, unconditional target. -/
theorem Target.terminal :
  ∀ d h, termDomain d h → termGoal h := by
  exact Proof.Mesh.Normal.terminal
