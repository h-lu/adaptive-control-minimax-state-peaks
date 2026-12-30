module

public import PeakReview.Proofs.LargeOnly
public import PeakReview.Proofs.SecAll
public import PeakReview.Proofs.GridT24.Part042
public import PeakReview.Proofs.GridT25.Part003
public import PeakReview.Proofs.GridT26.Part006
public import PeakReview.Proofs.GridT27.Part000
public import PeakReview.Proofs.GridT28.Part033
public import PeakReview.Proofs.GridT29.Part002
public import PeakReview.Proofs.GridT30.Part005
public import PeakReview.Proofs.GridT31.Part000

/-! The fourth domain and the single-observation section check suffice for the entire nine-step nonextension assertion. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem largeCheck : Mesh.largeCheck := by
  intro i hi
  have h : i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by
    omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact GridCalc.T24Check.checked
  · exact GridCalc.T25Check.checked
  · exact GridCalc.T26Check.checked
  · exact GridCalc.T27Check.checked
  · exact GridCalc.T28Check.checked
  · exact GridCalc.T29Check.checked
  · exact GridCalc.T30Check.checked
  exact GridCalc.T31Check.checked

theorem nonextension : Claim.nonextension :=
  Plane.Blocks.Large.nonextension largeCheck
    (Plane.Blocks.large_of_trees Sparse.Pack.Section.sectionTrees)

