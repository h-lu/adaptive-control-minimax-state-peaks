module

public import PeakReview.Proofs.MiddleCover
public import PeakReview.Proofs.Atlas.R09.Part0001
public import PeakReview.Proofs.Atlas.R10.Part0014
public import PeakReview.Proofs.Atlas.R11.Part0000
public import PeakReview.Proofs.Atlas.R13.Part0005
public import PeakReview.Proofs.Atlas.R14.Part0012
public import PeakReview.Proofs.Atlas.R15.Part0000
public import PeakReview.Proofs.Atlas.R17.Part0001
public import PeakReview.Proofs.Atlas.R19.Part0000
public import PeakReview.Proofs.Atlas.R21.Part0008
public import PeakReview.Proofs.Atlas.R22.Part0013
public import PeakReview.Proofs.Atlas.R23.Part0000

/-! Eleven signed roots with complete proofs of closure on every narrow cell. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal
open Mesh.Dual.Directions

theorem first_group (i : Fin 32) (hm : middle i) (h₈ : i ≠ 8) (h₁₂ : i ≠ 12)
    (h₁₆ : i ≠ 16) (h₁₈ : i ≠ 18) (h₂₀ : i ≠ 20) : Depth.clear i 250 := by
  apply clear_of_rows hm
  have hh : i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 17 ∨ i = 19 ∨
      i = 21 ∨ i = 22 ∨ i = 23 := by unfold middle at hm;omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Atlas.R09.checked
  · exact Atlas.R10.checked
  · exact Atlas.R11.checked
  · exact Atlas.R13.checked
  · exact Atlas.R14.checked
  · exact Atlas.R15.checked
  · exact Atlas.R17.checked
  · exact Atlas.R19.checked
  · exact Atlas.R21.checked
  · exact Atlas.R22.checked
  exact Atlas.R23.checked

