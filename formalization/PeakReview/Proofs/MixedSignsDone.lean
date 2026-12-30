module

public import PeakReview.Proofs.Root11
public import PeakReview.Proofs.GridT15.Part025
public import PeakReview.Proofs.Face19.Part00005
public import PeakReview.Proofs.Face23.Part00004

/-! Four signed terminal checks in the middle range with the two later rays in the sum orientation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh
open Lanes

theorem root19 : verifyTree (termNode 19) 144 (termRoot 19) = true :=
  Face19.from_clear (Normal.clear_of_rows Face19.domain Dual.Directions.Atlas.R19.checked)

theorem root23 : verifyTree (termNode 23) 144 (termRoot 23) = true :=
  Face23.from_clear (Normal.clear_of_rows Face23.domain Dual.Directions.Atlas.R23.checked)

theorem twoSums (i : Fin 32) (h : i=11 ∨ i=15 ∨ i=19 ∨ i=23) :
    verifyTree (termNode i) 144 (termRoot i) = true := by
  rcases h with rfl|rfl|rfl|rfl
  · exact root11
  · exact GridCalc.T15Check.checked
  · exact root19
  exact root23

