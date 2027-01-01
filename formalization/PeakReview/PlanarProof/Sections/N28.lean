module

import all Mathlib.Data.List.Sort
public import PeakReview.PlanarProof.SectionBlocks

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Sections
open Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w28 : List SectionWitness :=
  [.leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-33,40,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-17,20,0,1⟩,
   .leaf ⟨false,0,-26,19,0,1⟩,
   .leaf ⟨false,0,-17,20,0,1⟩,
   .leaf ⟨false,0,-17,20,0,1⟩,
   .leaf ⟨false,0,-33,40,0,1⟩,
   .leaf ⟨false,0,-17,20,0,1⟩]

theorem key28_block0 : Scan.scan geometric ⟨.large,.mp,2,0⟩ (Lattice.pieces ⟨.large,.mp,2,0⟩) w28 = true := by decide +kernel

theorem key28 : Sparse.Pack.Section.holds ⟨.large,.mp,2,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid key28_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
