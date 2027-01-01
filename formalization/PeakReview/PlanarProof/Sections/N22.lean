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

def w22 : List SectionWitness :=
  [.leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,4,-6,7,1,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-17,20,0,1⟩,
   .leaf ⟨false,0,-17,20,0,1⟩,
   .leaf ⟨false,0,-33,40,0,1⟩,
   .leaf ⟨false,0,-17,20,0,1⟩]

theorem key22_block0 : Scan.scan geometric ⟨.large,.pp,2,0⟩ (Lattice.pieces ⟨.large,.pp,2,0⟩) w22 = true := by decide +kernel

theorem key22 : Sparse.Pack.Section.holds ⟨.large,.pp,2,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid key22_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
