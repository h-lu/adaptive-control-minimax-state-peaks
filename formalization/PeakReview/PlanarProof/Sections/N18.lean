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

def w18 : List SectionWitness :=
  [.leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,3,4,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,-6,7,0,1⟩,
   .leaf ⟨false,4,0,1,1,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,-6,7,0,1⟩,
   .leaf ⟨false,4,0,1,1,1⟩,
   .leaf ⟨false,0,-6,7,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-6,7,0,1⟩,
   .leaf ⟨false,0,-6,7,0,1⟩]

theorem key18_block0 : Scan.scan geometric ⟨.large,.pp,0,0⟩ (Lattice.pieces ⟨.large,.pp,0,0⟩) w18 = true := by decide +kernel

theorem key18 : Sparse.Pack.Section.holds ⟨.large,.pp,0,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid key18_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
