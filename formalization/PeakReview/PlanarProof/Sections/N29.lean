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

def w29 : List SectionWitness :=
  [.leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨true,4,1,7,1,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩]

theorem key29_block0 : Scan.scan geometric ⟨.large,.mp,2,1⟩ (Lattice.pieces ⟨.large,.mp,2,1⟩) w29 = true := by decide +kernel

theorem key29 : Sparse.Pack.Section.holds ⟨.large,.mp,2,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid key29_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
