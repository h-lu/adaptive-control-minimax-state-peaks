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

def w19 : List SectionWitness :=
  [.leaf ⟨false,0,-1,9,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,4,7,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,13,21,0,1⟩,
   .leaf ⟨false,0,7,20,0,1⟩,
   .leaf ⟨false,0,7,20,0,1⟩,
   .leaf ⟨false,0,4,7,0,1⟩,
   .leaf ⟨false,0,11,18,0,1⟩,
   .leaf ⟨false,0,13,21,0,1⟩,
   .leaf ⟨false,0,-1,9,0,1⟩,
   .leaf ⟨false,0,4,7,0,1⟩,
   .leaf ⟨false,0,1,7,0,1⟩,
   .leaf ⟨false,0,3,14,0,1⟩,
   .leaf ⟨false,0,-1,9,0,1⟩,
   .leaf ⟨false,0,3,14,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,4,7,0,1⟩,
   .leaf ⟨false,0,1,7,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,11,18,0,1⟩,
   .leaf ⟨false,0,1,7,0,1⟩]

theorem key19_block0 : Scan.scan geometric ⟨.large,.pp,0,1⟩ (Lattice.pieces ⟨.large,.pp,0,1⟩) w19 = true := by decide +kernel

theorem key19 : Sparse.Pack.Section.holds ⟨.large,.pp,0,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid key19_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
