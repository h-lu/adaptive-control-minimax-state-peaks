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

def w16 : List SectionWitness :=
  [.leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-117,22,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-13,7,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-7,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩]

theorem key16_block0 : Scan.scan geometric ⟨.capped,.mm,2,0⟩ (List.take 36 (Lattice.pieces ⟨.capped,.mm,2,0⟩)) (List.take 36 w16) = true := by decide +kernel

theorem key16_block36 : Scan.scan geometric ⟨.capped,.mm,2,0⟩ (List.drop 36 (Lattice.pieces ⟨.capped,.mm,2,0⟩)) (List.drop 36 w16) = true := by decide +kernel

theorem key16 : Sparse.Pack.Section.holds ⟨.capped,.mm,2,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 36 key16_block0 key16_block36) rfl

end StatePeaks.Proof.PlanarProof.Sections
