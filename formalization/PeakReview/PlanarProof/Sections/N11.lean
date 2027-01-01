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

def w11 : List SectionWitness :=
  [.leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-19,7,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-68,13,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-12,7,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-19,7,0,1⟩,
   .leaf ⟨false,0,-19,7,0,1⟩,
   .leaf ⟨false,0,-19,7,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-108,71,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-9,5,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-9,5,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-9,5,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-108,71,0,1⟩,
   .leaf ⟨false,0,-108,71,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-29,4,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-29,4,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-14,5,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-14,5,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-56,15,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩]

theorem key11_block0 : Scan.scan geometric ⟨.capped,.mp,2,1⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.capped,.mp,2,1⟩))) (List.take 36 (List.take 72 w11)) = true := by decide +kernel

theorem key11_block36 : Scan.scan geometric ⟨.capped,.mp,2,1⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.capped,.mp,2,1⟩))) (List.drop 36 (List.take 72 w11)) = true := by decide +kernel

theorem key11_block72 : Scan.scan geometric ⟨.capped,.mp,2,1⟩ (List.take 36 (List.drop 72 (Lattice.pieces ⟨.capped,.mp,2,1⟩))) (List.take 36 (List.drop 72 w11)) = true := by decide +kernel

theorem key11_block108 : Scan.scan geometric ⟨.capped,.mp,2,1⟩ (List.drop 36 (List.drop 72 (Lattice.pieces ⟨.capped,.mp,2,1⟩))) (List.drop 36 (List.drop 72 w11)) = true := by decide +kernel

theorem key11 : Sparse.Pack.Section.holds ⟨.capped,.mp,2,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key11_block0 key11_block36) (PlanarProof.SectionBlocks.split 36 key11_block72 key11_block108)) rfl

end StatePeaks.Proof.PlanarProof.Sections
