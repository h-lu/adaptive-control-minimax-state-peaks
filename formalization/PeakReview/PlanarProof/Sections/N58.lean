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

def w58 : List SectionWitness :=
  [.leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-112,17,0,1⟩,
   .leaf ⟨false,0,-18,5,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-58,15,0,1⟩,
   .leaf ⟨false,0,-58,15,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-5,7,0,1⟩,
   .leaf ⟨false,0,-5,7,0,1⟩,
   .leaf ⟨false,0,-5,7,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-5,7,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-5,7,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-62,19,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-62,19,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-7,9,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-29,10,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-5,7,0,1⟩,
   .leaf ⟨false,0,-5,7,0,1⟩,
   .leaf ⟨false,0,-5,7,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-5,7,0,1⟩,
   .leaf ⟨false,0,-7,9,0,1⟩,
   .leaf ⟨false,0,-5,7,0,1⟩,
   .leaf ⟨false,0,-76,11,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-13,2,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-7,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-9,5,0,1⟩,
   .leaf ⟨false,0,-9,5,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-13,14,0,1⟩,
   .leaf ⟨false,0,-13,14,0,1⟩,
   .leaf ⟨false,0,-7,9,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-16,9,0,1⟩,
   .leaf ⟨false,0,-16,9,0,1⟩,
   .leaf ⟨false,0,-7,9,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩]

theorem key58_block0 : Scan.scan geometric ⟨.wide,.pp,2,0⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.wide,.pp,2,0⟩))) (List.take 36 (List.take 72 w58)) = true := by decide +kernel

theorem key58_block36 : Scan.scan geometric ⟨.wide,.pp,2,0⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.wide,.pp,2,0⟩))) (List.drop 36 (List.take 72 w58)) = true := by decide +kernel

theorem key58_block72 : Scan.scan geometric ⟨.wide,.pp,2,0⟩ (List.take 36 (List.drop 72 (Lattice.pieces ⟨.wide,.pp,2,0⟩))) (List.take 36 (List.drop 72 w58)) = true := by decide +kernel

theorem key58_block108 : Scan.scan geometric ⟨.wide,.pp,2,0⟩ (List.drop 36 (List.drop 72 (Lattice.pieces ⟨.wide,.pp,2,0⟩))) (List.drop 36 (List.drop 72 w58)) = true := by decide +kernel

theorem key58 : Sparse.Pack.Section.holds ⟨.wide,.pp,2,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key58_block0 key58_block36) (PlanarProof.SectionBlocks.split 36 key58_block72 key58_block108)) rfl

end StatePeaks.Proof.PlanarProof.Sections
