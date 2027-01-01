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

def w38 : List SectionWitness :=
  [.leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,27,40,0,1⟩,
   .leaf ⟨false,0,27,40,0,1⟩,
   .leaf ⟨false,0,-14,1,0,1⟩,
   .leaf ⟨false,0,3,4,0,1⟩,
   .leaf ⟨false,0,27,40,0,1⟩,
   .leaf ⟨false,0,-14,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,27,40,0,1⟩,
   .leaf ⟨false,0,-70,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-70,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-11,3,0,1⟩,
   .leaf ⟨false,0,-21,4,0,1⟩,
   .leaf ⟨false,0,-11,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-7,9,0,1⟩,
   .leaf ⟨false,0,-7,9,0,1⟩,
   .leaf ⟨false,0,-4,5,0,1⟩,
   .leaf ⟨false,0,-4,5,0,1⟩,
   .leaf ⟨false,0,-4,5,0,1⟩,
   .leaf ⟨false,0,-4,5,0,1⟩,
   .leaf ⟨false,0,-4,5,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-21,4,0,1⟩,
   .leaf ⟨false,0,-11,3,0,1⟩,
   .leaf ⟨false,0,-11,3,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-7,8,0,1⟩,
   .leaf ⟨false,0,-7,8,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-11,3,0,1⟩,
   .leaf ⟨false,0,-21,4,0,1⟩,
   .leaf ⟨false,0,-11,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-14,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-14,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-21,4,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-21,4,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩]

theorem key38_block0 : Scan.scan geometric ⟨.full,.pp,1,0⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.full,.pp,1,0⟩))) (List.take 36 (List.take 72 w38)) = true := by decide +kernel

theorem key38_block36 : Scan.scan geometric ⟨.full,.pp,1,0⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.full,.pp,1,0⟩))) (List.drop 36 (List.take 72 w38)) = true := by decide +kernel

theorem key38_block72 : Scan.scan geometric ⟨.full,.pp,1,0⟩ (List.drop 72 (Lattice.pieces ⟨.full,.pp,1,0⟩)) (List.drop 72 w38) = true := by decide +kernel

theorem key38 : Sparse.Pack.Section.holds ⟨.full,.pp,1,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key38_block0 key38_block36) key38_block72) rfl

end StatePeaks.Proof.PlanarProof.Sections
