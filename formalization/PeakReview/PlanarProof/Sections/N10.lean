module

import all Mathlib.Data.List.Sort
public import PeakReview.PlanarProof.SectionStaged

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Sections
open Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w10 : List SectionWitness :=
  [.leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-33,14,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-231,178,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-19,12,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-141,34,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-759,482,0,1⟩,
   .leaf ⟨false,0,-19,12,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .split (.split (.split (.leaf ⟨false,0,-2,1,0,1⟩) (.leaf ⟨false,0,-49,25,0,1⟩)) (.leaf ⟨false,0,-13,9,0,1⟩)) (.leaf ⟨false,0,-1,1,0,1⟩),
   .leaf ⟨false,0,-12,7,0,1⟩,
   .leaf ⟨false,0,-29,15,0,1⟩,
   .split (.leaf ⟨false,0,-2,1,0,1⟩) (.leaf ⟨false,0,-3,2,0,1⟩),
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-38,31,0,1⟩,
   .leaf ⟨false,0,-38,31,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .split (.split (.split (.leaf ⟨true,0,-31,81,0,1⟩) (.leaf ⟨true,0,1,25,0,1⟩)) (.leaf ⟨false,0,-4,3,0,1⟩)) (.leaf ⟨false,0,-1,1,0,1⟩),
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .split (.leaf ⟨true,0,-3,11,0,1⟩) (.leaf ⟨false,0,-4,3,0,1⟩),
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-38,31,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-19,12,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-38,31,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-33,14,0,1⟩,
   .leaf ⟨false,0,-33,14,0,1⟩,
   .leaf ⟨false,0,-33,14,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-231,178,0,1⟩,
   .leaf ⟨false,0,-231,178,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-43,14,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-223,28,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-11,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-781,102,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-56,15,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-85,13,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-43,14,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩]

theorem key10_block0 : Scan.scan controlled ⟨.capped,.mp,2,0⟩ (List.take 32 (List.take 64 (Lattice.pieces ⟨.capped,.mp,2,0⟩))) (List.take 32 (List.take 64 w10)) = true := by
  refine Staged.atIndex 25 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem key10_block32 : Scan.scan controlled ⟨.capped,.mp,2,0⟩ (List.drop 32 (List.take 64 (Lattice.pieces ⟨.capped,.mp,2,0⟩))) (List.drop 32 (List.take 64 w10)) = true := by
  refine Staged.atIndex 3 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

theorem key10_block64 : Scan.scan controlled ⟨.capped,.mp,2,0⟩ (List.take 36 (List.drop 64 (Lattice.pieces ⟨.capped,.mp,2,0⟩))) (List.take 36 (List.drop 64 w10)) = true := by decide +kernel

theorem key10_block100 : Scan.scan controlled ⟨.capped,.mp,2,0⟩ (List.drop 36 (List.drop 64 (Lattice.pieces ⟨.capped,.mp,2,0⟩))) (List.drop 36 (List.drop 64 w10)) = true := by decide +kernel

theorem key10 : Sparse.Pack.Section.holds ⟨.capped,.mp,2,0⟩ :=
  PlanarProof.SectionBlocks.all controlled_valid (PlanarProof.SectionBlocks.split 64 (PlanarProof.SectionBlocks.split 32 key10_block0 key10_block32) (PlanarProof.SectionBlocks.split 36 key10_block64 key10_block100)) rfl

end StatePeaks.Proof.PlanarProof.Sections
