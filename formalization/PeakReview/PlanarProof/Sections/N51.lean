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

def w51 : List SectionWitness :=
  [.leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-23,2,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-23,2,0,1⟩,
   .leaf ⟨false,0,-107,9,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-17,2,0,1⟩,
   .leaf ⟨false,0,-14,1,0,1⟩,
   .leaf ⟨false,0,-23,3,0,1⟩,
   .leaf ⟨false,0,-89,12,0,1⟩,
   .leaf ⟨false,0,-54,7,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-74,7,0,1⟩,
   .leaf ⟨false,0,-74,7,0,1⟩,
   .leaf ⟨false,0,-23,3,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-59,7,0,1⟩,
   .leaf ⟨false,0,-74,7,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-21,2,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-39,4,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-31,3,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-21,2,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-23,3,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-23,3,0,1⟩,
   .leaf ⟨false,0,-23,3,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-31,3,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-31,3,0,1⟩,
   .leaf ⟨false,0,-31,3,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩]

theorem key51_block0 : Scan.scan geometric ⟨.full,.mm,1,1⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.full,.mm,1,1⟩))) (List.take 36 (List.take 72 w51)) = true := by decide +kernel

theorem key51_block36 : Scan.scan geometric ⟨.full,.mm,1,1⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.full,.mm,1,1⟩))) (List.drop 36 (List.take 72 w51)) = true := by decide +kernel

theorem key51_block72 : Scan.scan geometric ⟨.full,.mm,1,1⟩ (List.drop 72 (Lattice.pieces ⟨.full,.mm,1,1⟩)) (List.drop 72 w51) = true := by decide +kernel

theorem key51 : Sparse.Pack.Section.holds ⟨.full,.mm,1,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key51_block0 key51_block36) key51_block72) rfl

end StatePeaks.Proof.PlanarProof.Sections
