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

def w53 : List SectionWitness :=
  [.leaf ⟨false,0,-20,3,0,1⟩,
   .leaf ⟨false,0,-20,3,0,1⟩,
   .leaf ⟨false,0,-20,3,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-19,3,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-3,4,0,1⟩,
   .leaf ⟨true,0,-3,4,0,1⟩,
   .leaf ⟨true,0,-1,2,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-1,2,0,1⟩,
   .leaf ⟨true,0,-1,2,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-64,15,0,1⟩,
   .leaf ⟨false,0,-54,13,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,5,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,5,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩]

theorem key53_block0 : Scan.scan geometric ⟨.full,.mm,2,1⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.full,.mm,2,1⟩))) (List.take 36 (List.take 72 w53)) = true := by decide +kernel

theorem key53_block36 : Scan.scan geometric ⟨.full,.mm,2,1⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.full,.mm,2,1⟩))) (List.drop 36 (List.take 72 w53)) = true := by decide +kernel

theorem key53_block72 : Scan.scan geometric ⟨.full,.mm,2,1⟩ (List.drop 72 (Lattice.pieces ⟨.full,.mm,2,1⟩)) (List.drop 72 w53) = true := by decide +kernel

theorem key53 : Sparse.Pack.Section.holds ⟨.full,.mm,2,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key53_block0 key53_block36) key53_block72) rfl

end StatePeaks.Proof.PlanarProof.Sections
