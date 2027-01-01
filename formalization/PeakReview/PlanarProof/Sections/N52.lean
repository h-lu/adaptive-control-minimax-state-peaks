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

def w52 : List SectionWitness :=
  [.leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-117,22,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,-45,19,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩]

theorem key52_block0 : Scan.scan geometric ⟨.full,.mm,2,0⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.full,.mm,2,0⟩))) (List.take 36 (List.take 72 w52)) = true := by decide +kernel

theorem key52_block36 : Scan.scan geometric ⟨.full,.mm,2,0⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.full,.mm,2,0⟩))) (List.drop 36 (List.take 72 w52)) = true := by decide +kernel

theorem key52_block72 : Scan.scan geometric ⟨.full,.mm,2,0⟩ (List.drop 72 (Lattice.pieces ⟨.full,.mm,2,0⟩)) (List.drop 72 w52) = true := by decide +kernel

theorem key52 : Sparse.Pack.Section.holds ⟨.full,.mm,2,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key52_block0 key52_block36) key52_block72) rfl

end StatePeaks.Proof.PlanarProof.Sections
