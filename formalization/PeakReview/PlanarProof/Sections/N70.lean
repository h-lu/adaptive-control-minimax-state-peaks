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

def w70 : List SectionWitness :=
  [.leaf ⟨false,0,-37,3,0,1⟩,
   .leaf ⟨false,0,-73,6,0,1⟩,
   .leaf ⟨false,0,-37,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-135,11,0,1⟩,
   .leaf ⟨false,0,-73,6,0,1⟩,
   .leaf ⟨false,0,-128,11,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,-19,5,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,1,3,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,1,3,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,1,3,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .split (.leaf ⟨false,2,252,85,9,85⟩) (.leaf ⟨false,0,3,1,0,1⟩),
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .split (.leaf ⟨false,3,98,39,7,156⟩) (.leaf ⟨false,0,3,1,0,1⟩),
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨true,0,1,1,0,1⟩,
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨true,0,1,1,0,1⟩,
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨false,0,3,1,0,1⟩,
   .split (.leaf ⟨false,2,118,41,15,41⟩) (.leaf ⟨true,0,1,1,0,1⟩),
   .leaf ⟨true,0,-1,1,0,1⟩,
   .split (.leaf ⟨false,3,55,31,7,62⟩) (.leaf ⟨true,0,1,1,0,1⟩),
   .split (.leaf ⟨false,2,252,85,9,85⟩) (.leaf ⟨false,0,3,1,0,1⟩),
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .split (.leaf ⟨false,3,98,39,7,156⟩) (.leaf ⟨false,0,3,1,0,1⟩),
   .leaf ⟨false,0,3,1,0,1⟩]

theorem key70_block0 : Scan.scan geometric ⟨.wide,.mm,2,0⟩ (List.take 36 (List.take 69 (Lattice.pieces ⟨.wide,.mm,2,0⟩))) (List.take 36 (List.take 69 w70)) = true := by decide +kernel

theorem key70_block36 : Scan.scan geometric ⟨.wide,.mm,2,0⟩ (List.drop 36 (List.take 69 (Lattice.pieces ⟨.wide,.mm,2,0⟩))) (List.drop 36 (List.take 69 w70)) = true := by decide +kernel

theorem key70_block69 : Scan.scan geometric ⟨.wide,.mm,2,0⟩ (List.drop 69 (Lattice.pieces ⟨.wide,.mm,2,0⟩)) (List.drop 69 w70) = true := by decide +kernel

theorem key70 : Sparse.Pack.Section.holds ⟨.wide,.mm,2,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 69 (PlanarProof.SectionBlocks.split 36 key70_block0 key70_block36) key70_block69) rfl

end StatePeaks.Proof.PlanarProof.Sections
