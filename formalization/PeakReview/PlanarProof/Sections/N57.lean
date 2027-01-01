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

def w57 : List SectionWitness :=
  [.leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,9,2,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-138,1,0,1⟩,
   .leaf ⟨false,0,-16,1,0,1⟩,
   .leaf ⟨false,0,-95,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-16,1,0,1⟩,
   .leaf ⟨false,0,-106,1,0,1⟩,
   .leaf ⟨false,0,-16,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-95,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-17,4,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-17,4,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-7,3,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-7,3,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-16,3,0,1⟩,
   .leaf ⟨false,0,-17,2,0,1⟩,
   .leaf ⟨false,0,-16,3,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-32,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-2,5,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-2,5,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-17,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩]

theorem key57_block0 : Scan.scan geometric ⟨.wide,.pp,1,1⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.wide,.pp,1,1⟩))) (List.take 36 (List.take 72 w57)) = true := by decide +kernel

theorem key57_block36 : Scan.scan geometric ⟨.wide,.pp,1,1⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.wide,.pp,1,1⟩))) (List.drop 36 (List.take 72 w57)) = true := by decide +kernel

theorem key57_block72 : Scan.scan geometric ⟨.wide,.pp,1,1⟩ (List.drop 72 (Lattice.pieces ⟨.wide,.pp,1,1⟩)) (List.drop 72 w57) = true := by decide +kernel

theorem key57 : Sparse.Pack.Section.holds ⟨.wide,.pp,1,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key57_block0 key57_block36) key57_block72) rfl

end StatePeaks.Proof.PlanarProof.Sections
