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

def w44 : List SectionWitness :=
  [.leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-31,10,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,3,4,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,2,5,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-269,36,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,2,5,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-5,4,0,1⟩,
   .leaf ⟨false,0,-5,4,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-23,6,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-37,4,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-4,5,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-5,4,0,1⟩,
   .leaf ⟨false,0,-5,4,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-65,16,0,1⟩,
   .leaf ⟨false,0,-65,16,0,1⟩,
   .leaf ⟨false,0,1,9,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .split (.leaf ⟨false,0,-11,8,0,1⟩) (.split (.leaf ⟨false,0,-1,1,0,1⟩) (.split (.split (.leaf ⟨false,0,-3,2,0,1⟩) (.leaf ⟨false,0,-7,9,0,1⟩)) (.leaf ⟨false,0,0,1,0,1⟩))),
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .split (.leaf ⟨false,0,-3,2,0,1⟩) (.split (.leaf ⟨false,0,-1,1,0,1⟩) (.split (.split (.leaf ⟨false,0,-3,2,0,1⟩) (.leaf ⟨false,0,-7,9,0,1⟩)) (.leaf ⟨false,0,0,1,0,1⟩))),
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-31,10,0,1⟩,
   .leaf ⟨false,0,-31,10,0,1⟩,
   .leaf ⟨false,0,-31,10,0,1⟩,
   .leaf ⟨false,0,-31,10,0,1⟩,
   .leaf ⟨false,0,2,5,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-37,4,0,1⟩,
   .leaf ⟨false,0,-37,4,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .split (.split (.leaf ⟨false,0,-1,1,0,1⟩) (.split (.split (.leaf ⟨false,0,-19,17,0,1⟩) (.leaf ⟨false,0,-7,9,0,1⟩)) (.leaf ⟨false,0,0,1,0,1⟩))) (.split (.split (.leaf ⟨false,0,-19,17,0,1⟩) (.leaf ⟨false,0,-1,2,0,1⟩)) (.leaf ⟨false,0,-4,3,0,1⟩)),
   .leaf ⟨false,0,-20,1,0,1⟩,
   .split (.split (.leaf ⟨false,0,-1,1,0,1⟩) (.split (.split (.leaf ⟨false,0,-15,13,0,1⟩) (.leaf ⟨false,0,-7,9,0,1⟩)) (.leaf ⟨false,0,0,1,0,1⟩))) (.split (.split (.leaf ⟨false,0,-15,13,0,1⟩) (.leaf ⟨false,0,-1,2,0,1⟩)) (.leaf ⟨false,0,-3,2,0,1⟩)),
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩]

theorem key44_block0 : Scan.scan geometric ⟨.full,.mp,1,0⟩ (List.take 36 (List.take 68 (Lattice.pieces ⟨.full,.mp,1,0⟩))) (List.take 36 (List.take 68 w44)) = true := by decide +kernel

theorem key44_block36 : Scan.scan geometric ⟨.full,.mp,1,0⟩ (List.drop 36 (List.take 68 (Lattice.pieces ⟨.full,.mp,1,0⟩))) (List.drop 36 (List.take 68 w44)) = true := by decide +kernel

theorem key44_block68 : Scan.scan geometric ⟨.full,.mp,1,0⟩ (List.take 32 (List.drop 68 (Lattice.pieces ⟨.full,.mp,1,0⟩))) (List.take 32 (List.drop 68 w44)) = true := by decide +kernel

theorem key44_block100 : Scan.scan geometric ⟨.full,.mp,1,0⟩ (List.drop 32 (List.drop 68 (Lattice.pieces ⟨.full,.mp,1,0⟩))) (List.drop 32 (List.drop 68 w44)) = true := by decide +kernel

theorem key44 : Sparse.Pack.Section.holds ⟨.full,.mp,1,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 68 (PlanarProof.SectionBlocks.split 36 key44_block0 key44_block36) (PlanarProof.SectionBlocks.split 32 key44_block68 key44_block100)) rfl

end StatePeaks.Proof.PlanarProof.Sections
