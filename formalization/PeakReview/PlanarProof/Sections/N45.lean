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

def w45 : List SectionWitness :=
  [.leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-18,5,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-11,2,0,1⟩,
   .leaf ⟨false,0,-18,5,0,1⟩,
   .leaf ⟨false,0,-18,5,0,1⟩,
   .leaf ⟨false,0,-18,5,0,1⟩,
   .leaf ⟨false,0,-18,5,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-18,5,0,1⟩,
   .leaf ⟨false,0,-18,5,0,1⟩,
   .leaf ⟨false,0,-18,5,0,1⟩,
   .leaf ⟨false,0,-18,5,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,8,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,8,0,1⟩,
   .leaf ⟨false,0,-1,8,0,1⟩,
   .leaf ⟨false,0,-17,140,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-9,8,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .split (.split (.leaf ⟨false,0,-1,4,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.split (.split (.leaf ⟨false,0,0,1,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,0,1,0,1⟩)),
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .split (.split (.leaf ⟨false,0,-1,4,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.split (.split (.leaf ⟨false,0,0,1,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,0,1,0,1⟩)),
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,8,0,1⟩,
   .leaf ⟨false,0,-1,8,0,1⟩,
   .leaf ⟨false,0,-17,140,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-2,9,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-2,9,0,1⟩,
   .leaf ⟨false,0,-2,9,0,1⟩,
   .leaf ⟨false,0,-2,9,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-2,9,0,1⟩,
   .leaf ⟨false,0,-2,9,0,1⟩,
   .leaf ⟨false,0,-2,9,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .split (.split (.split (.split (.split (.leaf ⟨false,0,-1,4,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.split (.split (.split (.leaf ⟨false,0,-1,4,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩))) (.split (.split (.split (.split (.leaf ⟨false,0,-1,4,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.split (.split (.split (.leaf ⟨false,0,-1,4,0,1⟩) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.leaf ⟨false,0,-1,4,0,1⟩))) (.split (.split (.leaf ⟨false,0,1,1,0,1⟩) (.leaf ⟨false,0,-1,4,0,1⟩)) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.leaf ⟨false,0,-9,2,0,1⟩))))) (.split (.split (.split (.leaf ⟨false,0,-1,4,0,1⟩) (.split (.leaf ⟨false,0,-3,8,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩))) (.split (.split (.leaf ⟨false,0,-9,2,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,-9,2,0,1⟩))) (.split (.split (.split (.leaf ⟨false,0,-7,1,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,-7,1,0,1⟩)) (.leaf ⟨false,0,-15,1,0,1⟩))))),
   .leaf ⟨false,0,-1,4,0,1⟩,
   .split (.split (.split (.split (.split (.leaf ⟨false,0,-1,4,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.split (.split (.split (.leaf ⟨false,0,-1,4,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩))) (.split (.split (.split (.split (.leaf ⟨false,0,-1,4,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.split (.split (.split (.leaf ⟨false,0,-1,4,0,1⟩) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.leaf ⟨false,0,-1,4,0,1⟩))) (.split (.split (.leaf ⟨false,0,1,1,0,1⟩) (.leaf ⟨false,0,-1,4,0,1⟩)) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.leaf ⟨false,0,-9,2,0,1⟩))))) (.split (.split (.split (.leaf ⟨false,0,-1,4,0,1⟩) (.split (.leaf ⟨false,0,-3,8,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩))) (.split (.split (.leaf ⟨false,0,-9,2,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,-9,2,0,1⟩))) (.split (.split (.split (.leaf ⟨false,0,-7,1,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,-7,1,0,1⟩)) (.leaf ⟨false,0,-15,1,0,1⟩))))),
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .split (.leaf ⟨false,0,1,1,0,1⟩) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.split (.split (.split (.leaf ⟨false,0,-3,2,0,1⟩) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.leaf ⟨false,0,-3,2,0,1⟩))) (.split (.split (.leaf ⟨false,0,1,1,0,1⟩) (.leaf ⟨false,0,-3,2,0,1⟩)) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.leaf ⟨false,0,-13,2,0,1⟩))))) (.split (.split (.split (.leaf ⟨false,0,-2,3,0,1⟩) (.split (.leaf ⟨false,0,-2,3,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩))) (.split (.split (.leaf ⟨false,0,-13,2,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,-13,2,0,1⟩))) (.split (.split (.split (.leaf ⟨false,0,-7,1,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,-7,1,0,1⟩)) (.leaf ⟨false,0,-15,1,0,1⟩))))),
   .leaf ⟨false,0,-3,2,0,1⟩,
   .split (.leaf ⟨false,0,1,1,0,1⟩) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.split (.split (.split (.leaf ⟨false,0,-3,2,0,1⟩) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.leaf ⟨false,0,-3,2,0,1⟩))) (.split (.split (.leaf ⟨false,0,1,1,0,1⟩) (.leaf ⟨false,0,-3,2,0,1⟩)) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.leaf ⟨false,0,-13,2,0,1⟩))))) (.split (.split (.split (.leaf ⟨false,0,-2,3,0,1⟩) (.split (.leaf ⟨false,0,-2,3,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩))) (.split (.split (.leaf ⟨false,0,-13,2,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,-13,2,0,1⟩))) (.split (.split (.split (.leaf ⟨false,0,-7,1,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,-7,1,0,1⟩)) (.leaf ⟨false,0,-15,1,0,1⟩))))),
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩]

theorem key45_block0 : Scan.scan geometric ⟨.full,.mp,1,1⟩ (List.take 36 (List.take 64 (List.take 106 (Lattice.pieces ⟨.full,.mp,1,1⟩)))) (List.take 36 (List.take 64 (List.take 106 w45))) = true := by decide +kernel

theorem key45_block36 : Scan.scan geometric ⟨.full,.mp,1,1⟩ (List.drop 36 (List.take 64 (List.take 106 (Lattice.pieces ⟨.full,.mp,1,1⟩)))) (List.drop 36 (List.take 64 (List.take 106 w45))) = true := by decide +kernel

theorem key45_block64 : Scan.scan geometric ⟨.full,.mp,1,1⟩ (List.take 36 (List.drop 64 (List.take 106 (Lattice.pieces ⟨.full,.mp,1,1⟩)))) (List.take 36 (List.drop 64 (List.take 106 w45))) = true := by decide +kernel

theorem key45_block100 : Scan.scan geometric ⟨.full,.mp,1,1⟩ (List.drop 36 (List.drop 64 (List.take 106 (Lattice.pieces ⟨.full,.mp,1,1⟩)))) (List.drop 36 (List.drop 64 (List.take 106 w45))) = true := by decide +kernel

theorem key45_block106 : Scan.scan geometric ⟨.full,.mp,1,1⟩ (List.take 7 (List.take 11 (List.drop 106 (Lattice.pieces ⟨.full,.mp,1,1⟩)))) (List.take 7 (List.take 11 (List.drop 106 w45))) = true := by decide +kernel

theorem key45_block113 : Scan.scan geometric ⟨.full,.mp,1,1⟩ (List.drop 7 (List.take 11 (List.drop 106 (Lattice.pieces ⟨.full,.mp,1,1⟩)))) (List.drop 7 (List.take 11 (List.drop 106 w45))) = true := by decide +kernel

theorem key45_block117 : Scan.scan geometric ⟨.full,.mp,1,1⟩ (List.drop 11 (List.drop 106 (Lattice.pieces ⟨.full,.mp,1,1⟩))) (List.drop 11 (List.drop 106 w45)) = true := by decide +kernel

theorem key45 : Sparse.Pack.Section.holds ⟨.full,.mp,1,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 106 (PlanarProof.SectionBlocks.split 64 (PlanarProof.SectionBlocks.split 36 key45_block0 key45_block36) (PlanarProof.SectionBlocks.split 36 key45_block64 key45_block100)) (PlanarProof.SectionBlocks.split 11 (PlanarProof.SectionBlocks.split 7 key45_block106 key45_block113) key45_block117)) rfl

end StatePeaks.Proof.PlanarProof.Sections
