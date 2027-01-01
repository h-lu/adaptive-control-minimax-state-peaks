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

def w39 : List SectionWitness :=
  [.leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-7,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-7,2,0,1⟩,
   .leaf ⟨false,0,-7,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,9,4,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-69,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-95,2,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-53,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-95,2,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-17,8,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-17,8,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-7,6,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-7,6,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-17,4,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-7,2,0,1⟩,
   .leaf ⟨false,0,-7,2,0,1⟩,
   .leaf ⟨false,0,-7,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-7,2,0,1⟩,
   .leaf ⟨false,0,-7,2,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-16,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-11,4,0,1⟩,
   .leaf ⟨false,0,-11,4,0,1⟩,
   .leaf ⟨false,0,-11,4,0,1⟩,
   .leaf ⟨false,0,-1,5,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,5,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-17,4,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩]

theorem key39_block0 : Scan.scan geometric ⟨.full,.pp,1,1⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.full,.pp,1,1⟩))) (List.take 36 (List.take 72 w39)) = true := by decide +kernel

theorem key39_block36 : Scan.scan geometric ⟨.full,.pp,1,1⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.full,.pp,1,1⟩))) (List.drop 36 (List.take 72 w39)) = true := by decide +kernel

theorem key39_block72 : Scan.scan geometric ⟨.full,.pp,1,1⟩ (List.drop 72 (Lattice.pieces ⟨.full,.pp,1,1⟩)) (List.drop 72 w39) = true := by decide +kernel

theorem key39 : Sparse.Pack.Section.holds ⟨.full,.pp,1,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key39_block0 key39_block36) key39_block72) rfl

end StatePeaks.Proof.PlanarProof.Sections
