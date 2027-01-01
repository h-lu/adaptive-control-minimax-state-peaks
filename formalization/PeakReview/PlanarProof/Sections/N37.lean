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

def w37 : List SectionWitness :=
  [.leaf ⟨false,0,-25,31,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩]

theorem key37_block0 : Scan.scan geometric ⟨.full,.pp,0,1⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.full,.pp,0,1⟩))) (List.take 36 (List.take 72 w37)) = true := by decide +kernel

theorem key37_block36 : Scan.scan geometric ⟨.full,.pp,0,1⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.full,.pp,0,1⟩))) (List.drop 36 (List.take 72 w37)) = true := by decide +kernel

theorem key37_block72 : Scan.scan geometric ⟨.full,.pp,0,1⟩ (List.drop 72 (Lattice.pieces ⟨.full,.pp,0,1⟩)) (List.drop 72 w37) = true := by decide +kernel

theorem key37 : Sparse.Pack.Section.holds ⟨.full,.pp,0,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key37_block0 key37_block36) key37_block72) rfl

end StatePeaks.Proof.PlanarProof.Sections
