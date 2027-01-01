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

def w36 : List SectionWitness :=
  [.leaf ⟨false,0,-6,5,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-6,5,0,1⟩,
   .leaf ⟨false,0,-8,5,0,1⟩,
   .leaf ⟨false,0,-6,5,0,1⟩,
   .leaf ⟨false,0,-31,21,0,1⟩,
   .leaf ⟨false,0,-6,5,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-23,13,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,3,4,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-26,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-37,9,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-13,5,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩]

theorem key36_block0 : Scan.scan geometric ⟨.full,.pp,0,0⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.full,.pp,0,0⟩))) (List.take 36 (List.take 72 w36)) = true := by decide +kernel

theorem key36_block36 : Scan.scan geometric ⟨.full,.pp,0,0⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.full,.pp,0,0⟩))) (List.drop 36 (List.take 72 w36)) = true := by decide +kernel

theorem key36_block72 : Scan.scan geometric ⟨.full,.pp,0,0⟩ (List.drop 72 (Lattice.pieces ⟨.full,.pp,0,0⟩)) (List.drop 72 w36) = true := by decide +kernel

theorem key36 : Sparse.Pack.Section.holds ⟨.full,.pp,0,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key36_block0 key36_block36) key36_block72) rfl

end StatePeaks.Proof.PlanarProof.Sections
