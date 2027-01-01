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

def w02 : List SectionWitness :=
  [.leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-60,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-75,2,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-44,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-2,5,0,1⟩,
   .leaf ⟨false,0,-2,5,0,1⟩,
   .leaf ⟨false,0,-2,5,0,1⟩,
   .leaf ⟨false,0,-2,5,0,1⟩,
   .leaf ⟨false,0,-2,5,0,1⟩,
   .leaf ⟨false,0,-2,5,0,1⟩,
   .leaf ⟨false,0,-2,5,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-75,2,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩]

theorem key02_block0 : Scan.scan geometric ⟨.capped,.pp,1,0⟩ (List.take 36 (Lattice.pieces ⟨.capped,.pp,1,0⟩)) (List.take 36 w02) = true := by decide +kernel

theorem key02_block36 : Scan.scan geometric ⟨.capped,.pp,1,0⟩ (List.drop 36 (Lattice.pieces ⟨.capped,.pp,1,0⟩)) (List.drop 36 w02) = true := by decide +kernel

theorem key02 : Sparse.Pack.Section.holds ⟨.capped,.pp,1,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 36 key02_block0 key02_block36) rfl

end StatePeaks.Proof.PlanarProof.Sections
