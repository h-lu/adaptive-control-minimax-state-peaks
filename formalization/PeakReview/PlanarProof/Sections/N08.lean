module

import all Mathlib.Data.List.Sort
public import PeakReview.PlanarProof.SectionStaged

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Sections
open Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w08 : List SectionWitness :=
  [.leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-31,10,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-269,36,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-2,5,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-26,7,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .split (.split (.split (.leaf ⟨false,0,-1,1,0,1⟩) (.leaf ⟨false,0,-24,25,0,1⟩)) (.leaf ⟨false,0,-4,9,0,1⟩)) (.leaf ⟨false,0,0,1,0,1⟩),
   .split (.leaf ⟨false,0,-1,1,0,1⟩) (.leaf ⟨false,0,-1,2,0,1⟩),
   .split (.split (.split (.leaf ⟨false,0,-1,1,0,1⟩) (.leaf ⟨false,0,-24,25,0,1⟩)) (.leaf ⟨false,0,-4,9,0,1⟩)) (.leaf ⟨false,0,0,1,0,1⟩),
   .split (.leaf ⟨false,0,-1,1,0,1⟩) (.leaf ⟨false,0,-1,2,0,1⟩),
   .leaf ⟨false,0,-31,10,0,1⟩,
   .leaf ⟨false,0,-31,10,0,1⟩,
   .leaf ⟨false,0,-31,10,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-15,2,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-53,6,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-303,28,0,1⟩,
   .leaf ⟨false,0,-53,6,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-15,2,0,1⟩,
   .leaf ⟨false,0,-15,2,0,1⟩,
   .leaf ⟨false,0,-13,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩]

theorem key08_block0 : Scan.scan controlled ⟨.capped,.mp,1,0⟩ (List.take 29 (Lattice.pieces ⟨.capped,.mp,1,0⟩)) (List.take 29 w08) = true := by
  refine Staged.atIndex 26 ?_ ?_ ?_ ?_ ?_
    (Staged.atIndex 1 ?_ ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

theorem key08_block29 : Scan.scan controlled ⟨.capped,.mp,1,0⟩ (List.drop 29 (Lattice.pieces ⟨.capped,.mp,1,0⟩)) (List.drop 29 w08) = true := by decide +kernel

theorem key08 : Sparse.Pack.Section.holds ⟨.capped,.mp,1,0⟩ :=
  PlanarProof.SectionBlocks.all controlled_valid (PlanarProof.SectionBlocks.split 29 key08_block0 key08_block29) rfl

end StatePeaks.Proof.PlanarProof.Sections
