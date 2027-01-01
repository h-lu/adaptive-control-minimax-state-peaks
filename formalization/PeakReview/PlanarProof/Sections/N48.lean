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

def w48 : List SectionWitness :=
  [.leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-68,7,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-31,3,0,1⟩,
   .leaf ⟨false,0,-31,3,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-48,5,0,1⟩,
   .leaf ⟨false,0,-48,5,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩]

theorem key48_block0 : Scan.scan geometric ⟨.full,.mm,0,0⟩ (List.take 36 (Lattice.pieces ⟨.full,.mm,0,0⟩)) (List.take 36 w48) = true := by decide +kernel

theorem key48_block36 : Scan.scan geometric ⟨.full,.mm,0,0⟩ (List.drop 36 (Lattice.pieces ⟨.full,.mm,0,0⟩)) (List.drop 36 w48) = true := by decide +kernel

theorem key48 : Sparse.Pack.Section.holds ⟨.full,.mm,0,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 36 key48_block0 key48_block36) rfl

end StatePeaks.Proof.PlanarProof.Sections
