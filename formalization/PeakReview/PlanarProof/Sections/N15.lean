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

def w15 : List SectionWitness :=
  [.leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-23,2,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-23,2,0,1⟩,
   .leaf ⟨false,0,-107,9,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-21,2,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-39,4,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-31,3,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-21,2,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩]

theorem key15_block0 : Scan.scan geometric ⟨.capped,.mm,1,1⟩ (Lattice.pieces ⟨.capped,.mm,1,1⟩) w15 = true := by decide +kernel

theorem key15 : Sparse.Pack.Section.holds ⟨.capped,.mm,1,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid key15_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
