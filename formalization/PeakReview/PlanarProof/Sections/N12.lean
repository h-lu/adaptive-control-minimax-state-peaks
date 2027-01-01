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

def w12 : List SectionWitness :=
  [.leaf ⟨false,0,-68,7,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-31,3,0,1⟩,
   .leaf ⟨false,0,-31,3,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩]

theorem key12_block0 : Scan.scan geometric ⟨.capped,.mm,0,0⟩ (Lattice.pieces ⟨.capped,.mm,0,0⟩) w12 = true := by decide +kernel

theorem key12 : Sparse.Pack.Section.holds ⟨.capped,.mm,0,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid key12_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
