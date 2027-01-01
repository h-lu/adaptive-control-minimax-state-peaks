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

def w35 : List SectionWitness :=
  [.leaf ⟨true,4,-1,4,1,1⟩,
   .leaf ⟨true,4,-1,4,1,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩]

theorem key35_block0 : Scan.scan geometric ⟨.large,.mm,2,1⟩ (Lattice.pieces ⟨.large,.mm,2,1⟩) w35 = true := by decide +kernel

theorem key35 : Sparse.Pack.Section.holds ⟨.large,.mm,2,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid key35_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
