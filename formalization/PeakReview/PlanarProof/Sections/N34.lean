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

def w34 : List SectionWitness :=
  [.leaf ⟨false,4,6,5,1,1⟩,
   .leaf ⟨false,0,23,18,0,1⟩,
   .leaf ⟨false,0,16,17,0,1⟩,
   .leaf ⟨false,0,16,17,0,1⟩,
   .leaf ⟨false,0,16,17,0,1⟩]

theorem key34_block0 : Scan.scan geometric ⟨.large,.mm,2,0⟩ (Lattice.pieces ⟨.large,.mm,2,0⟩) w34 = true := by decide +kernel

theorem key34 : Sparse.Pack.Section.holds ⟨.large,.mm,2,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid key34_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
