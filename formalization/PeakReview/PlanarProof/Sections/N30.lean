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

def w30 : List SectionWitness :=
  [.leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩]

theorem key30_block0 : Scan.scan geometric ⟨.large,.mm,0,0⟩ (Lattice.pieces ⟨.large,.mm,0,0⟩) w30 = true := by decide +kernel

theorem key30 : Sparse.Pack.Section.holds ⟨.large,.mm,0,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid key30_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
