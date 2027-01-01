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

def w24 : List SectionWitness :=
  [.leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,3,4,0,1⟩,
   .leaf ⟨false,0,3,4,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,3,4,0,1⟩,
   .leaf ⟨false,0,3,4,0,1⟩,
   .leaf ⟨false,0,17,18,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-19,5,0,1⟩,
   .leaf ⟨false,0,-19,5,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-12,5,0,1⟩,
   .leaf ⟨false,0,-137,69,0,1⟩,
   .leaf ⟨false,0,-137,69,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-12,5,0,1⟩,
   .leaf ⟨false,0,-12,5,0,1⟩]

theorem key24_block0 : Scan.scan geometric ⟨.large,.mp,0,0⟩ (Lattice.pieces ⟨.large,.mp,0,0⟩) w24 = true := by decide +kernel

theorem key24 : Sparse.Pack.Section.holds ⟨.large,.mp,0,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid key24_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
