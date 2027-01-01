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

def w26 : List SectionWitness :=
  [.leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-5,18,0,1⟩,
   .leaf ⟨false,0,-5,18,0,1⟩,
   .leaf ⟨false,0,-5,18,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-5,18,0,1⟩,
   .leaf ⟨false,0,-3,11,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-50,23,0,1⟩,
   .leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-46,11,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-46,11,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,1,17,0,1⟩,
   .leaf ⟨false,0,5,38,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-38,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-25,4,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-37,4,0,1⟩,
   .leaf ⟨false,0,-37,4,0,1⟩,
   .leaf ⟨false,0,-25,4,0,1⟩,
   .leaf ⟨false,0,-122,11,0,1⟩]

theorem key26_block0 : Scan.scan geometric ⟨.large,.mp,1,0⟩ (List.take 36 (Lattice.pieces ⟨.large,.mp,1,0⟩)) (List.take 36 w26) = true := by decide +kernel

theorem key26_block36 : Scan.scan geometric ⟨.large,.mp,1,0⟩ (List.drop 36 (Lattice.pieces ⟨.large,.mp,1,0⟩)) (List.drop 36 w26) = true := by decide +kernel

theorem key26 : Sparse.Pack.Section.holds ⟨.large,.mp,1,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 36 key26_block0 key26_block36) rfl

end StatePeaks.Proof.PlanarProof.Sections
