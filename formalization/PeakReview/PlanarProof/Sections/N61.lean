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

def w61 : List SectionWitness :=
  [.leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-11,5,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-7,2,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-7,2,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-21,8,0,1⟩,
   .leaf ⟨false,0,-7,2,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-16,5,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-16,5,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-16,5,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-106,21,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩]

theorem key61_block0 : Scan.scan geometric ⟨.wide,.mp,0,1⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.wide,.mp,0,1⟩))) (List.take 36 (List.take 72 w61)) = true := by decide +kernel

theorem key61_block36 : Scan.scan geometric ⟨.wide,.mp,0,1⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.wide,.mp,0,1⟩))) (List.drop 36 (List.take 72 w61)) = true := by decide +kernel

theorem key61_block72 : Scan.scan geometric ⟨.wide,.mp,0,1⟩ (List.drop 72 (Lattice.pieces ⟨.wide,.mp,0,1⟩)) (List.drop 72 w61) = true := by decide +kernel

theorem key61 : Sparse.Pack.Section.holds ⟨.wide,.mp,0,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key61_block0 key61_block36) key61_block72) rfl

end StatePeaks.Proof.PlanarProof.Sections
