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

def w60 : List SectionWitness :=
  [.leaf ⟨false,0,-12,5,0,1⟩,
   .leaf ⟨false,0,-12,5,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-12,5,0,1⟩,
   .leaf ⟨false,0,-47,7,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-47,7,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-16,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-16,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,3,2,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-15,1,0,1⟩,
   .leaf ⟨false,0,-15,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-26,25,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-6,5,0,1⟩,
   .leaf ⟨false,0,-6,5,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-27,1,0,1⟩,
   .leaf ⟨false,0,-34,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-15,1,0,1⟩,
   .leaf ⟨false,0,-22,3,0,1⟩,
   .leaf ⟨false,0,-22,3,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-15,1,0,1⟩,
   .leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩]

theorem key60_block0 : Scan.scan geometric ⟨.wide,.mp,0,0⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.wide,.mp,0,0⟩))) (List.take 36 (List.take 72 w60)) = true := by decide +kernel

theorem key60_block36 : Scan.scan geometric ⟨.wide,.mp,0,0⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.wide,.mp,0,0⟩))) (List.drop 36 (List.take 72 w60)) = true := by decide +kernel

theorem key60_block72 : Scan.scan geometric ⟨.wide,.mp,0,0⟩ (List.drop 72 (Lattice.pieces ⟨.wide,.mp,0,0⟩)) (List.drop 72 w60) = true := by decide +kernel

theorem key60 : Sparse.Pack.Section.holds ⟨.wide,.mp,0,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key60_block0 key60_block36) key60_block72) rfl

end StatePeaks.Proof.PlanarProof.Sections
