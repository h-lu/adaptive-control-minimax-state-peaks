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

def w66 : List SectionWitness :=
  [.leaf ⟨false,0,-21,1,0,1⟩,
   .leaf ⟨false,0,-141,7,0,1⟩,
   .leaf ⟨false,0,-15,1,0,1⟩,
   .leaf ⟨false,0,-15,1,0,1⟩,
   .leaf ⟨false,0,-15,1,0,1⟩,
   .leaf ⟨false,0,-15,1,0,1⟩,
   .leaf ⟨false,0,-15,1,0,1⟩,
   .leaf ⟨false,0,-15,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-15,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-21,1,0,1⟩,
   .leaf ⟨false,0,-21,1,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-97,5,0,1⟩,
   .leaf ⟨false,0,-97,5,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩]

theorem key66_block0 : Scan.scan geometric ⟨.wide,.mm,0,0⟩ (List.take 36 (Lattice.pieces ⟨.wide,.mm,0,0⟩)) (List.take 36 w66) = true := by decide +kernel

theorem key66_block36 : Scan.scan geometric ⟨.wide,.mm,0,0⟩ (List.drop 36 (Lattice.pieces ⟨.wide,.mm,0,0⟩)) (List.drop 36 w66) = true := by decide +kernel

theorem key66 : Sparse.Pack.Section.holds ⟨.wide,.mm,0,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 36 key66_block0 key66_block36) rfl

end StatePeaks.Proof.PlanarProof.Sections
