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

def w69 : List SectionWitness :=
  [.leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-23,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-23,1,0,1⟩,
   .leaf ⟨false,0,-214,9,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-28,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-148,7,0,1⟩,
   .leaf ⟨false,0,-148,7,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-118,7,0,1⟩,
   .leaf ⟨false,0,-148,7,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-21,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-21,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩]

theorem key69_block0 : Scan.scan geometric ⟨.wide,.mm,1,1⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.wide,.mm,1,1⟩))) (List.take 36 (List.take 72 w69)) = true := by decide +kernel

theorem key69_block36 : Scan.scan geometric ⟨.wide,.mm,1,1⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.wide,.mm,1,1⟩))) (List.drop 36 (List.take 72 w69)) = true := by decide +kernel

theorem key69_block72 : Scan.scan geometric ⟨.wide,.mm,1,1⟩ (List.drop 72 (Lattice.pieces ⟨.wide,.mm,1,1⟩)) (List.drop 72 w69) = true := by decide +kernel

theorem key69 : Sparse.Pack.Section.holds ⟨.wide,.mm,1,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key69_block0 key69_block36) key69_block72) rfl

end StatePeaks.Proof.PlanarProof.Sections
