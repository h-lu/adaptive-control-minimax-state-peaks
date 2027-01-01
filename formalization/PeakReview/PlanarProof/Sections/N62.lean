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

def w62 : List SectionWitness :=
  [.leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-13,2,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,137,98,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-16,1,0,1⟩,
   .leaf ⟨false,0,-16,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-16,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,19,25,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-25,1,0,1⟩,
   .leaf ⟨false,0,-25,1,0,1⟩,
   .leaf ⟨false,0,-25,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-547,36,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,19,25,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-26,3,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-19,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-38,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-61,8,0,1⟩,
   .leaf ⟨false,0,-61,8,0,1⟩,
   .leaf ⟨false,0,19,25,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,3,19,21,2,21⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-42,1,0,1⟩,
   .leaf ⟨false,0,-42,1,0,1⟩,
   .leaf ⟨false,3,19,21,2,21⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-13,2,0,1⟩,
   .leaf ⟨false,0,-13,2,0,1⟩,
   .leaf ⟨false,0,-13,2,0,1⟩,
   .leaf ⟨false,0,-13,2,0,1⟩,
   .leaf ⟨false,0,19,25,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-25,1,0,1⟩,
   .leaf ⟨false,0,-25,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-19,1,0,1⟩,
   .leaf ⟨false,0,-19,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .split (.leaf ⟨false,3,19,21,2,21⟩) (.split (.leaf ⟨false,3,-1,21,1,21⟩) (.leaf ⟨false,0,-5,3,0,1⟩)),
   .leaf ⟨false,0,-42,1,0,1⟩,
   .split (.leaf ⟨false,3,19,21,2,21⟩) (.split (.leaf ⟨false,3,-1,21,1,21⟩) (.leaf ⟨false,0,-3,1,0,1⟩)),
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩]

theorem key62_block0 : Scan.scan geometric ⟨.wide,.mp,1,0⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.wide,.mp,1,0⟩))) (List.take 36 (List.take 72 w62)) = true := by decide +kernel

theorem key62_block36 : Scan.scan geometric ⟨.wide,.mp,1,0⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.wide,.mp,1,0⟩))) (List.drop 36 (List.take 72 w62)) = true := by decide +kernel

theorem key62_block72 : Scan.scan geometric ⟨.wide,.mp,1,0⟩ (List.take 36 (List.drop 72 (Lattice.pieces ⟨.wide,.mp,1,0⟩))) (List.take 36 (List.drop 72 w62)) = true := by decide +kernel

theorem key62_block108 : Scan.scan geometric ⟨.wide,.mp,1,0⟩ (List.drop 36 (List.drop 72 (Lattice.pieces ⟨.wide,.mp,1,0⟩))) (List.drop 36 (List.drop 72 w62)) = true := by decide +kernel

theorem key62 : Sparse.Pack.Section.holds ⟨.wide,.mp,1,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key62_block0 key62_block36) (PlanarProof.SectionBlocks.split 36 key62_block72 key62_block108)) rfl

end StatePeaks.Proof.PlanarProof.Sections
