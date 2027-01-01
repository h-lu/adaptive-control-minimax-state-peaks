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

def w56 : List SectionWitness :=
  [.leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,3,2,0,1⟩,
   .leaf ⟨false,0,3,2,0,1⟩,
   .leaf ⟨false,0,-27,1,0,1⟩,
   .leaf ⟨false,0,3,2,0,1⟩,
   .leaf ⟨false,0,3,2,0,1⟩,
   .leaf ⟨false,0,-27,1,0,1⟩,
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨false,0,3,2,0,1⟩,
   .leaf ⟨false,0,-139,1,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-139,1,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-19,3,0,1⟩,
   .leaf ⟨false,0,-19,2,0,1⟩,
   .leaf ⟨false,0,-19,3,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-14,9,0,1⟩,
   .leaf ⟨false,0,-14,9,0,1⟩,
   .leaf ⟨false,0,-8,5,0,1⟩,
   .leaf ⟨false,0,-8,5,0,1⟩,
   .leaf ⟨false,0,-8,5,0,1⟩,
   .leaf ⟨false,0,-8,5,0,1⟩,
   .leaf ⟨false,0,-8,5,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-19,2,0,1⟩,
   .leaf ⟨false,0,-19,3,0,1⟩,
   .leaf ⟨false,0,-19,3,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-7,4,0,1⟩,
   .leaf ⟨false,0,-7,4,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-19,3,0,1⟩,
   .leaf ⟨false,0,-19,2,0,1⟩,
   .leaf ⟨false,0,-19,3,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-25,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-27,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-27,1,0,1⟩,
   .leaf ⟨false,0,-25,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-25,1,0,1⟩,
   .leaf ⟨false,0,-33,1,0,1⟩,
   .leaf ⟨false,0,-33,1,0,1⟩,
   .leaf ⟨false,0,-25,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-19,2,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-19,2,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩]

theorem key56_block0 : Scan.scan geometric ⟨.wide,.pp,1,0⟩ (List.take 36 (List.take 72 (Lattice.pieces ⟨.wide,.pp,1,0⟩))) (List.take 36 (List.take 72 w56)) = true := by decide +kernel

theorem key56_block36 : Scan.scan geometric ⟨.wide,.pp,1,0⟩ (List.drop 36 (List.take 72 (Lattice.pieces ⟨.wide,.pp,1,0⟩))) (List.drop 36 (List.take 72 w56)) = true := by decide +kernel

theorem key56_block72 : Scan.scan geometric ⟨.wide,.pp,1,0⟩ (List.drop 72 (Lattice.pieces ⟨.wide,.pp,1,0⟩)) (List.drop 72 w56) = true := by decide +kernel

theorem key56 : Sparse.Pack.Section.holds ⟨.wide,.pp,1,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 key56_block0 key56_block36) key56_block72) rfl

end StatePeaks.Proof.PlanarProof.Sections
