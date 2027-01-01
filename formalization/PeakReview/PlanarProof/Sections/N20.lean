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

def w20 : List SectionWitness :=
  [.leaf ⟨false,0,-67,16,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-11,4,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-173,58,0,1⟩,
   .leaf ⟨false,0,-11,4,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-113,24,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-173,58,0,1⟩,
   .leaf ⟨false,0,-11,4,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-67,16,0,1⟩,
   .leaf ⟨false,0,-67,16,0,1⟩,
   .leaf ⟨false,0,-67,16,0,1⟩,
   .leaf ⟨false,0,-67,16,0,1⟩,
   .leaf ⟨false,0,-173,58,0,1⟩,
   .leaf ⟨false,0,-103,38,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-113,24,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-113,24,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-113,24,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩]

theorem key20_block0 : Scan.scan geometric ⟨.large,.pp,1,0⟩ (List.take 36 (Lattice.pieces ⟨.large,.pp,1,0⟩)) (List.take 36 w20) = true := by decide +kernel

theorem key20_block36 : Scan.scan geometric ⟨.large,.pp,1,0⟩ (List.drop 36 (Lattice.pieces ⟨.large,.pp,1,0⟩)) (List.drop 36 w20) = true := by decide +kernel

theorem key20 : Sparse.Pack.Section.holds ⟨.large,.pp,1,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 36 key20_block0 key20_block36) rfl

end StatePeaks.Proof.PlanarProof.Sections
