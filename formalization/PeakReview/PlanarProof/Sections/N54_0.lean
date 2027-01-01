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

def w54_0 : List SectionWitness :=
  [.leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-43,3,0,1⟩,
   .leaf ⟨false,0,17,23,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-43,3,0,1⟩,
   .leaf ⟨false,0,-43,3,0,1⟩,
   .leaf ⟨false,0,-43,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-38,1,0,1⟩,
   .leaf ⟨false,0,17,23,0,1⟩,
   .leaf ⟨false,0,17,23,0,1⟩,
   .leaf ⟨false,0,-3,4,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-3,4,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-3,4,0,1⟩,
   .leaf ⟨false,0,-3,4,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-3,4,0,1⟩,
   .leaf ⟨false,0,-3,4,0,1⟩,
   .leaf ⟨false,0,-21,4,0,1⟩]

theorem piece54_0_block0 : Scan.scan geometric ⟨.wide,.pp,0,0⟩ (Lattice.chunk ⟨.wide,.pp,0,0⟩ 0) w54_0 = true := by decide +kernel

theorem piece54_0 : Sparse.Pack.Section.complete ⟨.wide,.pp,0,0⟩ 0 :=
  PlanarProof.SectionBlocks.chunk piece54_0_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
