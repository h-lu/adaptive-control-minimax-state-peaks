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

def w55_0 : List SectionWitness :=
  [.leaf ⟨false,0,-22,3,0,1⟩,
   .leaf ⟨false,0,-22,3,0,1⟩,
   .leaf ⟨false,0,-22,3,0,1⟩,
   .leaf ⟨false,0,-22,3,0,1⟩,
   .leaf ⟨false,0,-22,3,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,48,25,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,48,25,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,5,9,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩]

theorem piece55_0_block0 : Scan.scan geometric ⟨.wide,.pp,0,1⟩ (Lattice.chunk ⟨.wide,.pp,0,1⟩ 0) w55_0 = true := by decide +kernel

theorem piece55_0 : Sparse.Pack.Section.complete ⟨.wide,.pp,0,1⟩ 0 :=
  PlanarProof.SectionBlocks.chunk piece55_0_block0 rfl

end StatePeaks.Proof.PlanarProof.Sections
