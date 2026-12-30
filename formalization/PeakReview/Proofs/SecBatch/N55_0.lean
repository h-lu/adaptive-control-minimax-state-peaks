module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N54_3

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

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

theorem piece55_0 : complete ⟨.wide,.pp,0,1⟩ 0 := by
  apply piece_ok (ws := w55_0)
  decide +kernel
