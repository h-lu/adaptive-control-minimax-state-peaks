module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N52

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w53 : List SectionWitness :=
  [.leaf ⟨false,0,-20,3,0,1⟩,
   .leaf ⟨false,0,-20,3,0,1⟩,
   .leaf ⟨false,0,-20,3,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-19,3,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-3,4,0,1⟩,
   .leaf ⟨true,0,-3,4,0,1⟩,
   .leaf ⟨true,0,-1,2,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-1,2,0,1⟩,
   .leaf ⟨true,0,-1,2,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-64,15,0,1⟩,
   .leaf ⟨false,0,-54,13,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,5,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,5,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩]

theorem key53 : holds ⟨.full,.mm,2,1⟩ := by
  apply batch_ok (ws := w53) geometric_valid
  decide +kernel
