module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N51

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w52 : List SectionWitness :=
  [.leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-17,3,0,1⟩,
   .leaf ⟨false,0,-117,22,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,-45,19,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,7,6,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩]

theorem key52 : holds ⟨.full,.mm,2,0⟩ := by
  apply batch_ok (ws := w52) geometric_valid
  decide +kernel
