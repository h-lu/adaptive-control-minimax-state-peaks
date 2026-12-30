module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N17

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w18 : List SectionWitness :=
  [.leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,3,4,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,-6,7,0,1⟩,
   .leaf ⟨false,4,0,1,1,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,2,3,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,-6,7,0,1⟩,
   .leaf ⟨false,4,0,1,1,1⟩,
   .leaf ⟨false,0,-6,7,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-3,5,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-6,7,0,1⟩,
   .leaf ⟨false,0,-6,7,0,1⟩]

theorem key18 : holds ⟨.large,.pp,0,0⟩ := by
  apply batch_ok (ws := w18) geometric_valid
  decide +kernel
