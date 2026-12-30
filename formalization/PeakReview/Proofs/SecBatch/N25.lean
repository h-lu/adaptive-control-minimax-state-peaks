module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N24

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w25 : List SectionWitness :=
  [.leaf ⟨false,0,-27,13,0,1⟩,
   .leaf ⟨false,0,1,4,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,4,0,1⟩,
   .leaf ⟨false,0,7,20,0,1⟩,
   .leaf ⟨false,0,-79,33,0,1⟩,
   .leaf ⟨false,0,-9,14,0,1⟩,
   .leaf ⟨false,0,-1,5,0,1⟩,
   .leaf ⟨false,0,-1,5,0,1⟩,
   .leaf ⟨false,0,-27,13,0,1⟩,
   .leaf ⟨false,0,-9,5,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-27,13,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-9,14,0,1⟩,
   .leaf ⟨false,0,-9,5,0,1⟩]

theorem key25 : holds ⟨.large,.mp,0,1⟩ := by
  apply batch_ok (ws := w25) geometric_valid
  decide +kernel
