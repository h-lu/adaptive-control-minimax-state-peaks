module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N18

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w19 : List SectionWitness :=
  [.leaf ⟨false,0,-1,9,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,4,7,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,13,21,0,1⟩,
   .leaf ⟨false,0,7,20,0,1⟩,
   .leaf ⟨false,0,7,20,0,1⟩,
   .leaf ⟨false,0,4,7,0,1⟩,
   .leaf ⟨false,0,11,18,0,1⟩,
   .leaf ⟨false,0,13,21,0,1⟩,
   .leaf ⟨false,0,-1,9,0,1⟩,
   .leaf ⟨false,0,4,7,0,1⟩,
   .leaf ⟨false,0,1,7,0,1⟩,
   .leaf ⟨false,0,3,14,0,1⟩,
   .leaf ⟨false,0,-1,9,0,1⟩,
   .leaf ⟨false,0,3,14,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,4,7,0,1⟩,
   .leaf ⟨false,0,1,7,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,11,18,0,1⟩,
   .leaf ⟨false,0,1,7,0,1⟩]

theorem key19 : holds ⟨.large,.pp,0,1⟩ := by
  apply batch_ok (ws := w19) geometric_valid
  decide +kernel
