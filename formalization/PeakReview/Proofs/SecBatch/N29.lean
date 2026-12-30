module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N28

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w29 : List SectionWitness :=
  [.leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨true,4,1,7,1,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩]

theorem key29 : holds ⟨.large,.mp,2,1⟩ := by
  apply batch_ok (ws := w29) geometric_valid
  decide +kernel
