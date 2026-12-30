module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N33

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w34 : List SectionWitness :=
  [.leaf ⟨false,4,6,5,1,1⟩,
   .leaf ⟨false,0,23,18,0,1⟩,
   .leaf ⟨false,0,16,17,0,1⟩,
   .leaf ⟨false,0,16,17,0,1⟩,
   .leaf ⟨false,0,16,17,0,1⟩]

theorem key34 : holds ⟨.large,.mm,2,0⟩ := by
  apply batch_ok (ws := w34) geometric_valid
  decide +kernel
