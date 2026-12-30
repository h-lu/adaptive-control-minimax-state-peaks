module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N11

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w12 : List SectionWitness :=
  [.leaf ⟨false,0,-68,7,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-31,3,0,1⟩,
   .leaf ⟨false,0,-31,3,0,1⟩,
   .leaf ⟨false,0,-8,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩]

theorem key12 : holds ⟨.capped,.mm,0,0⟩ := by
  apply batch_ok (ws := w12) geometric_valid
  decide +kernel
