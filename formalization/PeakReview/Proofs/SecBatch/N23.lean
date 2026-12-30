module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N22

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w23 : List SectionWitness :=
  [.leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-49,38,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-17,16,0,1⟩,
   .leaf ⟨false,0,-17,16,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-17,16,0,1⟩]

theorem key23 : holds ⟨.large,.pp,2,1⟩ := by
  apply batch_ok (ws := w23) geometric_valid
  decide +kernel
