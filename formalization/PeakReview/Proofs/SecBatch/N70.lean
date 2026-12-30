module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N69

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w70 : List SectionWitness :=
  [.leaf ⟨false,0,-37,3,0,1⟩,
   .leaf ⟨false,0,-73,6,0,1⟩,
   .leaf ⟨false,0,-37,3,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-135,11,0,1⟩,
   .leaf ⟨false,0,-73,6,0,1⟩,
   .leaf ⟨false,0,-128,11,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,-19,5,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,1,3,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,1,3,0,1⟩,
   .leaf ⟨false,0,-5,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,1,3,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,4,3,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .split (.leaf ⟨false,2,252,85,9,85⟩) (.leaf ⟨false,0,3,1,0,1⟩),
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .split (.leaf ⟨false,3,98,39,7,156⟩) (.leaf ⟨false,0,3,1,0,1⟩),
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨true,0,1,1,0,1⟩,
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨true,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨true,0,1,1,0,1⟩,
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨false,0,3,1,0,1⟩,
   .split (.leaf ⟨false,2,118,41,15,41⟩) (.leaf ⟨true,0,1,1,0,1⟩),
   .leaf ⟨true,0,-1,1,0,1⟩,
   .split (.leaf ⟨false,3,55,31,7,62⟩) (.leaf ⟨true,0,1,1,0,1⟩),
   .split (.leaf ⟨false,2,252,85,9,85⟩) (.leaf ⟨false,0,3,1,0,1⟩),
   .leaf ⟨false,0,3,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .split (.leaf ⟨false,3,98,39,7,156⟩) (.leaf ⟨false,0,3,1,0,1⟩),
   .leaf ⟨false,0,3,1,0,1⟩]

theorem key70 : holds ⟨.wide,.mm,2,0⟩ := by
  apply batch_ok (ws := w70) geometric_valid
  decide +kernel
