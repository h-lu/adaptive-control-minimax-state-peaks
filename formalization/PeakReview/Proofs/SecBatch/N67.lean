module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N66

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w67 : List SectionWitness :=
  [.leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩]

theorem key67 : holds ⟨.wide,.mm,0,1⟩ := by
  apply batch_ok (ws := w67) geometric_valid
  decide +kernel
