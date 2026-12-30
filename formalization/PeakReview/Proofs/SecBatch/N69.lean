module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N68

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w69 : List SectionWitness :=
  [.leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-23,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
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
   .leaf ⟨false,0,-23,1,0,1⟩,
   .leaf ⟨false,0,-214,9,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-17,1,0,1⟩,
   .leaf ⟨false,0,-28,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-148,7,0,1⟩,
   .leaf ⟨false,0,-148,7,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-118,7,0,1⟩,
   .leaf ⟨false,0,-148,7,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-21,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-18,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-21,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-20,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩]

theorem key69 : holds ⟨.wide,.mm,1,1⟩ := by
  apply batch_ok (ws := w69) geometric_valid
  decide +kernel
