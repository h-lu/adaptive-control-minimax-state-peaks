module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N19

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w20 : List SectionWitness :=
  [.leaf ⟨false,0,-67,16,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-11,4,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-173,58,0,1⟩,
   .leaf ⟨false,0,-11,4,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-113,24,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-173,58,0,1⟩,
   .leaf ⟨false,0,-11,4,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-67,16,0,1⟩,
   .leaf ⟨false,0,-67,16,0,1⟩,
   .leaf ⟨false,0,-67,16,0,1⟩,
   .leaf ⟨false,0,-67,16,0,1⟩,
   .leaf ⟨false,0,-173,58,0,1⟩,
   .leaf ⟨false,0,-103,38,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,6,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-113,24,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-113,24,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-19,4,0,1⟩,
   .leaf ⟨false,0,-113,24,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩,
   .leaf ⟨false,0,-41,8,0,1⟩]

theorem key20 : holds ⟨.large,.pp,1,0⟩ := by
  apply batch_ok (ws := w20) geometric_valid
  decide +kernel
