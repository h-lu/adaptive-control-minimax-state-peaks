module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N25

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w26 : List SectionWitness :=
  [.leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-5,18,0,1⟩,
   .leaf ⟨false,0,-5,18,0,1⟩,
   .leaf ⟨false,0,-5,18,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-5,18,0,1⟩,
   .leaf ⟨false,0,-3,11,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-50,23,0,1⟩,
   .leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-28,9,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-46,11,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-46,11,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-68,25,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,-9,1,0,1⟩,
   .leaf ⟨false,0,1,17,0,1⟩,
   .leaf ⟨false,0,5,38,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-38,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-25,4,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-37,4,0,1⟩,
   .leaf ⟨false,0,-37,4,0,1⟩,
   .leaf ⟨false,0,-25,4,0,1⟩,
   .leaf ⟨false,0,-122,11,0,1⟩]

theorem key26 : holds ⟨.large,.mp,1,0⟩ := by
  apply batch_ok (ws := w26) geometric_valid
  decide +kernel
