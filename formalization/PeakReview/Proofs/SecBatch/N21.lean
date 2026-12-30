module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N20

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w21 : List SectionWitness :=
  [.leaf ⟨false,0,-19,8,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,2,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-19,8,0,1⟩,
   .leaf ⟨false,0,-19,8,0,1⟩,
   .leaf ⟨false,0,-1,5,0,1⟩,
   .leaf ⟨false,0,-5,6,0,1⟩,
   .leaf ⟨false,0,-1,5,0,1⟩,
   .leaf ⟨false,0,-1,5,0,1⟩,
   .leaf ⟨false,0,-5,6,0,1⟩,
   .leaf ⟨false,0,-7,4,0,1⟩,
   .leaf ⟨false,0,-19,8,0,1⟩,
   .leaf ⟨false,0,-19,8,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-1,3,0,1⟩,
   .leaf ⟨false,0,-7,4,0,1⟩,
   .leaf ⟨false,0,-7,4,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-33,8,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-13,6,0,1⟩,
   .leaf ⟨false,0,-33,8,0,1⟩,
   .leaf ⟨false,0,-13,6,0,1⟩,
   .leaf ⟨false,0,-13,6,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-41,12,0,1⟩,
   .leaf ⟨false,0,-5,6,0,1⟩,
   .leaf ⟨false,0,-7,4,0,1⟩,
   .leaf ⟨false,0,-41,12,0,1⟩,
   .leaf ⟨false,0,-7,4,0,1⟩,
   .leaf ⟨false,0,-7,4,0,1⟩,
   .leaf ⟨false,0,-19,8,0,1⟩,
   .leaf ⟨false,0,-19,8,0,1⟩,
   .split (.leaf ⟨false,0,1,1,0,1⟩) (.split (.leaf ⟨false,0,1,1,0,1⟩) (.split (.leaf ⟨false,4,1,1,1,4⟩) (.split (.leaf ⟨false,4,1,1,1,4⟩) (.split (.leaf ⟨false,4,1,1,1,4⟩) (.leaf ⟨false,0,-71,12,0,1⟩))))),
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-19,8,0,1⟩,
   .leaf ⟨false,0,-19,8,0,1⟩,
   .leaf ⟨false,0,-19,8,0,1⟩,
   .leaf ⟨false,0,-19,8,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-33,8,0,1⟩,
   .leaf ⟨false,0,-33,8,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-41,12,0,1⟩,
   .leaf ⟨false,0,-41,12,0,1⟩]

theorem key21 : holds ⟨.large,.pp,1,1⟩ := by
  apply batch_ok (ws := w21) geometric_valid
  decide +kernel
