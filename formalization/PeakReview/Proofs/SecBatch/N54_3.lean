module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N54_2

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w54_3 : List SectionWitness :=
  [.leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-569,519,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-569,519,0,1⟩,
   .leaf ⟨false,0,-563,13,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-569,519,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-569,519,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-569,519,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-569,519,0,1⟩,
   .leaf ⟨false,0,-847,225,0,1⟩,
   .leaf ⟨false,0,-8999,309,0,1⟩,
   .leaf ⟨false,0,-563,13,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-847,225,0,1⟩,
   .leaf ⟨false,0,-1063,42,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-43,21,0,1⟩,
   .leaf ⟨false,0,-299,189,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-569,519,0,1⟩,
   .leaf ⟨false,0,-43,21,0,1⟩,
   .leaf ⟨false,0,-299,189,0,1⟩,
   .leaf ⟨false,0,-371,141,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-569,519,0,1⟩,
   .leaf ⟨false,0,-847,225,0,1⟩,
   .leaf ⟨false,0,-847,225,0,1⟩,
   .leaf ⟨false,0,-563,13,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-43,21,0,1⟩,
   .leaf ⟨false,0,-43,21,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-43,21,0,1⟩,
   .leaf ⟨false,0,-43,21,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-847,225,0,1⟩,
   .leaf ⟨false,0,-847,225,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-43,21,0,1⟩,
   .leaf ⟨false,0,-43,21,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-43,21,0,1⟩,
   .leaf ⟨false,0,-43,21,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-407,105,0,1⟩,
   .leaf ⟨false,0,-407,105,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩,
   .leaf ⟨false,0,-17,15,0,1⟩]

theorem piece54_3 : complete ⟨.wide,.pp,0,0⟩ 3 := by
  apply piece_ok (ws := w54_3)
  decide +kernel

theorem key54 : holds ⟨.wide,.pp,0,0⟩ :=
  four (by decide +kernel) piece54_0 piece54_1 piece54_2 piece54_3
