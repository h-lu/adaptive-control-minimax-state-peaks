module

import all Mathlib.Data.List.Sort
public import PeakReview.Proofs.SecBatch.N55_2

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w55_3 : List SectionWitness :=
  [.leaf ⟨false,0,-274,141,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩))),
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩))),
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩)))),
   .leaf ⟨false,0,-42,25,0,1⟩,
   .leaf ⟨false,0,-274,141,0,1⟩,
   .leaf ⟨false,0,-274,141,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩))),
   .leaf ⟨false,0,-42,25,0,1⟩,
   .leaf ⟨false,0,-274,141,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩))),
   .leaf ⟨false,0,-42,25,0,1⟩,
   .leaf ⟨false,0,-42,25,0,1⟩,
   .leaf ⟨false,0,-274,141,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩)))),
   .leaf ⟨false,0,-42,25,0,1⟩,
   .leaf ⟨false,0,-42,25,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,-442,225,0,1⟩,
   .leaf ⟨false,0,-442,225,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩)),
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩),
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩),
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩)),
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩),
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩),
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,1306,1647,0,1⟩) (.split (.leaf ⟨false,0,98,303,0,1⟩) (.split (.leaf ⟨false,0,98,303,0,1⟩) (.leaf ⟨false,0,-134,63,0,1⟩))),
   .split (.leaf ⟨false,0,202,279,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩))),
   .split (.leaf ⟨false,0,1306,1647,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩))),
   .split (.leaf ⟨false,0,1306,1647,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩)))),
   .split (.leaf ⟨false,0,98,303,0,1⟩) (.leaf ⟨false,0,-10,21,0,1⟩),
   .split (.leaf ⟨false,0,98,303,0,1⟩) (.split (.leaf ⟨false,0,98,303,0,1⟩) (.leaf ⟨false,0,-3734,819,0,1⟩)),
   .split (.leaf ⟨false,0,98,303,0,1⟩) (.split (.leaf ⟨false,0,98,303,0,1⟩) (.leaf ⟨false,0,-14,5,0,1⟩)),
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩))),
   .split (.leaf ⟨false,0,98,303,0,1⟩) (.leaf ⟨false,0,-10,21,0,1⟩),
   .split (.leaf ⟨false,0,98,303,0,1⟩) (.split (.leaf ⟨false,0,98,303,0,1⟩) (.leaf ⟨false,0,-3734,819,0,1⟩)),
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩))),
   .leaf ⟨false,0,-10,21,0,1⟩,
   .split (.leaf ⟨false,0,98,303,0,1⟩) (.split (.leaf ⟨false,0,98,303,0,1⟩) (.leaf ⟨false,0,-10,21,0,1⟩)),
   .split (.leaf ⟨false,0,98,303,0,1⟩) (.split (.leaf ⟨false,0,98,303,0,1⟩) (.leaf ⟨false,0,-5398,67,0,1⟩)),
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩)))),
   .leaf ⟨false,0,-10,21,0,1⟩,
   .leaf ⟨false,0,-10,21,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,-442,225,0,1⟩,
   .leaf ⟨false,0,-442,225,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,1306,1647,0,1⟩,
   .split (.leaf ⟨false,0,202,279,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩))),
   .leaf ⟨false,0,1306,1647,0,1⟩,
   .leaf ⟨false,0,1306,1647,0,1⟩,
   .leaf ⟨false,0,98,303,0,1⟩,
   .leaf ⟨false,0,98,303,0,1⟩,
   .leaf ⟨false,0,98,303,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,98,303,0,1⟩,
   .leaf ⟨false,0,98,303,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,-10,21,0,1⟩,
   .leaf ⟨false,0,98,303,0,1⟩,
   .leaf ⟨false,0,98,303,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,-10,21,0,1⟩,
   .leaf ⟨false,0,-10,21,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,-242,105,0,1⟩,
   .leaf ⟨false,0,-242,105,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩)),
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩),
   .leaf ⟨false,0,8,15,0,1⟩,
   .split (.leaf ⟨false,0,8,15,0,1⟩) (.leaf ⟨false,0,-4,25,0,1⟩),
   .leaf ⟨false,0,8,15,0,1⟩]

theorem piece55_3 : complete ⟨.wide,.pp,0,1⟩ 3 := by
  apply piece_ok (ws := w55_3)
  decide +kernel

theorem key55 : holds ⟨.wide,.pp,0,1⟩ :=
  four (by decide +kernel) piece55_0 piece55_1 piece55_2 piece55_3
