module

import all Mathlib.Data.List.Sort
public import PeakReview.PlanarProof.SectionBlocks
public import PeakReview.PlanarProof.Sections.N55_0
public import PeakReview.PlanarProof.Sections.N55_1
public import PeakReview.PlanarProof.Sections.N55_2

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Sections
open Sparse.Pack.Section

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

theorem piece55_3_block0 : Scan.scan geometric ⟨.wide,.pp,0,1⟩ (List.take 17 (List.take 38 (List.take 49 (Lattice.chunk ⟨.wide,.pp,0,1⟩ 3)))) (List.take 17 (List.take 38 (List.take 49 w55_3))) = true := by decide +kernel

theorem piece55_3_block17 : Scan.scan geometric ⟨.wide,.pp,0,1⟩ (List.drop 17 (List.take 38 (List.take 49 (Lattice.chunk ⟨.wide,.pp,0,1⟩ 3)))) (List.drop 17 (List.take 38 (List.take 49 w55_3))) = true := by decide +kernel

theorem piece55_3_block38 : Scan.scan geometric ⟨.wide,.pp,0,1⟩ (List.drop 38 (List.take 49 (Lattice.chunk ⟨.wide,.pp,0,1⟩ 3))) (List.drop 38 (List.take 49 w55_3)) = true := by decide +kernel

theorem piece55_3_block49 : Scan.scan geometric ⟨.wide,.pp,0,1⟩ (List.take 22 (List.drop 49 (Lattice.chunk ⟨.wide,.pp,0,1⟩ 3))) (List.take 22 (List.drop 49 w55_3)) = true := by decide +kernel

theorem piece55_3_block71 : Scan.scan geometric ⟨.wide,.pp,0,1⟩ (List.drop 22 (List.drop 49 (Lattice.chunk ⟨.wide,.pp,0,1⟩ 3))) (List.drop 22 (List.drop 49 w55_3)) = true := by decide +kernel

theorem piece55_3 : Sparse.Pack.Section.complete ⟨.wide,.pp,0,1⟩ 3 :=
  PlanarProof.SectionBlocks.chunk (PlanarProof.SectionBlocks.split 49 (PlanarProof.SectionBlocks.split 38 (PlanarProof.SectionBlocks.split 17 piece55_3_block0 piece55_3_block17) piece55_3_block38) (PlanarProof.SectionBlocks.split 22 piece55_3_block49 piece55_3_block71)) rfl

theorem key55 : Sparse.Pack.Section.holds ⟨.wide,.pp,0,1⟩ :=
  four (by decide +kernel) piece55_0 piece55_1 piece55_2 piece55_3

end StatePeaks.Proof.PlanarProof.Sections
