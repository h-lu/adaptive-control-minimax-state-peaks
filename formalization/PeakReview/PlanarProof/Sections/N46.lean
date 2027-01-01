module

import all Mathlib.Data.List.Sort
public import PeakReview.PlanarProof.SectionBlocks

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Sections
open Sparse.Pack.Section

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def w46 : List SectionWitness :=
  [.leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-47,46,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-7,8,0,1⟩,
   .leaf ⟨false,0,-44,43,0,1⟩,
   .leaf ⟨false,0,-5,4,0,1⟩,
   .leaf ⟨false,0,-9,4,0,1⟩,
   .leaf ⟨false,0,-9,4,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-9,2,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-7,8,0,1⟩,
   .leaf ⟨false,0,-11,10,0,1⟩,
   .leaf ⟨false,0,-11,10,0,1⟩,
   .leaf ⟨false,0,-44,43,0,1⟩,
   .leaf ⟨false,0,-9,4,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-137,32,0,1⟩,
   .leaf ⟨false,0,-9,4,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .split (.leaf ⟨false,0,-5,2,0,1⟩) (.split (.leaf ⟨false,0,-2,1,0,1⟩) (.split (.split (.leaf ⟨false,0,-5,2,0,1⟩) (.leaf ⟨false,0,-16,9,0,1⟩)) (.leaf ⟨false,0,-1,1,0,1⟩))),
   .leaf ⟨false,0,-9,5,0,1⟩,
   .leaf ⟨false,0,-8,3,0,1⟩,
   .leaf ⟨false,0,-29,15,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-5,6,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-112,67,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-9,10,0,1⟩,
   .leaf ⟨false,0,-112,67,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .split (.leaf ⟨true,0,-39,46,0,1⟩) (.split (.leaf ⟨true,0,0,1,0,1⟩) (.split (.split (.leaf ⟨true,0,-3,5,0,1⟩) (.leaf ⟨false,0,-3,2,0,1⟩)) (.leaf ⟨false,0,-1,1,0,1⟩))),
   .leaf ⟨false,0,-31,19,0,1⟩,
   .leaf ⟨false,0,-7,3,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨true,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-7,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-20,11,0,1⟩,
   .leaf ⟨false,0,-2,3,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-2,1,0,1⟩,
   .leaf ⟨false,0,-72,23,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-9,11,0,1⟩,
   .leaf ⟨false,0,-44,43,0,1⟩,
   .leaf ⟨false,0,-5,4,0,1⟩,
   .leaf ⟨true,0,-8,7,0,1⟩,
   .leaf ⟨true,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-10,3,0,1⟩,
   .leaf ⟨false,0,-9,11,0,1⟩,
   .leaf ⟨false,0,-8,9,0,1⟩,
   .leaf ⟨false,0,-20,11,0,1⟩,
   .leaf ⟨true,0,-8,7,0,1⟩,
   .leaf ⟨true,0,-9,7,0,1⟩,
   .leaf ⟨false,0,-69,26,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-7,8,0,1⟩,
   .leaf ⟨false,0,-47,46,0,1⟩,
   .leaf ⟨false,0,-47,46,0,1⟩,
   .leaf ⟨false,0,-273,290,0,1⟩,
   .leaf ⟨false,0,-9,4,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-5,2,0,1⟩,
   .leaf ⟨false,0,-9,4,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-3,4,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .split (.split (.leaf ⟨true,0,0,1,0,1⟩) (.split (.split (.leaf ⟨true,0,-2,21,0,1⟩) (.leaf ⟨false,0,-5,3,0,1⟩)) (.leaf ⟨false,0,-1,1,0,1⟩))) (.split (.split (.leaf ⟨true,0,-2,21,0,1⟩) (.leaf ⟨false,0,-5,4,0,1⟩)) (.leaf ⟨true,0,0,1,0,1⟩)),
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,-9,10,0,1⟩,
   .leaf ⟨false,0,-5,6,0,1⟩,
   .leaf ⟨false,0,-9,10,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .split (.split (.leaf ⟨true,0,0,1,0,1⟩) (.split (.split (.leaf ⟨true,0,-2,21,0,1⟩) (.leaf ⟨false,0,-3,2,0,1⟩)) (.leaf ⟨false,0,-1,1,0,1⟩))) (.split (.split (.leaf ⟨true,0,-2,21,0,1⟩) (.leaf ⟨false,0,-5,4,0,1⟩)) (.leaf ⟨true,0,0,1,0,1⟩)),
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-3,4,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨false,0,-8,9,0,1⟩,
   .leaf ⟨false,0,-3,4,0,1⟩,
   .leaf ⟨false,0,-8,9,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩,
   .leaf ⟨true,0,0,1,0,1⟩]

theorem key46_block0 : Scan.scan geometric ⟨.full,.mp,2,0⟩ (List.take 34 (List.take 62 (List.take 98 (Lattice.pieces ⟨.full,.mp,2,0⟩)))) (List.take 34 (List.take 62 (List.take 98 w46))) = true := by decide +kernel

theorem key46_block34 : Scan.scan geometric ⟨.full,.mp,2,0⟩ (List.drop 34 (List.take 62 (List.take 98 (Lattice.pieces ⟨.full,.mp,2,0⟩)))) (List.drop 34 (List.take 62 (List.take 98 w46))) = true := by decide +kernel

theorem key46_block62 : Scan.scan geometric ⟨.full,.mp,2,0⟩ (List.drop 62 (List.take 98 (Lattice.pieces ⟨.full,.mp,2,0⟩))) (List.drop 62 (List.take 98 w46)) = true := by decide +kernel

theorem key46_block98 : Scan.scan geometric ⟨.full,.mp,2,0⟩ (List.take 24 (List.drop 98 (Lattice.pieces ⟨.full,.mp,2,0⟩))) (List.take 24 (List.drop 98 w46)) = true := by decide +kernel

theorem key46_block122 : Scan.scan geometric ⟨.full,.mp,2,0⟩ (List.drop 24 (List.drop 98 (Lattice.pieces ⟨.full,.mp,2,0⟩))) (List.drop 24 (List.drop 98 w46)) = true := by decide +kernel

theorem key46 : Sparse.Pack.Section.holds ⟨.full,.mp,2,0⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 98 (PlanarProof.SectionBlocks.split 62 (PlanarProof.SectionBlocks.split 34 key46_block0 key46_block34) key46_block62) (PlanarProof.SectionBlocks.split 24 key46_block98 key46_block122)) rfl

end StatePeaks.Proof.PlanarProof.Sections
