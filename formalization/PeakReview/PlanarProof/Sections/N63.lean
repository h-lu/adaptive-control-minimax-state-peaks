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

def w63 : List SectionWitness :=
  [.leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-11,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-16,1,0,1⟩,
   .leaf ⟨false,0,-16,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-22,1,0,1⟩,
   .leaf ⟨false,0,-28,1,0,1⟩,
   .leaf ⟨false,0,-28,1,0,1⟩,
   .leaf ⟨false,0,-148,5,0,1⟩,
   .leaf ⟨false,0,-28,1,0,1⟩,
   .leaf ⟨false,0,-28,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,-7,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,9,8,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,3,2,0,1⟩,
   .leaf ⟨false,2,1,1,1,6⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,2,1,1,1,6⟩,
   .leaf ⟨false,0,3,4,0,1⟩,
   .leaf ⟨false,0,3,2,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,2,1,1,1,6⟩,
   .leaf ⟨false,0,-7,3,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .split (.leaf ⟨false,3,9,5,1,5⟩) (.split (.leaf ⟨false,3,2,1,1,4⟩) (.split (.leaf ⟨false,3,2,1,1,4⟩) (.leaf ⟨false,0,2,1,0,1⟩))),
   .leaf ⟨false,2,6,5,1,10⟩,
   .leaf ⟨false,2,1,1,1,6⟩,
   .split (.leaf ⟨false,3,9,5,1,5⟩) (.split (.leaf ⟨false,3,2,1,1,4⟩) (.split (.leaf ⟨false,3,2,1,1,4⟩) (.leaf ⟨false,0,2,1,0,1⟩))),
   .leaf ⟨false,2,1,1,1,6⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,2,1,1,1,6⟩,
   .leaf ⟨false,2,1,1,1,14⟩,
   .leaf ⟨false,0,3,2,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,5,9,0,1⟩,
   .leaf ⟨false,0,5,9,0,1⟩,
   .leaf ⟨false,0,5,9,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-10,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-28,1,0,1⟩,
   .leaf ⟨false,0,-28,1,0,1⟩,
   .leaf ⟨false,0,-28,1,0,1⟩,
   .leaf ⟨false,0,-28,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-26,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .split (.split (.leaf ⟨false,3,2,1,1,4⟩) (.split (.leaf ⟨false,3,2,1,1,4⟩) (.leaf ⟨false,0,2,1,0,1⟩))) (.split (.split (.leaf ⟨false,3,5,4,1,16⟩) (.leaf ⟨false,0,2,1,0,1⟩)) (.leaf ⟨false,3,5,4,1,16⟩)),
   .leaf ⟨false,0,-1,2,0,1⟩,
   .split (.split (.leaf ⟨false,3,2,1,1,4⟩) (.split (.leaf ⟨false,3,2,1,1,4⟩) (.leaf ⟨false,0,2,1,0,1⟩))) (.split (.split (.leaf ⟨false,3,5,4,1,16⟩) (.leaf ⟨false,0,2,1,0,1⟩)) (.leaf ⟨false,3,5,4,1,16⟩)),
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-1,2,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,3,22,15,2,45⟩) (.leaf ⟨false,0,-14,5,0,1⟩))))),
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-24,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,3,58,35,1,35⟩) (.split (.leaf ⟨false,3,58,35,1,35⟩) (.split (.leaf ⟨false,3,22,15,2,45⟩) (.leaf ⟨false,0,-18,1,0,1⟩))))),
   .leaf ⟨false,0,-3,1,0,1⟩,
   .split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,3,58,35,1,35⟩) (.split (.leaf ⟨false,3,58,35,1,35⟩) (.split (.leaf ⟨false,3,22,15,2,45⟩) (.leaf ⟨false,0,-18,1,0,1⟩))))),
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩]

theorem key63_block0 : Scan.scan geometric ⟨.wide,.mp,1,1⟩ (List.take 36 (List.take 66 (List.take 102 (Lattice.pieces ⟨.wide,.mp,1,1⟩)))) (List.take 36 (List.take 66 (List.take 102 w63))) = true := by decide +kernel

theorem key63_block36 : Scan.scan geometric ⟨.wide,.mp,1,1⟩ (List.drop 36 (List.take 66 (List.take 102 (Lattice.pieces ⟨.wide,.mp,1,1⟩)))) (List.drop 36 (List.take 66 (List.take 102 w63))) = true := by decide +kernel

theorem key63_block66 : Scan.scan geometric ⟨.wide,.mp,1,1⟩ (List.drop 66 (List.take 102 (Lattice.pieces ⟨.wide,.mp,1,1⟩))) (List.drop 66 (List.take 102 w63)) = true := by decide +kernel

theorem key63_block102 : Scan.scan geometric ⟨.wide,.mp,1,1⟩ (List.take 15 (List.drop 102 (Lattice.pieces ⟨.wide,.mp,1,1⟩))) (List.take 15 (List.drop 102 w63)) = true := by decide +kernel

theorem key63_block117 : Scan.scan geometric ⟨.wide,.mp,1,1⟩ (List.drop 15 (List.drop 102 (Lattice.pieces ⟨.wide,.mp,1,1⟩))) (List.drop 15 (List.drop 102 w63)) = true := by decide +kernel

theorem key63 : Sparse.Pack.Section.holds ⟨.wide,.mp,1,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 102 (PlanarProof.SectionBlocks.split 66 (PlanarProof.SectionBlocks.split 36 key63_block0 key63_block36) key63_block66) (PlanarProof.SectionBlocks.split 15 key63_block102 key63_block117)) rfl

end StatePeaks.Proof.PlanarProof.Sections
