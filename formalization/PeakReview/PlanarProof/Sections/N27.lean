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

def w27 : List SectionWitness :=
  [.leaf ⟨false,0,-1,1,0,1⟩,
   .split (.leaf ⟨false,3,1,4,13,9⟩) (.leaf ⟨false,0,1,4,0,1⟩),
   .split (.leaf ⟨false,3,105,416,151,104⟩) (.leaf ⟨false,0,1,2,0,1⟩),
   .split (.leaf ⟨false,0,-1,1,0,1⟩) (.split (.leaf ⟨false,0,-11,13,0,1⟩) (.leaf ⟨false,0,0,1,0,1⟩)),
   .split (.leaf ⟨false,0,-5,6,0,1⟩) (.split (.split (.split (.leaf ⟨false,0,-5,6,0,1⟩) (.leaf ⟨false,0,41,182,0,1⟩)) (.leaf ⟨false,0,41,182,0,1⟩)) (.split (.split (.leaf ⟨false,2,-2,3,11,96⟩) (.leaf ⟨false,0,41,182,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩))),
   .split (.leaf ⟨false,3,-11,34,4,17⟩) (.leaf ⟨false,0,1,1,0,1⟩),
   .split (.leaf ⟨false,0,-1,1,0,1⟩) (.split (.leaf ⟨false,0,-11,13,0,1⟩) (.split (.split (.split (.leaf ⟨false,0,-11,13,0,1⟩) (.leaf ⟨false,0,-1,32,0,1⟩)) (.leaf ⟨false,0,-1,32,0,1⟩)) (.split (.split (.leaf ⟨false,2,-2,3,11,96⟩) (.leaf ⟨false,0,-1,32,0,1⟩)) (.leaf ⟨false,0,0,1,0,1⟩)))),
   .split (.leaf ⟨false,0,-1,1,0,1⟩) (.split (.leaf ⟨false,0,-67,68,0,1⟩) (.split (.split (.split (.leaf ⟨false,0,-67,68,0,1⟩) (.leaf ⟨false,0,-1,32,0,1⟩)) (.leaf ⟨false,0,-1,32,0,1⟩)) (.split (.split (.leaf ⟨false,2,-2,3,11,96⟩) (.leaf ⟨false,0,-1,32,0,1⟩)) (.leaf ⟨false,0,0,1,0,1⟩)))),
   .split (.leaf ⟨false,0,-307,410,0,1⟩) (.split (.split (.split (.leaf ⟨false,0,-307,410,0,1⟩) (.leaf ⟨false,0,41,182,0,1⟩)) (.leaf ⟨false,0,41,182,0,1⟩)) (.split (.split (.leaf ⟨false,2,-2,3,11,96⟩) (.leaf ⟨false,0,41,182,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩))),
   .split (.leaf ⟨false,0,-307,410,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩),
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-5,6,0,1⟩,
   .leaf ⟨false,3,-11,34,4,17⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-5,6,0,1⟩,
   .leaf ⟨false,0,-5,6,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,4,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-60,13,0,1⟩,
   .leaf ⟨false,0,-7,5,0,1⟩,
   .leaf ⟨false,0,-7,5,0,1⟩,
   .leaf ⟨false,0,-6,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .leaf ⟨false,0,-4,1,0,1⟩,
   .split (.split (.split (.leaf ⟨false,0,-307,410,0,1⟩) (.leaf ⟨false,0,0,1,0,1⟩)) (.split (.split (.leaf ⟨false,2,-2,3,11,96⟩) (.leaf ⟨false,0,0,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩))) (.split (.split (.leaf ⟨false,3,-100,111,3,37⟩) (.split (.leaf ⟨false,3,-100,111,3,37⟩) (.split (.leaf ⟨false,3,-68,111,5,37⟩) (.split (.leaf ⟨false,0,0,1,0,1⟩) (.leaf ⟨false,3,-68,111,5,37⟩))))) (.split (.split (.leaf ⟨false,3,-100,111,3,37⟩) (.split (.leaf ⟨false,3,-68,111,5,37⟩) (.split (.leaf ⟨false,3,-68,111,5,37⟩) (.leaf ⟨false,0,0,1,0,1⟩)))) (.split (.split (.leaf ⟨false,0,-64,35,0,1⟩) (.split (.split (.leaf ⟨false,4,-132,239,140,239⟩) (.leaf ⟨false,0,0,1,0,1⟩)) (.leaf ⟨false,4,-536,775,373,775⟩))) (.split (.split (.leaf ⟨false,4,0,1,1,1⟩) (.split (.leaf ⟨false,4,0,1,1,1⟩) (.leaf ⟨false,0,0,1,0,1⟩))) (.leaf ⟨false,4,0,1,1,1⟩))))),
   .split (.split (.leaf ⟨false,0,0,1,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,0,1,0,1⟩),
   .leaf ⟨false,0,-23,7,0,1⟩,
   .leaf ⟨false,4,-6,5,1,1⟩,
   .leaf ⟨false,0,-5,6,0,1⟩,
   .leaf ⟨false,0,-125,31,0,1⟩,
   .leaf ⟨false,0,-8,5,0,1⟩,
   .leaf ⟨false,0,-8,5,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,0,1,0,1⟩,
   .split (.split (.split (.leaf ⟨false,0,-67,68,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.split (.split (.split (.leaf ⟨false,0,-1,1,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.split (.leaf ⟨false,0,-23,7,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩))) (.split (.leaf ⟨false,4,1,1,1,4⟩) (.split (.leaf ⟨false,4,1,1,1,4⟩) (.split (.leaf ⟨false,4,1,1,1,4⟩) (.leaf ⟨false,0,13,14,0,1⟩))))),
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,-1,1,0,1⟩,
   .leaf ⟨false,0,1,1,0,1⟩,
   .leaf ⟨false,0,-60,13,0,1⟩,
   .leaf ⟨false,0,-12,1,0,1⟩,
   .split (.split (.split (.split (.split (.leaf ⟨false,0,-67,68,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.split (.leaf ⟨false,0,0,1,0,1⟩) (.split (.split (.leaf ⟨false,0,-19,17,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)))) (.split (.split (.split (.split (.leaf ⟨false,0,-19,17,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,-1,2,0,1⟩)) (.split (.split (.split (.leaf ⟨false,0,-23,7,0,1⟩) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩)) (.leaf ⟨false,0,1,1,0,1⟩))),
   .leaf ⟨false,0,-23,7,0,1⟩,
   .leaf ⟨false,0,-19,2,0,1⟩]

theorem key27_block0 : Scan.scan geometric ⟨.large,.mp,1,1⟩ (List.take 8 (List.take 34 (Lattice.pieces ⟨.large,.mp,1,1⟩))) (List.take 8 (List.take 34 w27)) = true := by decide +kernel

theorem key27_block8 : Scan.scan geometric ⟨.large,.mp,1,1⟩ (List.drop 8 (List.take 34 (Lattice.pieces ⟨.large,.mp,1,1⟩))) (List.drop 8 (List.take 34 w27)) = true := by decide +kernel

theorem key27_block34 : Scan.scan geometric ⟨.large,.mp,1,1⟩ (List.take 11 (List.drop 34 (Lattice.pieces ⟨.large,.mp,1,1⟩))) (List.take 11 (List.drop 34 w27)) = true := by decide +kernel

theorem key27_block45 : Scan.scan geometric ⟨.large,.mp,1,1⟩ (List.drop 11 (List.drop 34 (Lattice.pieces ⟨.large,.mp,1,1⟩))) (List.drop 11 (List.drop 34 w27)) = true := by decide +kernel

theorem key27 : Sparse.Pack.Section.holds ⟨.large,.mp,1,1⟩ :=
  PlanarProof.SectionBlocks.all geometric_valid (PlanarProof.SectionBlocks.split 34 (PlanarProof.SectionBlocks.split 8 key27_block0 key27_block8) (PlanarProof.SectionBlocks.split 11 key27_block34 key27_block45)) rfl

end StatePeaks.Proof.PlanarProof.Sections
