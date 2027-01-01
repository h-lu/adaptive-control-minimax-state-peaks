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

def w55_2 : List SectionWitness :=
  [.leaf ⟨false,0,-4,3,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-53,19,0,1⟩,
   .leaf ⟨false,0,-53,19,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-34,57,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-29,21,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-29,21,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,136,185,0,1⟩) (.split (.leaf ⟨false,0,136,185,0,1⟩) (.leaf ⟨false,0,2,1,0,1⟩)))))),
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,90,107,0,1⟩,
   .leaf ⟨false,0,90,107,0,1⟩,
   .leaf ⟨false,0,90,107,0,1⟩,
   .leaf ⟨false,0,168,115,0,1⟩,
   .leaf ⟨false,0,168,115,0,1⟩,
   .leaf ⟨false,0,168,115,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .split (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.split (.leaf ⟨false,0,136,185,0,1⟩) (.split (.leaf ⟨false,0,136,185,0,1⟩) (.leaf ⟨false,0,2,1,0,1⟩))) (.leaf ⟨false,0,2,1,0,1⟩)))) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.split (.leaf ⟨false,0,136,185,0,1⟩) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,136,185,0,1⟩) (.leaf ⟨false,0,2,1,0,1⟩)))) (.leaf ⟨false,0,-2,3,0,1⟩))),
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,15,0,1⟩,
   .leaf ⟨false,0,90,107,0,1⟩,
   .leaf ⟨false,0,90,107,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .split (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.split (.leaf ⟨false,0,136,185,0,1⟩) (.split (.leaf ⟨false,0,136,185,0,1⟩) (.leaf ⟨false,0,2,1,0,1⟩))) (.leaf ⟨false,0,2,1,0,1⟩)))) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.split (.leaf ⟨false,0,136,185,0,1⟩) (.split (.leaf ⟨false,0,2,1,0,1⟩) (.split (.leaf ⟨false,0,136,185,0,1⟩) (.leaf ⟨false,0,2,1,0,1⟩)))) (.leaf ⟨false,0,-53,37,0,1⟩))),
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,15,0,1⟩,
   .leaf ⟨false,0,17,42,0,1⟩,
   .leaf ⟨false,0,2,15,0,1⟩,
   .leaf ⟨false,0,17,42,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-29,21,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,-14,15,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,90,107,0,1⟩,
   .leaf ⟨false,0,90,107,0,1⟩,
   .leaf ⟨false,0,90,107,0,1⟩,
   .leaf ⟨false,0,168,115,0,1⟩,
   .leaf ⟨false,0,168,115,0,1⟩,
   .leaf ⟨false,0,168,115,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,8,17,0,1⟩,
   .leaf ⟨false,0,90,107,0,1⟩,
   .leaf ⟨false,0,90,107,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,24,13,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,1,0,1⟩,
   .leaf ⟨false,0,2,15,0,1⟩,
   .leaf ⟨false,0,166,399,0,1⟩,
   .leaf ⟨false,0,2,15,0,1⟩,
   .leaf ⟨false,0,166,399,0,1⟩,
   .leaf ⟨false,0,-38,35,0,1⟩,
   .leaf ⟨false,0,-3,2,0,1⟩,
   .leaf ⟨false,0,-38,35,0,1⟩,
   .leaf ⟨false,0,-38,35,0,1⟩]

theorem piece55_2_block0 : Scan.scan geometric ⟨.wide,.pp,0,1⟩ (List.take 36 (List.take 55 (List.take 69 (Lattice.chunk ⟨.wide,.pp,0,1⟩ 2)))) (List.take 36 (List.take 55 (List.take 69 w55_2))) = true := by decide +kernel

theorem piece55_2_block36 : Scan.scan geometric ⟨.wide,.pp,0,1⟩ (List.drop 36 (List.take 55 (List.take 69 (Lattice.chunk ⟨.wide,.pp,0,1⟩ 2)))) (List.drop 36 (List.take 55 (List.take 69 w55_2))) = true := by decide +kernel

theorem piece55_2_block55 : Scan.scan geometric ⟨.wide,.pp,0,1⟩ (List.drop 55 (List.take 69 (Lattice.chunk ⟨.wide,.pp,0,1⟩ 2))) (List.drop 55 (List.take 69 w55_2)) = true := by decide +kernel

theorem piece55_2_block69 : Scan.scan geometric ⟨.wide,.pp,0,1⟩ (List.take 36 (List.drop 69 (Lattice.chunk ⟨.wide,.pp,0,1⟩ 2))) (List.take 36 (List.drop 69 w55_2)) = true := by decide +kernel

theorem piece55_2_block105 : Scan.scan geometric ⟨.wide,.pp,0,1⟩ (List.drop 36 (List.drop 69 (Lattice.chunk ⟨.wide,.pp,0,1⟩ 2))) (List.drop 36 (List.drop 69 w55_2)) = true := by decide +kernel

theorem piece55_2 : Sparse.Pack.Section.complete ⟨.wide,.pp,0,1⟩ 2 :=
  PlanarProof.SectionBlocks.chunk (PlanarProof.SectionBlocks.split 69 (PlanarProof.SectionBlocks.split 55 (PlanarProof.SectionBlocks.split 36 piece55_2_block0 piece55_2_block36) piece55_2_block55) (PlanarProof.SectionBlocks.split 36 piece55_2_block69 piece55_2_block105)) rfl

end StatePeaks.Proof.PlanarProof.Sections
