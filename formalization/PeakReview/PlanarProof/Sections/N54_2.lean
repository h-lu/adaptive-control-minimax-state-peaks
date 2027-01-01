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

def w54_2 : List SectionWitness :=
  [.leaf ⟨false,0,-753,119,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-277,9,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,16,19,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-41,15,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-25,7,0,1⟩,
   .leaf ⟨false,0,-17,5,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-41,15,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-71,21,0,1⟩,
   .leaf ⟨false,0,-85,19,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-103,57,0,1⟩,
   .leaf ⟨false,0,-41,15,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨false,0,-41,15,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨false,0,-526,21,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-297,263,0,1⟩,
   .leaf ⟨false,0,-131,77,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-23,21,0,1⟩,
   .leaf ⟨false,0,-131,173,0,1⟩,
   .leaf ⟨false,0,-297,263,0,1⟩,
   .leaf ⟨false,0,-411,421,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨false,0,-149,123,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-297,263,0,1⟩,
   .leaf ⟨false,0,-131,77,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-23,21,0,1⟩,
   .leaf ⟨false,0,-131,173,0,1⟩,
   .leaf ⟨false,0,-297,263,0,1⟩,
   .leaf ⟨false,0,-411,421,0,1⟩,
   .leaf ⟨false,0,-131,77,0,1⟩,
   .leaf ⟨false,0,-131,77,0,1⟩,
   .leaf ⟨false,0,-149,123,0,1⟩,
   .leaf ⟨false,0,-93,35,0,1⟩,
   .leaf ⟨false,0,-37,15,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-93,35,0,1⟩,
   .leaf ⟨false,0,-93,35,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨false,0,-37,15,0,1⟩,
   .leaf ⟨false,0,-37,15,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-27,5,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-23,21,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-23,21,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-23,21,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-23,21,0,1⟩,
   .leaf ⟨false,0,-93,35,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨false,0,-93,35,0,1⟩,
   .leaf ⟨false,0,-5,3,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-23,21,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-23,21,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-23,21,0,1⟩,
   .leaf ⟨false,0,-151,105,0,1⟩,
   .leaf ⟨false,0,-23,21,0,1⟩,
   .leaf ⟨false,0,-93,35,0,1⟩,
   .leaf ⟨false,0,-3,1,0,1⟩,
   .leaf ⟨false,0,-93,35,0,1⟩,
   .leaf ⟨false,0,-93,35,0,1⟩]

theorem piece54_2_block0 : Scan.scan geometric ⟨.wide,.pp,0,0⟩ (List.take 36 (List.take 72 (Lattice.chunk ⟨.wide,.pp,0,0⟩ 2))) (List.take 36 (List.take 72 w54_2)) = true := by decide +kernel

theorem piece54_2_block36 : Scan.scan geometric ⟨.wide,.pp,0,0⟩ (List.drop 36 (List.take 72 (Lattice.chunk ⟨.wide,.pp,0,0⟩ 2))) (List.drop 36 (List.take 72 w54_2)) = true := by decide +kernel

theorem piece54_2_block72 : Scan.scan geometric ⟨.wide,.pp,0,0⟩ (List.take 36 (List.drop 72 (Lattice.chunk ⟨.wide,.pp,0,0⟩ 2))) (List.take 36 (List.drop 72 w54_2)) = true := by decide +kernel

theorem piece54_2_block108 : Scan.scan geometric ⟨.wide,.pp,0,0⟩ (List.drop 36 (List.drop 72 (Lattice.chunk ⟨.wide,.pp,0,0⟩ 2))) (List.drop 36 (List.drop 72 w54_2)) = true := by decide +kernel

theorem piece54_2 : Sparse.Pack.Section.complete ⟨.wide,.pp,0,0⟩ 2 :=
  PlanarProof.SectionBlocks.chunk (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 piece54_2_block0 piece54_2_block36) (PlanarProof.SectionBlocks.split 36 piece54_2_block72 piece54_2_block108)) rfl

end StatePeaks.Proof.PlanarProof.Sections
