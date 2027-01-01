module

import all Mathlib.Data.List.Sort
public import PeakReview.PlanarProof.SectionBlocks
public import PeakReview.PlanarProof.Sections.N54_0
public import PeakReview.PlanarProof.Sections.N54_1
public import PeakReview.PlanarProof.Sections.N54_2

/-! Rational pairs and split witnesses in the order of the frozen section roots. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.Sections
open Sparse.Pack.Section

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

theorem piece54_3_block0 : Scan.scan geometric ⟨.wide,.pp,0,0⟩ (List.take 36 (List.take 72 (Lattice.chunk ⟨.wide,.pp,0,0⟩ 3))) (List.take 36 (List.take 72 w54_3)) = true := by decide +kernel

theorem piece54_3_block36 : Scan.scan geometric ⟨.wide,.pp,0,0⟩ (List.drop 36 (List.take 72 (Lattice.chunk ⟨.wide,.pp,0,0⟩ 3))) (List.drop 36 (List.take 72 w54_3)) = true := by decide +kernel

theorem piece54_3_block72 : Scan.scan geometric ⟨.wide,.pp,0,0⟩ (List.drop 72 (Lattice.chunk ⟨.wide,.pp,0,0⟩ 3)) (List.drop 72 w54_3) = true := by decide +kernel

theorem piece54_3 : Sparse.Pack.Section.complete ⟨.wide,.pp,0,0⟩ 3 :=
  PlanarProof.SectionBlocks.chunk (PlanarProof.SectionBlocks.split 72 (PlanarProof.SectionBlocks.split 36 piece54_3_block0 piece54_3_block36) piece54_3_block72) rfl

theorem key54 : Sparse.Pack.Section.holds ⟨.wide,.pp,0,0⟩ :=
  four (by decide +kernel) piece54_0 piece54_1 piece54_2 piece54_3

end StatePeaks.Proof.PlanarProof.Sections
