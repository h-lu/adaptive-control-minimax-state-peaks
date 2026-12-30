module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R11.Data0000

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R11

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00 : EmptyBox (config 11 0) (seed (config 11 0)) := by
  apply EmptyBox.test case00Data
  decide +kernel

theorem case01 : EmptyBox (config 11 1) (seed (config 11 1)) := by
  apply EmptyBox.test case01Data
  decide +kernel

theorem case09 : EmptyBox (config 11 9) (seed (config 11 9)) := by
  apply EmptyBox.test case09Data
  decide +kernel

theorem case16 : EmptyBox (config 11 16) (seed (config 11 16)) := by
  apply EmptyBox.test case16Data
  decide +kernel

theorem case24 : EmptyBox (config 11 24) (seed (config 11 24)) := by
  apply EmptyBox.test case24Data
  decide +kernel

theorem case25 : EmptyBox (config 11 25) (seed (config 11 25)) := by
  apply EmptyBox.test case25Data
  decide +kernel

theorem case32 : EmptyBox (config 11 32) (seed (config 11 32)) := by
  apply EmptyBox.test case32Data
  decide +kernel

theorem case33 : EmptyBox (config 11 33) (seed (config 11 33)) := by
  apply EmptyBox.test case33Data
  decide +kernel

theorem case41 : EmptyBox (config 11 41) (seed (config 11 41)) := by
  apply EmptyBox.test case41Data
  decide +kernel

theorem case48 : EmptyBox (config 11 48) (seed (config 11 48)) := by
  apply EmptyBox.test case48Data
  decide +kernel

theorem case56 : EmptyBox (config 11 56) (seed (config 11 56)) := by
  apply EmptyBox.test case56Data
  decide +kernel

theorem case57 : EmptyBox (config 11 57) (seed (config 11 57)) := by
  apply EmptyBox.test case57Data
  decide +kernel
