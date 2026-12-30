module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R23.Data0000

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R23

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00 : EmptyBox (config 23 0) (seed (config 23 0)) := by
  apply EmptyBox.test case00Data
  decide +kernel

theorem case01 : EmptyBox (config 23 1) (seed (config 23 1)) := by
  apply EmptyBox.test case01Data
  decide +kernel

theorem case03 : EmptyBox (config 23 3) (seed (config 23 3)) := by
  apply EmptyBox.test case03Data
  decide +kernel

theorem case04 : EmptyBox (config 23 4) (seed (config 23 4)) := by
  apply EmptyBox.test case04Data
  decide +kernel

theorem case06 : EmptyBox (config 23 6) (seed (config 23 6)) := by
  apply EmptyBox.test case06Data
  decide +kernel

theorem case07 : EmptyBox (config 23 7) (seed (config 23 7)) := by
  apply EmptyBox.test case07Data
  decide +kernel

theorem case11 : EmptyBox (config 23 11) (seed (config 23 11)) := by
  apply EmptyBox.test case11Data
  decide +kernel

theorem case15 : EmptyBox (config 23 15) (seed (config 23 15)) := by
  apply EmptyBox.test case15Data
  decide +kernel

theorem case20 : EmptyBox (config 23 20) (seed (config 23 20)) := by
  apply EmptyBox.test case20Data
  decide +kernel

theorem case22 : EmptyBox (config 23 22) (seed (config 23 22)) := by
  apply EmptyBox.test case22Data
  decide +kernel

theorem case30 : EmptyBox (config 23 30) (seed (config 23 30)) := by
  apply EmptyBox.test case30Data
  decide +kernel

theorem case31 : EmptyBox (config 23 31) (seed (config 23 31)) := by
  apply EmptyBox.test case31Data
  decide +kernel

theorem case32 : EmptyBox (config 23 32) (seed (config 23 32)) := by
  apply EmptyBox.test case32Data
  decide +kernel

theorem case33 : EmptyBox (config 23 33) (seed (config 23 33)) := by
  apply EmptyBox.test case33Data
  decide +kernel

theorem case41 : EmptyBox (config 23 41) (seed (config 23 41)) := by
  apply EmptyBox.test case41Data
  decide +kernel

theorem case43 : EmptyBox (config 23 43) (seed (config 23 43)) := by
  apply EmptyBox.test case43Data
  decide +kernel

theorem case48 : EmptyBox (config 23 48) (seed (config 23 48)) := by
  apply EmptyBox.test case48Data
  decide +kernel

theorem case52 : EmptyBox (config 23 52) (seed (config 23 52)) := by
  apply EmptyBox.test case52Data
  decide +kernel

theorem case56 : EmptyBox (config 23 56) (seed (config 23 56)) := by
  apply EmptyBox.test case56Data
  decide +kernel

theorem case57 : EmptyBox (config 23 57) (seed (config 23 57)) := by
  apply EmptyBox.test case57Data
  decide +kernel

theorem case59 : EmptyBox (config 23 59) (seed (config 23 59)) := by
  apply EmptyBox.test case59Data
  decide +kernel

theorem case60 : EmptyBox (config 23 60) (seed (config 23 60)) := by
  apply EmptyBox.test case60Data
  decide +kernel

theorem case62 : EmptyBox (config 23 62) (seed (config 23 62)) := by
  apply EmptyBox.test case62Data
  decide +kernel

theorem case63 : EmptyBox (config 23 63) (seed (config 23 63)) := by
  apply EmptyBox.test case63Data
  decide +kernel
