module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0014

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case15llllrrlrlll : EmptyBox (config 8 15) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 20 8767) 3 9503) 2 27383) 29 58192) 4 15570) := by
  apply EmptyBox.test case15llllrrlrlllData
  decide +kernel

theorem case15llllrrlrllrll : EmptyBox (config 8 15) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 20 8767) 3 9503) 2 27383) 29 58192) 4 15570) 2 23965) 5 6393) := by
  apply EmptyBox.test case15llllrrlrllrllData
  decide +kernel

theorem case15llllrrlrllrlrl : EmptyBox (config 8 15) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 20 8767) 3 9503) 2 27383) 29 58192) 4 15570) 2 23965) 5 6393) 1 21154) := by
  apply EmptyBox.test case15llllrrlrllrlrlData
  decide +kernel

theorem case15llllrrlrllrlrrl : EmptyBox (config 8 15) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 20 8767) 3 9503) 2 27383) 29 58192) 4 15570) 2 23965) 5 6393) 1 21154) 29 50459) := by
  apply EmptyBox.test case15llllrrlrllrlrrlData
  decide +kernel

theorem case15llllrrlrllrlrrr : EmptyBox (config 8 15) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 20 8767) 3 9503) 2 27383) 29 58192) 4 15570) 2 23965) 5 6393) 1 21154) 29 50459) := by
  apply EmptyBox.test case15llllrrlrllrlrrrData
  decide +kernel

theorem case15llllrrlrllrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 20 8767) 3 9503) 2 27383) 29 58192) 4 15570) 2 23965) := by
  apply EmptyBox.test case15llllrrlrllrrData
  decide +kernel

theorem case15llllrrlrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 20 8767) 3 9503) 2 27383) 29 58192) := by
  apply EmptyBox.test case15llllrrlrlrData
  decide +kernel

theorem case15llllrrlrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 20 8767) 3 9503) 2 27383) := by
  apply EmptyBox.test case15llllrrlrrData
  decide +kernel

theorem case15llllrrr : EmptyBox (config 8 15) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 20 8767) := by
  apply EmptyBox.test case15llllrrrData
  decide +kernel

theorem case15lllrl : EmptyBox (config 8 15) (setHi (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) := by
  apply EmptyBox.test case15lllrlData
  decide +kernel

theorem case15lllrrlll : EmptyBox (config 8 15) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) := by
  apply EmptyBox.test case15lllrrlllData
  decide +kernel

theorem case15lllrrllrllll : EmptyBox (config 8 15) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 8438) 20 3841) := by
  apply EmptyBox.test case15lllrrllrllllData
  decide +kernel

theorem case15lllrrllrlllrll : EmptyBox (config 8 15) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 8438) 20 3841) 28 80750) 4 15653) := by
  apply EmptyBox.test case15lllrrllrlllrllData
  decide +kernel

theorem case15lllrrllrlllrlrll : EmptyBox (config 8 15) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 8438) 20 3841) 28 80750) 4 15653) 2 19938) 3 6917) := by
  apply EmptyBox.test case15lllrrllrlllrlrllData
  decide +kernel

theorem case15lllrrllrlllrlrlrll : EmptyBox (config 8 15) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 8438) 20 3841) 28 80750) 4 15653) 2 19938) 3 6917) 5 12816) 2 18445) := by
  apply EmptyBox.test case15lllrrllrlllrlrlrllData
  decide +kernel

theorem case15lllrrllrlllrlrlrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 8438) 20 3841) 28 80750) 4 15653) 2 19938) 3 6917) 5 12816) 2 18445) := by
  apply EmptyBox.test case15lllrrllrlllrlrlrlrData
  decide +kernel

theorem case15lllrrllrlllrlrlrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 8438) 20 3841) 28 80750) 4 15653) 2 19938) 3 6917) 5 12816) := by
  apply EmptyBox.test case15lllrrllrlllrlrlrrData
  decide +kernel

theorem case15lllrrllrlllrlrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 8438) 20 3841) 28 80750) 4 15653) 2 19938) := by
  apply EmptyBox.test case15lllrrllrlllrlrrData
  decide +kernel

theorem case15lllrrllrlllrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 8438) 20 3841) 28 80750) := by
  apply EmptyBox.test case15lllrrllrlllrrData
  decide +kernel

theorem case15lllrrllrllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 8438) := by
  apply EmptyBox.test case15lllrrllrllrData
  decide +kernel

theorem case15lllrrllrlrllll : EmptyBox (config 8 15) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 7893) 29 34325) 28 84025) 4 14375) := by
  apply EmptyBox.test case15lllrrllrlrllllData
  decide +kernel

theorem case15lllrrllrlrlllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 7893) 29 34325) 28 84025) 4 14375) := by
  apply EmptyBox.test case15lllrrllrlrlllrData
  decide +kernel

theorem case15lllrrllrlrllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 7893) 29 34325) 28 84025) := by
  apply EmptyBox.test case15lllrrllrlrllrData
  decide +kernel

theorem case15lllrrllrlrlrll : EmptyBox (config 8 15) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 7893) 29 34325) 4 15289) 2 20441) := by
  apply EmptyBox.test case15lllrrllrlrlrllData
  decide +kernel

theorem case15lllrrllrlrlrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 7893) 29 34325) 4 15289) 2 20441) := by
  apply EmptyBox.test case15lllrrllrlrlrlrData
  decide +kernel

theorem case15lllrrllrlrlrrllll : EmptyBox (config 8 15) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 7893) 29 34325) 4 15289) 29 52082) 29 41783) 28 69379) 2 19823) := by
  apply EmptyBox.test case15lllrrllrlrlrrllllData
  decide +kernel

theorem case15lllrrllrlrlrrlllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 7893) 29 34325) 4 15289) 29 52082) 29 41783) 28 69379) 2 19823) := by
  apply EmptyBox.test case15lllrrllrlrlrrlllrData
  decide +kernel

theorem case15lllrrllrlrlrrllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 7893) 29 34325) 4 15289) 29 52082) 29 41783) 28 69379) := by
  apply EmptyBox.test case15lllrrllrlrlrrllrData
  decide +kernel

theorem case15lllrrllrlrlrrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 7893) 29 34325) 4 15289) 29 52082) 29 41783) := by
  apply EmptyBox.test case15lllrrllrlrlrrlrData
  decide +kernel

theorem case15lllrrllrlrlrrr : EmptyBox (config 8 15) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 7893) 29 34325) 4 15289) 29 52082) := by
  apply EmptyBox.test case15lllrrllrlrlrrrData
  decide +kernel

theorem case15lllrrllrlrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 11524) 20 7893) := by
  apply EmptyBox.test case15lllrrllrlrrData
  decide +kernel

theorem case15lllrrllrrl : EmptyBox (config 8 15) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 8808) := by
  apply EmptyBox.test case15lllrrllrrlData
  decide +kernel

theorem case15lllrrllrrrl : EmptyBox (config 8 15) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 8808) 29 34332) := by
  apply EmptyBox.test case15lllrrllrrrlData
  decide +kernel

theorem case15lllrrllrrrrll : EmptyBox (config 8 15) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 8808) 29 34332) 20 8788) 4 15653) := by
  apply EmptyBox.test case15lllrrllrrrrllData
  decide +kernel

theorem case15lllrrllrrrrlrl : EmptyBox (config 8 15) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 8808) 29 34332) 20 8788) 4 15653) 20 3988) := by
  apply EmptyBox.test case15lllrrllrrrrlrlData
  decide +kernel

theorem case15lllrrllrrrrlrrl : EmptyBox (config 8 15) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 8808) 29 34332) 20 8788) 4 15653) 20 3988) 2 20441) := by
  apply EmptyBox.test case15lllrrllrrrrlrrlData
  decide +kernel

theorem case15lllrrllrrrrlrrr : EmptyBox (config 8 15) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 8808) 29 34332) 20 8788) 4 15653) 20 3988) 2 20441) := by
  apply EmptyBox.test case15lllrrllrrrrlrrrData
  decide +kernel

theorem case15lllrrllrrrrr : EmptyBox (config 8 15) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) 4 11023) 5 15291) 3 8808) 29 34332) 20 8788) := by
  apply EmptyBox.test case15lllrrllrrrrrData
  decide +kernel

theorem case15lllrrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) 2 23378) := by
  apply EmptyBox.test case15lllrrlrData
  decide +kernel

theorem case15lllrrr : EmptyBox (config 8 15) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 3 4812) 20 12462) := by
  apply EmptyBox.test case15lllrrrData
  decide +kernel

theorem case15llrlllllll : EmptyBox (config 8 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) := by
  apply EmptyBox.test case15llrlllllllData
  decide +kernel

theorem case15llrllllllrl : EmptyBox (config 8 15) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) 20 1871) := by
  apply EmptyBox.test case15llrllllllrlData
  decide +kernel

theorem case15llrllllllrrl : EmptyBox (config 8 15) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) 20 1871) 5 3758) := by
  apply EmptyBox.test case15llrllllllrrlData
  decide +kernel

theorem case15llrllllllrrrlll : EmptyBox (config 8 15) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) 20 1871) 5 3758) 4 23260) 29 49426) 3 5152) := by
  apply EmptyBox.test case15llrllllllrrrlllData
  decide +kernel

theorem case15llrllllllrrrllrllll : EmptyBox (config 8 15) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) 20 1871) 5 3758) 4 23260) 29 49426) 3 5152) 2 19497) 29 39592) 3 12401) 5 6872) := by
  apply EmptyBox.test case15llrllllllrrrllrllllData
  decide +kernel

theorem case15llrllllllrrrllrlllrll : EmptyBox (config 8 15) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) 20 1871) 5 3758) 4 23260) 29 49426) 3 5152) 2 19497) 29 39592) 3 12401) 5 6872) 1 25584) 4 20805) := by
  apply EmptyBox.test case15llrllllllrrrllrlllrllData
  decide +kernel

theorem case15llrllllllrrrllrlllrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) 20 1871) 5 3758) 4 23260) 29 49426) 3 5152) 2 19497) 29 39592) 3 12401) 5 6872) 1 25584) 4 20805) := by
  apply EmptyBox.test case15llrllllllrrrllrlllrlrData
  decide +kernel

theorem case15llrllllllrrrllrlllrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) 20 1871) 5 3758) 4 23260) 29 49426) 3 5152) 2 19497) 29 39592) 3 12401) 5 6872) 1 25584) := by
  apply EmptyBox.test case15llrllllllrrrllrlllrrData
  decide +kernel

theorem case15llrllllllrrrllrllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) 20 1871) 5 3758) 4 23260) 29 49426) 3 5152) 2 19497) 29 39592) 3 12401) := by
  apply EmptyBox.test case15llrllllllrrrllrllrData
  decide +kernel

theorem case15llrllllllrrrllrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) 20 1871) 5 3758) 4 23260) 29 49426) 3 5152) 2 19497) 29 39592) := by
  apply EmptyBox.test case15llrllllllrrrllrlrData
  decide +kernel

theorem case15llrllllllrrrllrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) 20 1871) 5 3758) 4 23260) 29 49426) 3 5152) 2 19497) := by
  apply EmptyBox.test case15llrllllllrrrllrrData
  decide +kernel

theorem case15llrllllllrrrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) 20 1871) 5 3758) 4 23260) 29 49426) := by
  apply EmptyBox.test case15llrllllllrrrlrData
  decide +kernel

theorem case15llrllllllrrrr : EmptyBox (config 8 15) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 29 26011) 20 1871) 5 3758) 4 23260) := by
  apply EmptyBox.test case15llrllllllrrrrData
  decide +kernel

theorem case15llrlllllrll : EmptyBox (config 8 15) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 4 22842) 5 6393) := by
  apply EmptyBox.test case15llrlllllrllData
  decide +kernel

theorem case15llrlllllrlrl : EmptyBox (config 8 15) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 4 22842) 5 6393) 3 6881) := by
  apply EmptyBox.test case15llrlllllrlrlData
  decide +kernel

theorem case15llrlllllrlrrllllll : EmptyBox (config 8 15) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 20 15739) 4 26394) 2 24995) 5 11023) 20 11120) 20 4967) 4 22842) 5 6393) 3 6881) 20 9041) 29 36925) 2 21025) 3 12151) 1 25584) 5 9078) := by
  apply EmptyBox.test case15llrlllllrlrrllllllData
  decide +kernel
