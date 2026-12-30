module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R22.Data0006

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R22

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case28lllrrlrrrrllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 29 65520) 2 12582) 1 24412) 1 27922) := by
  apply EmptyBox.test case28lllrrlrrrrllrrData
  decide +kernel

theorem case28lllrrlrrrrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 29 65520) 2 12582) 1 24285) := by
  apply EmptyBox.test case28lllrrlrrrrlrlData
  decide +kernel

theorem case28lllrrlrrrrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 29 65520) 2 12582) 1 24285) := by
  apply EmptyBox.test case28lllrrlrrrrlrrData
  decide +kernel

theorem case28lllrrlrrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 29 65520) := by
  apply EmptyBox.test case28lllrrlrrrrrData
  decide +kernel

theorem case28lllrrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 3 9503) := by
  apply EmptyBox.test case28lllrrrlData
  decide +kernel

theorem case28lllrrrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 3 9503) 29 50571) := by
  apply EmptyBox.test case28lllrrrrlData
  decide +kernel

theorem case28lllrrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 3 9503) 29 50571) := by
  apply EmptyBox.test case28lllrrrrrData
  decide +kernel

theorem case28llr : EmptyBox (config 22 28) (setLo (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) := by
  apply EmptyBox.test case28llrData
  decide +kernel

theorem case28lr : EmptyBox (config 22 28) (setLo (setHi (seed (config 22 28)) 4 19005) 5 19005) := by
  apply EmptyBox.test case28lrData
  decide +kernel

theorem case28rllllll : EmptyBox (config 22 28) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) := by
  apply EmptyBox.test case28rllllllData
  decide +kernel

theorem case28rlllllrlll : EmptyBox (config 22 28) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) 3 9387) 2 5512) := by
  apply EmptyBox.test case28rlllllrlllData
  decide +kernel

theorem case28rlllllrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) 3 9387) 2 5512) := by
  apply EmptyBox.test case28rlllllrllrData
  decide +kernel

theorem case28rlllllrlrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) 3 9387) 20 6202) 2 5512) := by
  apply EmptyBox.test case28rlllllrlrllData
  decide +kernel

theorem case28rlllllrlrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) 3 9387) 20 6202) 2 5512) := by
  apply EmptyBox.test case28rlllllrlrlrData
  decide +kernel

theorem case28rlllllrlrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) 3 9387) 20 6202) 2 5512) := by
  apply EmptyBox.test case28rlllllrlrrlData
  decide +kernel

theorem case28rlllllrlrrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) 3 9387) 20 6202) 2 5512) 4 22625) := by
  apply EmptyBox.test case28rlllllrlrrrlData
  decide +kernel

theorem case28rlllllrlrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) 3 9387) 20 6202) 2 5512) 4 22625) := by
  apply EmptyBox.test case28rlllllrlrrrrData
  decide +kernel

theorem case28rlllllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) := by
  apply EmptyBox.test case28rlllllrrData
  decide +kernel

theorem case28rllllrllll : EmptyBox (config 22 28) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 6881) := by
  apply EmptyBox.test case28rllllrllllData
  decide +kernel

theorem case28rllllrlllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 6881) := by
  apply EmptyBox.test case28rllllrlllrData
  decide +kernel

theorem case28rllllrllrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 7363) 3 4271) := by
  apply EmptyBox.test case28rllllrllrllData
  decide +kernel

theorem case28rllllrllrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 7363) 3 4271) 5 3708) := by
  apply EmptyBox.test case28rllllrllrlrlData
  decide +kernel

theorem case28rllllrllrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 7363) 3 4271) 5 3708) := by
  apply EmptyBox.test case28rllllrllrlrrData
  decide +kernel

theorem case28rllllrllrrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 7363) 4 22727) 1 25887) := by
  apply EmptyBox.test case28rllllrllrrllData
  decide +kernel

theorem case28rllllrllrrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 7363) 4 22727) 1 25887) 2 13136) := by
  apply EmptyBox.test case28rllllrllrrlrlData
  decide +kernel

theorem case28rllllrllrrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 7363) 4 22727) 1 25887) 2 13136) := by
  apply EmptyBox.test case28rllllrllrrlrrData
  decide +kernel

theorem case28rllllrllrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 7363) 4 22727) := by
  apply EmptyBox.test case28rllllrllrrrData
  decide +kernel

theorem case28rllllrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) := by
  apply EmptyBox.test case28rllllrlrlData
  decide +kernel

theorem case28rllllrlrrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 7876) := by
  apply EmptyBox.test case28rllllrlrrllData
  decide +kernel

theorem case28rllllrlrrlrlll : EmptyBox (config 22 28) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 7876) 4 22727) 3 9160) 2 13188) := by
  apply EmptyBox.test case28rllllrlrrlrlllData
  decide +kernel

theorem case28rllllrlrrlrllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 7876) 4 22727) 3 9160) 2 13188) 3 5313) := by
  apply EmptyBox.test case28rllllrlrrlrllrlData
  decide +kernel

theorem case28rllllrlrrlrllrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 7876) 4 22727) 3 9160) 2 13188) 3 5313) 4 21164) := by
  apply EmptyBox.test case28rllllrlrrlrllrrlData
  decide +kernel

theorem case28rllllrlrrlrllrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 7876) 4 22727) 3 9160) 2 13188) 3 5313) 4 21164) := by
  apply EmptyBox.test case28rllllrlrrlrllrrrData
  decide +kernel

theorem case28rllllrlrrlrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 7876) 4 22727) 3 9160) := by
  apply EmptyBox.test case28rllllrlrrlrlrData
  decide +kernel

theorem case28rllllrlrrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 7876) 4 22727) := by
  apply EmptyBox.test case28rllllrlrrlrrData
  decide +kernel
