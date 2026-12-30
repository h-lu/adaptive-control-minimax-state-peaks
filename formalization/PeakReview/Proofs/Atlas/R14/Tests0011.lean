module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R14.Data0011

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R14

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case40llrlllrrllrrrllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 2 27256) 3 9503) 29 65520) 4 8033) 5 9078) := by
  apply EmptyBox.test case40llrlllrrllrrrllrData
  decide +kernel

theorem case40llrlllrrllrrrlr : EmptyBox (config 14 40) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 2 27256) 3 9503) 29 65520) 4 8033) := by
  apply EmptyBox.test case40llrlllrrllrrrlrData
  decide +kernel

theorem case40llrlllrrllrrrr : EmptyBox (config 14 40) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 2 27256) 3 9503) 29 65520) := by
  apply EmptyBox.test case40llrlllrrllrrrrData
  decide +kernel

theorem case40llrlllrrlr : EmptyBox (config 14 40) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) := by
  apply EmptyBox.test case40llrlllrrlrData
  decide +kernel

theorem case40llrlllrrr : EmptyBox (config 14 40) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) := by
  apply EmptyBox.test case40llrlllrrrData
  decide +kernel

theorem case40llrllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) := by
  apply EmptyBox.test case40llrllrData
  decide +kernel

theorem case40llrlrll : EmptyBox (config 14 40) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 4 5657) := by
  apply EmptyBox.test case40llrlrllData
  decide +kernel

theorem case40llrlrlrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 4 5657) 2 23265) := by
  apply EmptyBox.test case40llrlrlrlData
  decide +kernel

theorem case40llrlrlrrl : EmptyBox (config 14 40) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 4 5657) 2 23265) 3 9503) := by
  apply EmptyBox.test case40llrlrlrrlData
  decide +kernel

theorem case40llrlrlrrrl : EmptyBox (config 14 40) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 4 5657) 2 23265) 3 9503) 2 27256) := by
  apply EmptyBox.test case40llrlrlrrrlData
  decide +kernel

theorem case40llrlrlrrrr : EmptyBox (config 14 40) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 4 5657) 2 23265) 3 9503) 2 27256) := by
  apply EmptyBox.test case40llrlrlrrrrData
  decide +kernel

theorem case40llrlrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) := by
  apply EmptyBox.test case40llrlrrData
  decide +kernel

theorem case40llrrllll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 29 78992) 5 11023) 20 14060) 2 23265) := by
  apply EmptyBox.test case40llrrllllData
  decide +kernel

theorem case40llrrlllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 29 78992) 5 11023) 20 14060) 2 23265) := by
  apply EmptyBox.test case40llrrlllrData
  decide +kernel

theorem case40llrrllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 29 78992) 5 11023) 20 14060) := by
  apply EmptyBox.test case40llrrllrData
  decide +kernel

theorem case40llrrlr : EmptyBox (config 14 40) (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 29 78992) 5 11023) := by
  apply EmptyBox.test case40llrrlrData
  decide +kernel

theorem case40llrrr : EmptyBox (config 14 40) (setLo (setLo (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 29 78992) := by
  apply EmptyBox.test case40llrrrData
  decide +kernel

theorem case40lr : EmptyBox (config 14 40) (setLo (setHi (seed (config 14 40)) 4 16817) 5 19005) := by
  apply EmptyBox.test case40lrData
  decide +kernel

theorem case40r : EmptyBox (config 14 40) (setLo (seed (config 14 40)) 4 16817) := by
  apply EmptyBox.test case40rData
  decide +kernel

theorem case48lllll : EmptyBox (config 14 48) (setHi (setHi (setHi (setHi (setHi (seed (config 14 48)) 4 19005) 5 17525) 29 48790) 4 10530) 2 6881) := by
  apply EmptyBox.test case48lllllData
  decide +kernel

theorem case48llllr : EmptyBox (config 14 48) (setLo (setHi (setHi (setHi (setHi (seed (config 14 48)) 4 19005) 5 17525) 29 48790) 4 10530) 2 6881) := by
  apply EmptyBox.test case48llllrData
  decide +kernel

theorem case48lllr : EmptyBox (config 14 48) (setLo (setHi (setHi (setHi (seed (config 14 48)) 4 19005) 5 17525) 29 48790) 4 10530) := by
  apply EmptyBox.test case48lllrData
  decide +kernel

theorem case48llr : EmptyBox (config 14 48) (setLo (setHi (setHi (seed (config 14 48)) 4 19005) 5 17525) 29 48790) := by
  apply EmptyBox.test case48llrData
  decide +kernel

theorem case48lr : EmptyBox (config 14 48) (setLo (setHi (seed (config 14 48)) 4 19005) 5 17525) := by
  apply EmptyBox.test case48lrData
  decide +kernel

theorem case48r : EmptyBox (config 14 48) (setLo (seed (config 14 48)) 4 19005) := by
  apply EmptyBox.test case48rData
  decide +kernel

theorem case52lll : EmptyBox (config 14 52) (setHi (setHi (setHi (seed (config 14 52)) 4 19005) 5 17514) 29 48790) := by
  apply EmptyBox.test case52lllData
  decide +kernel

theorem case52llr : EmptyBox (config 14 52) (setLo (setHi (setHi (seed (config 14 52)) 4 19005) 5 17514) 29 48790) := by
  apply EmptyBox.test case52llrData
  decide +kernel

theorem case52lr : EmptyBox (config 14 52) (setLo (setHi (seed (config 14 52)) 4 19005) 5 17514) := by
  apply EmptyBox.test case52lrData
  decide +kernel

theorem case52r : EmptyBox (config 14 52) (setLo (seed (config 14 52)) 4 19005) := by
  apply EmptyBox.test case52rData
  decide +kernel

theorem case56llllll : EmptyBox (config 14 56) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) 20 6202) 29 48962) 2 6881) := by
  apply EmptyBox.test case56llllllData
  decide +kernel

theorem case56lllllrlll : EmptyBox (config 14 56) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) 20 6202) 29 48962) 2 6881) 4 11023) 5 6498) 4 6393) := by
  apply EmptyBox.test case56lllllrlllData
  decide +kernel

theorem case56lllllrllr : EmptyBox (config 14 56) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) 20 6202) 29 48962) 2 6881) 4 11023) 5 6498) 4 6393) := by
  apply EmptyBox.test case56lllllrllrData
  decide +kernel

theorem case56lllllrlr : EmptyBox (config 14 56) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) 20 6202) 29 48962) 2 6881) 4 11023) 5 6498) := by
  apply EmptyBox.test case56lllllrlrData
  decide +kernel

theorem case56lllllrr : EmptyBox (config 14 56) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) 20 6202) 29 48962) 2 6881) 4 11023) := by
  apply EmptyBox.test case56lllllrrData
  decide +kernel

theorem case56llllr : EmptyBox (config 14 56) (setLo (setHi (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) 20 6202) 29 48962) := by
  apply EmptyBox.test case56llllrData
  decide +kernel

theorem case56lllr : EmptyBox (config 14 56) (setLo (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) 20 6202) := by
  apply EmptyBox.test case56lllrData
  decide +kernel

theorem case56llr : EmptyBox (config 14 56) (setLo (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) := by
  apply EmptyBox.test case56llrData
  decide +kernel

theorem case56lr : EmptyBox (config 14 56) (setLo (setHi (seed (config 14 56)) 5 15472) 4 19005) := by
  apply EmptyBox.test case56lrData
  decide +kernel

theorem case56r : EmptyBox (config 14 56) (setLo (seed (config 14 56)) 5 15472) := by
  apply EmptyBox.test case56rData
  decide +kernel

theorem case60llllllll : EmptyBox (config 14 60) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 20 6202) 29 53771) 4 11023) 5 6499) 4 6393) := by
  apply EmptyBox.test case60llllllllData
  decide +kernel

theorem case60lllllllr : EmptyBox (config 14 60) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 20 6202) 29 53771) 4 11023) 5 6499) 4 6393) := by
  apply EmptyBox.test case60lllllllrData
  decide +kernel

theorem case60llllllr : EmptyBox (config 14 60) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 20 6202) 29 53771) 4 11023) 5 6499) := by
  apply EmptyBox.test case60llllllrData
  decide +kernel

theorem case60lllllr : EmptyBox (config 14 60) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 20 6202) 29 53771) 4 11023) := by
  apply EmptyBox.test case60lllllrData
  decide +kernel

theorem case60llllrl : EmptyBox (config 14 60) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 20 6202) 29 53771) 4 11023) := by
  apply EmptyBox.test case60llllrlData
  decide +kernel
