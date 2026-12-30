module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R18.Data0028

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R18

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case40lllllrr : EmptyBox (config 18 40) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 18 40)) 4 19005) 5 19005) 4 11023) 5 11023) 20 14060) 4 6393) 29 65520) := by
  apply EmptyBox.test case40lllllrrData
  decide +kernel

theorem case40llllr : EmptyBox (config 18 40) (setLo (setHi (setHi (setHi (setHi (seed (config 18 40)) 4 19005) 5 19005) 4 11023) 5 11023) 20 14060) := by
  apply EmptyBox.test case40llllrData
  decide +kernel

theorem case40lllrl : EmptyBox (config 18 40) (setHi (setLo (setHi (setHi (setHi (seed (config 18 40)) 4 19005) 5 19005) 4 11023) 5 11023) 29 48790) := by
  apply EmptyBox.test case40lllrlData
  decide +kernel

theorem case40lllrrll : EmptyBox (config 18 40) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 18 40)) 4 19005) 5 19005) 4 11023) 5 11023) 29 48790) 29 76494) 4 6393) := by
  apply EmptyBox.test case40lllrrllData
  decide +kernel

theorem case40lllrrlr : EmptyBox (config 18 40) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 18 40)) 4 19005) 5 19005) 4 11023) 5 11023) 29 48790) 29 76494) 4 6393) := by
  apply EmptyBox.test case40lllrrlrData
  decide +kernel

theorem case40lllrrr : EmptyBox (config 18 40) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 18 40)) 4 19005) 5 19005) 4 11023) 5 11023) 29 48790) 29 76494) := by
  apply EmptyBox.test case40lllrrrData
  decide +kernel

theorem case40llr : EmptyBox (config 18 40) (setLo (setHi (setHi (seed (config 18 40)) 4 19005) 5 19005) 4 11023) := by
  apply EmptyBox.test case40llrData
  decide +kernel

theorem case40lr : EmptyBox (config 18 40) (setLo (setHi (seed (config 18 40)) 4 19005) 5 19005) := by
  apply EmptyBox.test case40lrData
  decide +kernel

theorem case40r : EmptyBox (config 18 40) (setLo (seed (config 18 40)) 4 19005) := by
  apply EmptyBox.test case40rData
  decide +kernel

theorem case42llllll : EmptyBox (config 18 42) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 42)) 4 19005) 5 16742) 4 11023) 5 9710) 29 65520) 2 25662) := by
  apply EmptyBox.test case42llllllData
  decide +kernel

theorem case42lllllr : EmptyBox (config 18 42) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 18 42)) 4 19005) 5 16742) 4 11023) 5 9710) 29 65520) 2 25662) := by
  apply EmptyBox.test case42lllllrData
  decide +kernel

theorem case42llllr : EmptyBox (config 18 42) (setLo (setHi (setHi (setHi (setHi (seed (config 18 42)) 4 19005) 5 16742) 4 11023) 5 9710) 29 65520) := by
  apply EmptyBox.test case42llllrData
  decide +kernel

theorem case42lllr : EmptyBox (config 18 42) (setLo (setHi (setHi (setHi (seed (config 18 42)) 4 19005) 5 16742) 4 11023) 5 9710) := by
  apply EmptyBox.test case42lllrData
  decide +kernel

theorem case42llr : EmptyBox (config 18 42) (setLo (setHi (setHi (seed (config 18 42)) 4 19005) 5 16742) 4 11023) := by
  apply EmptyBox.test case42llrData
  decide +kernel

theorem case42lr : EmptyBox (config 18 42) (setLo (setHi (seed (config 18 42)) 4 19005) 5 16742) := by
  apply EmptyBox.test case42lrData
  decide +kernel

theorem case42r : EmptyBox (config 18 42) (setLo (seed (config 18 42)) 4 19005) := by
  apply EmptyBox.test case42rData
  decide +kernel

theorem case48ll : EmptyBox (config 18 48) (setHi (setHi (seed (config 18 48)) 4 19005) 29 48790) := by
  apply EmptyBox.test case48llData
  decide +kernel

theorem case48lrlllll : EmptyBox (config 18 48) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 18 48)) 4 19005) 29 48790) 5 13763) 4 11023) 28 58641) 5 7983) 2 7085) := by
  apply EmptyBox.test case48lrlllllData
  decide +kernel

theorem case48lrllllr : EmptyBox (config 18 48) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 18 48)) 4 19005) 29 48790) 5 13763) 4 11023) 28 58641) 5 7983) 2 7085) := by
  apply EmptyBox.test case48lrllllrData
  decide +kernel

theorem case48lrlllr : EmptyBox (config 18 48) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 18 48)) 4 19005) 29 48790) 5 13763) 4 11023) 28 58641) 5 7983) := by
  apply EmptyBox.test case48lrlllrData
  decide +kernel

theorem case48lrllr : EmptyBox (config 18 48) (setLo (setHi (setHi (setLo (setHi (seed (config 18 48)) 4 19005) 29 48790) 5 13763) 4 11023) 28 58641) := by
  apply EmptyBox.test case48lrllrData
  decide +kernel

theorem case48lrlr : EmptyBox (config 18 48) (setLo (setHi (setLo (setHi (seed (config 18 48)) 4 19005) 29 48790) 5 13763) 4 11023) := by
  apply EmptyBox.test case48lrlrData
  decide +kernel

theorem case48lrr : EmptyBox (config 18 48) (setLo (setLo (setHi (seed (config 18 48)) 4 19005) 29 48790) 5 13763) := by
  apply EmptyBox.test case48lrrData
  decide +kernel

theorem case48r : EmptyBox (config 18 48) (setLo (seed (config 18 48)) 4 19005) := by
  apply EmptyBox.test case48rData
  decide +kernel

theorem case56llllllllllll : EmptyBox (config 18 56) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 29 84712) 5 6393) := by
  apply EmptyBox.test case56llllllllllllData
  decide +kernel

theorem case56lllllllllllr : EmptyBox (config 18 56) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 29 84712) 5 6393) := by
  apply EmptyBox.test case56lllllllllllrData
  decide +kernel

theorem case56llllllllllr : EmptyBox (config 18 56) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 29 84712) := by
  apply EmptyBox.test case56llllllllllrData
  decide +kernel

theorem case56lllllllllrll : EmptyBox (config 18 56) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 57837) := by
  apply EmptyBox.test case56lllllllllrllData
  decide +kernel

theorem case56lllllllllrlrlll : EmptyBox (config 18 56) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 57837) 29 79911) 5 6148) 3 10315) := by
  apply EmptyBox.test case56lllllllllrlrlllData
  decide +kernel

theorem case56lllllllllrlrllrl : EmptyBox (config 18 56) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 57837) 29 79911) 5 6148) 3 10315) 2 4438) := by
  apply EmptyBox.test case56lllllllllrlrllrlData
  decide +kernel

theorem case56lllllllllrlrllrr : EmptyBox (config 18 56) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 57837) 29 79911) 5 6148) 3 10315) 2 4438) := by
  apply EmptyBox.test case56lllllllllrlrllrrData
  decide +kernel

theorem case56lllllllllrlrlr : EmptyBox (config 18 56) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 57837) 29 79911) 5 6148) := by
  apply EmptyBox.test case56lllllllllrlrlrData
  decide +kernel

theorem case56lllllllllrlrr : EmptyBox (config 18 56) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 57837) 29 79911) := by
  apply EmptyBox.test case56lllllllllrlrrData
  decide +kernel

theorem case56lllllllllrrllll : EmptyBox (config 18 56) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 85055) 5 6393) 20 4372) 3 9503) := by
  apply EmptyBox.test case56lllllllllrrllllData
  decide +kernel

theorem case56lllllllllrrlllrl : EmptyBox (config 18 56) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 85055) 5 6393) 20 4372) 3 9503) 29 24299) := by
  apply EmptyBox.test case56lllllllllrrlllrlData
  decide +kernel

theorem case56lllllllllrrlllrrll : EmptyBox (config 18 56) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 85055) 5 6393) 20 4372) 3 9503) 29 24299) 1 8213) 20 1542) := by
  apply EmptyBox.test case56lllllllllrrlllrrllData
  decide +kernel

theorem case56lllllllllrrlllrrlrl : EmptyBox (config 18 56) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 85055) 5 6393) 20 4372) 3 9503) 29 24299) 1 8213) 20 1542) 4 9078) := by
  apply EmptyBox.test case56lllllllllrrlllrrlrlData
  decide +kernel

theorem case56lllllllllrrlllrrlrr : EmptyBox (config 18 56) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 85055) 5 6393) 20 4372) 3 9503) 29 24299) 1 8213) 20 1542) 4 9078) := by
  apply EmptyBox.test case56lllllllllrrlllrrlrrData
  decide +kernel

theorem case56lllllllllrrlllrrr : EmptyBox (config 18 56) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 85055) 5 6393) 20 4372) 3 9503) 29 24299) 1 8213) := by
  apply EmptyBox.test case56lllllllllrrlllrrrData
  decide +kernel

theorem case56lllllllllrrllr : EmptyBox (config 18 56) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 85055) 5 6393) 20 4372) := by
  apply EmptyBox.test case56lllllllllrrllrData
  decide +kernel

theorem case56lllllllllrrlr : EmptyBox (config 18 56) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 85055) 5 6393) := by
  apply EmptyBox.test case56lllllllllrrlrData
  decide +kernel

theorem case56lllllllllrrr : EmptyBox (config 18 56) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) 4 6393) 2 7651) 29 85055) := by
  apply EmptyBox.test case56lllllllllrrrData
  decide +kernel

theorem case56llllllllr : EmptyBox (config 18 56) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 20 6017) := by
  apply EmptyBox.test case56llllllllrData
  decide +kernel

theorem case56lllllllrlll : EmptyBox (config 18 56) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 29 80173) 5 4959) 4 6393) := by
  apply EmptyBox.test case56lllllllrlllData
  decide +kernel

theorem case56lllllllrllr : EmptyBox (config 18 56) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 29 80173) 5 4959) 4 6393) := by
  apply EmptyBox.test case56lllllllrllrData
  decide +kernel

theorem case56lllllllrlr : EmptyBox (config 18 56) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 29 80173) 5 4959) := by
  apply EmptyBox.test case56lllllllrlrData
  decide +kernel

theorem case56lllllllrr : EmptyBox (config 18 56) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) 28 58641) 29 80173) := by
  apply EmptyBox.test case56lllllllrrData
  decide +kernel

theorem case56llllllr : EmptyBox (config 18 56) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 5 11023) := by
  apply EmptyBox.test case56llllllrData
  decide +kernel

theorem case56lllllrlllll : EmptyBox (config 18 56) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 18 56)) 20 22572) 4 19005) 20 16336) 5 19005) 20 11056) 4 11023) 29 56594) 5 8238) 4 15653) 2 8302) 5 4778) := by
  apply EmptyBox.test case56lllllrlllllData
  decide +kernel
