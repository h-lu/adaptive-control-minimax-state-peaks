module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0011

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case11lrllrlrrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 50423) 2 22251) 20 7406) := by
  apply EmptyBox.test case11lrllrlrrlllData
  decide +kernel

theorem case11lrllrlrrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 50423) 2 22251) 20 7406) := by
  apply EmptyBox.test case11lrllrlrrllrData
  decide +kernel

theorem case11lrllrlrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 50423) 2 22251) := by
  apply EmptyBox.test case11lrllrlrrlrData
  decide +kernel

theorem case11lrllrlrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 50423) := by
  apply EmptyBox.test case11lrllrlrrrData
  decide +kernel

theorem case11lrllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) := by
  apply EmptyBox.test case11lrllrrData
  decide +kernel

theorem case11lrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) := by
  apply EmptyBox.test case11lrlrData
  decide +kernel

theorem case11lrr : EmptyBox (config 8 11) (setLo (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) := by
  apply EmptyBox.test case11lrrData
  decide +kernel

theorem case11rlllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) := by
  apply EmptyBox.test case11rlllllData
  decide +kernel

theorem case11rllllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) := by
  apply EmptyBox.test case11rllllrlData
  decide +kernel

theorem case11rllllrrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) := by
  apply EmptyBox.test case11rllllrrlllData
  decide +kernel

theorem case11rllllrrllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) := by
  apply EmptyBox.test case11rllllrrllrlData
  decide +kernel

theorem case11rllllrrllrrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) 2 21207) := by
  apply EmptyBox.test case11rllllrrllrrlllData
  decide +kernel

theorem case11rllllrrllrrllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) 2 21207) 4 15522) := by
  apply EmptyBox.test case11rllllrrllrrllrlData
  decide +kernel

theorem case11rllllrrllrrllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) 2 21207) 4 15522) 3 12022) := by
  apply EmptyBox.test case11rllllrrllrrllrrlData
  decide +kernel

theorem case11rllllrrllrrllrrrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) 2 21207) 4 15522) 3 12022) 29 37183) 28 51448) 2 22927) := by
  apply EmptyBox.test case11rllllrrllrrllrrrlllData
  decide +kernel

theorem case11rllllrrllrrllrrrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) 2 21207) 4 15522) 3 12022) 29 37183) 28 51448) 2 22927) := by
  apply EmptyBox.test case11rllllrrllrrllrrrllrData
  decide +kernel

theorem case11rllllrrllrrllrrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) 2 21207) 4 15522) 3 12022) 29 37183) 28 51448) := by
  apply EmptyBox.test case11rllllrrllrrllrrrlrData
  decide +kernel

theorem case11rllllrrllrrllrrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) 2 21207) 4 15522) 3 12022) 29 37183) := by
  apply EmptyBox.test case11rllllrrllrrllrrrrData
  decide +kernel

theorem case11rllllrrllrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) := by
  apply EmptyBox.test case11rllllrrllrrlrData
  decide +kernel

theorem case11rllllrrllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) := by
  apply EmptyBox.test case11rllllrrllrrrData
  decide +kernel

theorem case11rllllrrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 20 2864) := by
  apply EmptyBox.test case11rllllrrlrlData
  decide +kernel

theorem case11rllllrrlrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 20 2864) 4 14073) := by
  apply EmptyBox.test case11rllllrrlrrlData
  decide +kernel

theorem case11rllllrrlrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 20 2864) 4 14073) 29 23567) := by
  apply EmptyBox.test case11rllllrrlrrrlData
  decide +kernel

theorem case11rllllrrlrrrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 20 2864) 4 14073) 29 23567) 2 29754) 5 25433) := by
  apply EmptyBox.test case11rllllrrlrrrrllData
  decide +kernel

theorem case11rllllrrlrrrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 20 2864) 4 14073) 29 23567) 2 29754) 5 25433) := by
  apply EmptyBox.test case11rllllrrlrrrrlrData
  decide +kernel

theorem case11rllllrrlrrrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 20 2864) 4 14073) 29 23567) 2 29754) := by
  apply EmptyBox.test case11rllllrrlrrrrrData
  decide +kernel

theorem case11rllllrrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 28 80480) 2 24094) := by
  apply EmptyBox.test case11rllllrrrllData
  decide +kernel

theorem case11rllllrrrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 28 80480) 2 24094) 4 14073) := by
  apply EmptyBox.test case11rllllrrrlrlData
  decide +kernel

theorem case11rllllrrrlrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 28 80480) 2 24094) 4 14073) 5 26988) := by
  apply EmptyBox.test case11rllllrrrlrrlData
  decide +kernel

theorem case11rllllrrrlrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 28 80480) 2 24094) 4 14073) 5 26988) := by
  apply EmptyBox.test case11rllllrrrlrrrData
  decide +kernel

theorem case11rllllrrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 28 80480) := by
  apply EmptyBox.test case11rllllrrrrData
  decide +kernel

theorem case11rlllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) := by
  apply EmptyBox.test case11rlllrData
  decide +kernel

theorem case11rllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) := by
  apply EmptyBox.test case11rllrData
  decide +kernel

theorem case11rlrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) := by
  apply EmptyBox.test case11rlrllData
  decide +kernel

theorem case11rlrlrllllllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 3 11938) := by
  apply EmptyBox.test case11rlrlrllllllllData
  decide +kernel

theorem case11rlrlrlllllllrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 3 11938) 5 22315) 4 22343) := by
  apply EmptyBox.test case11rlrlrlllllllrllData
  decide +kernel

theorem case11rlrlrlllllllrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 3 11938) 5 22315) 4 22343) := by
  apply EmptyBox.test case11rlrlrlllllllrlrData
  decide +kernel

theorem case11rlrlrlllllllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 3 11938) 5 22315) 4 23580) := by
  apply EmptyBox.test case11rlrlrlllllllrrlData
  decide +kernel

theorem case11rlrlrlllllllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 3 11938) 5 22315) 4 23580) := by
  apply EmptyBox.test case11rlrlrlllllllrrrData
  decide +kernel

theorem case11rlrlrllllllrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 2 23385) 3 11938) := by
  apply EmptyBox.test case11rlrlrllllllrllData
  decide +kernel

theorem case11rlrlrllllllrlrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 2 23385) 3 11938) 4 22343) 5 23075) := by
  apply EmptyBox.test case11rlrlrllllllrlrllData
  decide +kernel

theorem case11rlrlrllllllrlrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 2 23385) 3 11938) 4 22343) 5 23075) := by
  apply EmptyBox.test case11rlrlrllllllrlrlrData
  decide +kernel

theorem case11rlrlrllllllrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 2 23385) 3 11938) 4 22343) := by
  apply EmptyBox.test case11rlrlrllllllrlrrData
  decide +kernel

theorem case11rlrlrllllllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 2 23385) := by
  apply EmptyBox.test case11rlrlrllllllrrData
  decide +kernel

theorem case11rlrlrlllllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) := by
  apply EmptyBox.test case11rlrlrlllllrData
  decide +kernel

theorem case11rlrlrllllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 3 11818) := by
  apply EmptyBox.test case11rlrlrllllrlData
  decide +kernel

theorem case11rlrlrllllrrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 3 11818) 28 57964) 2 21370) 5 29356) := by
  apply EmptyBox.test case11rlrlrllllrrlllData
  decide +kernel

theorem case11rlrlrllllrrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 3 11818) 28 57964) 2 21370) 5 29356) := by
  apply EmptyBox.test case11rlrlrllllrrllrData
  decide +kernel

theorem case11rlrlrllllrrlrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 3 11818) 28 57964) 2 21370) 2 23706) 4 23614) := by
  apply EmptyBox.test case11rlrlrllllrrlrllData
  decide +kernel

theorem case11rlrlrllllrrlrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 3 11818) 28 57964) 2 21370) 2 23706) 4 23614) := by
  apply EmptyBox.test case11rlrlrllllrrlrlrData
  decide +kernel

theorem case11rlrlrllllrrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 3 11818) 28 57964) 2 21370) 2 23706) := by
  apply EmptyBox.test case11rlrlrllllrrlrrData
  decide +kernel

theorem case11rlrlrllllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 3 11818) 28 57964) := by
  apply EmptyBox.test case11rlrlrllllrrrData
  decide +kernel

theorem case11rlrlrlllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) := by
  apply EmptyBox.test case11rlrlrlllrData
  decide +kernel

theorem case11rlrlrllrllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 23265) 5 24970) 4 23614) 3 9728) := by
  apply EmptyBox.test case11rlrlrllrllllData
  decide +kernel

theorem case11rlrlrllrlllrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 23265) 5 24970) 4 23614) 3 9728) 29 46255) 28 58841) 2 20375) := by
  apply EmptyBox.test case11rlrlrllrlllrlllData
  decide +kernel

theorem case11rlrlrllrlllrllrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 23265) 5 24970) 4 23614) 3 9728) 29 46255) 28 58841) 2 20375) 5 22063) 2 21746) 3 13139) := by
  apply EmptyBox.test case11rlrlrllrlllrllrlllData
  decide +kernel
