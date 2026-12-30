module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R10.Data0012

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R10

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case32lllllrlrl : EmptyBox (config 10 32) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) := by
  apply EmptyBox.test case32lllllrlrlData
  decide +kernel

theorem case32lllllrlrrl : EmptyBox (config 10 32) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25887) := by
  apply EmptyBox.test case32lllllrlrrlData
  decide +kernel

theorem case32lllllrlrrr : EmptyBox (config 10 32) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25887) := by
  apply EmptyBox.test case32lllllrlrrrData
  decide +kernel

theorem case32lllllrr : EmptyBox (config 10 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) := by
  apply EmptyBox.test case32lllllrrData
  decide +kernel

theorem case32llllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) := by
  apply EmptyBox.test case32llllrData
  decide +kernel

theorem case32lllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) := by
  apply EmptyBox.test case32lllrData
  decide +kernel

theorem case32llrllllllllll : EmptyBox (config 10 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 73362) 4 5199) 5 6393) := by
  apply EmptyBox.test case32llrllllllllllData
  decide +kernel

theorem case32llrlllllllllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 73362) 4 5199) 5 6393) := by
  apply EmptyBox.test case32llrlllllllllrData
  decide +kernel

theorem case32llrllllllllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 73362) 4 5199) := by
  apply EmptyBox.test case32llrllllllllrData
  decide +kernel

theorem case32llrlllllllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 73362) := by
  apply EmptyBox.test case32llrlllllllrData
  decide +kernel

theorem case32llrllllllrllll : EmptyBox (config 10 32) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 75186) 4 5304) 3 24059) 5 6393) := by
  apply EmptyBox.test case32llrllllllrllllData
  decide +kernel

theorem case32llrllllllrlllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 75186) 4 5304) 3 24059) 5 6393) := by
  apply EmptyBox.test case32llrllllllrlllrData
  decide +kernel

theorem case32llrllllllrllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 75186) 4 5304) 3 24059) := by
  apply EmptyBox.test case32llrllllllrllrData
  decide +kernel

theorem case32llrllllllrlr : EmptyBox (config 10 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 75186) 4 5304) := by
  apply EmptyBox.test case32llrllllllrlrData
  decide +kernel

theorem case32llrllllllrr : EmptyBox (config 10 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) 2 25887) 29 75186) := by
  apply EmptyBox.test case32llrllllllrrData
  decide +kernel

theorem case32llrlllllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) 20 6445) := by
  apply EmptyBox.test case32llrlllllrData
  decide +kernel

theorem case32llrllllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) 5 11023) := by
  apply EmptyBox.test case32llrllllrData
  decide +kernel

theorem case32llrlllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) 3 27680) := by
  apply EmptyBox.test case32llrlllrData
  decide +kernel

theorem case32llrllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) 4 9763) := by
  apply EmptyBox.test case32llrllrData
  decide +kernel

theorem case32llrlr : EmptyBox (config 10 32) (setLo (setHi (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) 5 19005) := by
  apply EmptyBox.test case32llrlrData
  decide +kernel

theorem case32llrr : EmptyBox (config 10 32) (setLo (setLo (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 29 87065) := by
  apply EmptyBox.test case32llrrData
  decide +kernel

theorem case32lr : EmptyBox (config 10 32) (setLo (setHi (seed (config 10 32)) 4 23246) 20 19834) := by
  apply EmptyBox.test case32lrData
  decide +kernel

theorem case32r : EmptyBox (config 10 32) (setLo (seed (config 10 32)) 4 23246) := by
  apply EmptyBox.test case32rData
  decide +kernel

theorem case40lllllllll : EmptyBox (config 10 40) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 29 65520) 2 25887) 28 58641) := by
  apply EmptyBox.test case40lllllllllData
  decide +kernel

theorem case40llllllllr : EmptyBox (config 10 40) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 29 65520) 2 25887) 28 58641) := by
  apply EmptyBox.test case40llllllllrData
  decide +kernel

theorem case40lllllllr : EmptyBox (config 10 40) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 29 65520) 2 25887) := by
  apply EmptyBox.test case40lllllllrData
  decide +kernel

theorem case40llllllrl : EmptyBox (config 10 40) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 29 65520) 4 3365) := by
  apply EmptyBox.test case40llllllrlData
  decide +kernel

theorem case40llllllrrl : EmptyBox (config 10 40) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 29 65520) 4 3365) 2 25177) := by
  apply EmptyBox.test case40llllllrrlData
  decide +kernel

theorem case40llllllrrr : EmptyBox (config 10 40) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 29 65520) 4 3365) 2 25177) := by
  apply EmptyBox.test case40llllllrrrData
  decide +kernel

theorem case40lllllrllll : EmptyBox (config 10 40) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 1 9503) 20 14060) 28 58641) 28 36592) := by
  apply EmptyBox.test case40lllllrllllData
  decide +kernel

theorem case40lllllrlllr : EmptyBox (config 10 40) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 1 9503) 20 14060) 28 58641) 28 36592) := by
  apply EmptyBox.test case40lllllrlllrData
  decide +kernel

theorem case40lllllrllr : EmptyBox (config 10 40) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 1 9503) 20 14060) 28 58641) := by
  apply EmptyBox.test case40lllllrllrData
  decide +kernel

theorem case40lllllrlr : EmptyBox (config 10 40) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 1 9503) 20 14060) := by
  apply EmptyBox.test case40lllllrlrData
  decide +kernel

theorem case40lllllrr : EmptyBox (config 10 40) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 5 6393) 1 9503) := by
  apply EmptyBox.test case40lllllrrData
  decide +kernel

theorem case40llllrl : EmptyBox (config 10 40) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 29 50286) := by
  apply EmptyBox.test case40llllrlData
  decide +kernel

theorem case40llllrrllll : EmptyBox (config 10 40) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 29 50286) 2 25887) 29 77362) 20 14060) 5 6393) := by
  apply EmptyBox.test case40llllrrllllData
  decide +kernel

theorem case40llllrrlllrl : EmptyBox (config 10 40) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 29 50286) 2 25887) 29 77362) 20 14060) 5 6393) 29 61658) := by
  apply EmptyBox.test case40llllrrlllrlData
  decide +kernel

theorem case40llllrrlllrr : EmptyBox (config 10 40) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 29 50286) 2 25887) 29 77362) 20 14060) 5 6393) 29 61658) := by
  apply EmptyBox.test case40llllrrlllrrData
  decide +kernel

theorem case40llllrrllr : EmptyBox (config 10 40) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 29 50286) 2 25887) 29 77362) 20 14060) := by
  apply EmptyBox.test case40llllrrllrData
  decide +kernel

theorem case40llllrrlr : EmptyBox (config 10 40) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 29 50286) 2 25887) 29 77362) := by
  apply EmptyBox.test case40llllrrlrData
  decide +kernel

theorem case40llllrrr : EmptyBox (config 10 40) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) 4 5801) 29 50286) 2 25887) := by
  apply EmptyBox.test case40llllrrrData
  decide +kernel

theorem case40lllr : EmptyBox (config 10 40) (setLo (setHi (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) 5 11023) := by
  apply EmptyBox.test case40lllrData
  decide +kernel

theorem case40llr : EmptyBox (config 10 40) (setLo (setHi (setHi (seed (config 10 40)) 4 17243) 5 19005) 4 10001) := by
  apply EmptyBox.test case40llrData
  decide +kernel

theorem case40lr : EmptyBox (config 10 40) (setLo (setHi (seed (config 10 40)) 4 17243) 5 19005) := by
  apply EmptyBox.test case40lrData
  decide +kernel

theorem case40r : EmptyBox (config 10 40) (setLo (seed (config 10 40)) 4 17243) := by
  apply EmptyBox.test case40rData
  decide +kernel
