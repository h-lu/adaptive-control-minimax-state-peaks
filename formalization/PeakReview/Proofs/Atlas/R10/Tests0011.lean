module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R10.Data0011

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R10

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case32llllllllll : EmptyBox (config 10 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 2 25887) 4 4100) 5 6393) := by
  apply EmptyBox.test case32llllllllllData
  decide +kernel

theorem case32lllllllllrl : EmptyBox (config 10 32) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 2 25887) 4 4100) 5 6393) 2 21376) := by
  apply EmptyBox.test case32lllllllllrlData
  decide +kernel

theorem case32lllllllllrrll : EmptyBox (config 10 32) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 2 25887) 4 4100) 5 6393) 2 21376) 20 5246) 3 23265) := by
  apply EmptyBox.test case32lllllllllrrllData
  decide +kernel

theorem case32lllllllllrrlr : EmptyBox (config 10 32) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 2 25887) 4 4100) 5 6393) 2 21376) 20 5246) 3 23265) := by
  apply EmptyBox.test case32lllllllllrrlrData
  decide +kernel

theorem case32lllllllllrrr : EmptyBox (config 10 32) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 2 25887) 4 4100) 5 6393) 2 21376) 20 5246) := by
  apply EmptyBox.test case32lllllllllrrrData
  decide +kernel

theorem case32llllllllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 2 25887) 4 4100) := by
  apply EmptyBox.test case32llllllllrData
  decide +kernel

theorem case32lllllllrlll : EmptyBox (config 10 32) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 2 25887) 28 73665) 20 6044) 5 6393) := by
  apply EmptyBox.test case32lllllllrlllData
  decide +kernel

theorem case32lllllllrllrl : EmptyBox (config 10 32) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 2 25887) 28 73665) 20 6044) 5 6393) 4 4435) := by
  apply EmptyBox.test case32lllllllrllrlData
  decide +kernel

theorem case32lllllllrllrr : EmptyBox (config 10 32) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 2 25887) 28 73665) 20 6044) 5 6393) 4 4435) := by
  apply EmptyBox.test case32lllllllrllrrData
  decide +kernel

theorem case32lllllllrlr : EmptyBox (config 10 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 2 25887) 28 73665) 20 6044) := by
  apply EmptyBox.test case32lllllllrlrData
  decide +kernel

theorem case32lllllllrr : EmptyBox (config 10 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 2 25887) 28 73665) := by
  apply EmptyBox.test case32lllllllrrData
  decide +kernel

theorem case32llllllrllll : EmptyBox (config 10 32) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 20 10540) 4 5618) 3 23265) 29 28728) := by
  apply EmptyBox.test case32llllllrllllData
  decide +kernel

theorem case32llllllrlllrl : EmptyBox (config 10 32) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 20 10540) 4 5618) 3 23265) 29 28728) 2 23265) := by
  apply EmptyBox.test case32llllllrlllrlData
  decide +kernel

theorem case32llllllrlllrrlll : EmptyBox (config 10 32) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 20 10540) 4 5618) 3 23265) 29 28728) 2 23265) 20 7902) 2 27256) 4 3258) := by
  apply EmptyBox.test case32llllllrlllrrlllData
  decide +kernel

theorem case32llllllrlllrrllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 20 10540) 4 5618) 3 23265) 29 28728) 2 23265) 20 7902) 2 27256) 4 3258) := by
  apply EmptyBox.test case32llllllrlllrrllrData
  decide +kernel

theorem case32llllllrlllrrlr : EmptyBox (config 10 32) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 20 10540) 4 5618) 3 23265) 29 28728) 2 23265) 20 7902) 2 27256) := by
  apply EmptyBox.test case32llllllrlllrrlrData
  decide +kernel

theorem case32llllllrlllrrr : EmptyBox (config 10 32) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 20 10540) 4 5618) 3 23265) 29 28728) 2 23265) 20 7902) := by
  apply EmptyBox.test case32llllllrlllrrrData
  decide +kernel

theorem case32llllllrllrl : EmptyBox (config 10 32) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 20 10540) 4 5618) 3 23265) 2 24166) := by
  apply EmptyBox.test case32llllllrllrlData
  decide +kernel

theorem case32llllllrllrrl : EmptyBox (config 10 32) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 20 10540) 4 5618) 3 23265) 2 24166) 2 27779) := by
  apply EmptyBox.test case32llllllrllrrlData
  decide +kernel

theorem case32llllllrllrrrl : EmptyBox (config 10 32) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 20 10540) 4 5618) 3 23265) 2 24166) 2 27779) 5 14375) := by
  apply EmptyBox.test case32llllllrllrrrlData
  decide +kernel

theorem case32llllllrllrrrr : EmptyBox (config 10 32) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 20 10540) 4 5618) 3 23265) 2 24166) 2 27779) 5 14375) := by
  apply EmptyBox.test case32llllllrllrrrrData
  decide +kernel

theorem case32llllllrlr : EmptyBox (config 10 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 20 10540) 4 5618) := by
  apply EmptyBox.test case32llllllrlrData
  decide +kernel

theorem case32llllllrr : EmptyBox (config 10 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 5 11023) 20 10540) := by
  apply EmptyBox.test case32llllllrrData
  decide +kernel

theorem case32lllllrlll : EmptyBox (config 10 32) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) := by
  apply EmptyBox.test case32lllllrlllData
  decide +kernel

theorem case32lllllrllrll : EmptyBox (config 10 32) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 3 23932) := by
  apply EmptyBox.test case32lllllrllrllData
  decide +kernel

theorem case32lllllrllrlrl : EmptyBox (config 10 32) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 3 23932) 2 19086) := by
  apply EmptyBox.test case32lllllrllrlrlData
  decide +kernel

theorem case32lllllrllrlrrlll : EmptyBox (config 10 32) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 3 23932) 2 19086) 5 26988) 29 37154) 2 22817) := by
  apply EmptyBox.test case32lllllrllrlrrlllData
  decide +kernel

theorem case32lllllrllrlrrllrl : EmptyBox (config 10 32) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 3 23932) 2 19086) 5 26988) 29 37154) 2 22817) 3 27643) := by
  apply EmptyBox.test case32lllllrllrlrrllrlData
  decide +kernel

theorem case32lllllrllrlrrllrr : EmptyBox (config 10 32) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 3 23932) 2 19086) 5 26988) 29 37154) 2 22817) 3 27643) := by
  apply EmptyBox.test case32lllllrllrlrrllrrData
  decide +kernel

theorem case32lllllrllrlrrlr : EmptyBox (config 10 32) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 3 23932) 2 19086) 5 26988) 29 37154) := by
  apply EmptyBox.test case32lllllrllrlrrlrData
  decide +kernel

theorem case32lllllrllrlrrr : EmptyBox (config 10 32) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 3 23932) 2 19086) 5 26988) := by
  apply EmptyBox.test case32lllllrllrlrrrData
  decide +kernel

theorem case32lllllrllrrll : EmptyBox (config 10 32) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 5 26864) 3 24065) := by
  apply EmptyBox.test case32lllllrllrrllData
  decide +kernel

theorem case32lllllrllrrlrlll : EmptyBox (config 10 32) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 5 26864) 3 24065) 20 9311) 2 28724) 5 23561) := by
  apply EmptyBox.test case32lllllrllrrlrlllData
  decide +kernel

theorem case32lllllrllrrlrllr : EmptyBox (config 10 32) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 5 26864) 3 24065) 20 9311) 2 28724) 5 23561) := by
  apply EmptyBox.test case32lllllrllrrlrllrData
  decide +kernel

theorem case32lllllrllrrlrlr : EmptyBox (config 10 32) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 5 26864) 3 24065) 20 9311) 2 28724) := by
  apply EmptyBox.test case32lllllrllrrlrlrData
  decide +kernel

theorem case32lllllrllrrlrr : EmptyBox (config 10 32) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 5 26864) 3 24065) 20 9311) := by
  apply EmptyBox.test case32lllllrllrrlrrData
  decide +kernel

theorem case32lllllrllrrr : EmptyBox (config 10 32) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 32)) 4 23246) 20 19834) 29 48790) 4 9763) 27 16386) 5 19005) 20 14035) 4 5379) 29 28728) 2 25519) 5 26864) := by
  apply EmptyBox.test case32lllllrllrrrData
  decide +kernel
