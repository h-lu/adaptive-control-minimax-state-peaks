module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R13.Data0000

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R13

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00lllllllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 4 4883) 5 6393) := by
  apply EmptyBox.test case00lllllllllData
  decide +kernel

theorem case00llllllllrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 4 4883) 5 6393) 4 3552) 28 93279) 20 4914) := by
  apply EmptyBox.test case00llllllllrlllData
  decide +kernel

theorem case00llllllllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 4 4883) 5 6393) 4 3552) 28 93279) 20 4914) := by
  apply EmptyBox.test case00llllllllrllrData
  decide +kernel

theorem case00llllllllrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 4 4883) 5 6393) 4 3552) 28 93279) := by
  apply EmptyBox.test case00llllllllrlrData
  decide +kernel

theorem case00llllllllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 4 4883) 5 6393) 4 3552) := by
  apply EmptyBox.test case00llllllllrrData
  decide +kernel

theorem case00lllllllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 4 4883) := by
  apply EmptyBox.test case00lllllllrData
  decide +kernel

theorem case00llllllrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) := by
  apply EmptyBox.test case00llllllrlllData
  decide +kernel

theorem case00llllllrllrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) := by
  apply EmptyBox.test case00llllllrllrlllData
  decide +kernel

theorem case00llllllrllrllrllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) 20 6891) 3 25565) := by
  apply EmptyBox.test case00llllllrllrllrllllData
  decide +kernel

theorem case00llllllrllrllrlllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) 20 6891) 3 25565) 4 2101) := by
  apply EmptyBox.test case00llllllrllrllrlllrlData
  decide +kernel

theorem case00llllllrllrllrlllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) 20 6891) 3 25565) 4 2101) := by
  apply EmptyBox.test case00llllllrllrllrlllrrData
  decide +kernel

theorem case00llllllrllrllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) 20 6891) := by
  apply EmptyBox.test case00llllllrllrllrllrData
  decide +kernel

theorem case00llllllrllrllrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) 20 2909) := by
  apply EmptyBox.test case00llllllrllrllrlrlData
  decide +kernel

theorem case00llllllrllrllrlrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) 20 2909) 3 28658) := by
  apply EmptyBox.test case00llllllrllrllrlrrlData
  decide +kernel

theorem case00llllllrllrllrlrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) 20 2909) 3 28658) 4 2101) := by
  apply EmptyBox.test case00llllllrllrllrlrrrlData
  decide +kernel

theorem case00llllllrllrllrlrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) 5 15653) 20 2909) 3 28658) 4 2101) := by
  apply EmptyBox.test case00llllllrllrllrlrrrrData
  decide +kernel

theorem case00llllllrllrllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) 3 22982) 2 23389) := by
  apply EmptyBox.test case00llllllrllrllrrData
  decide +kernel

theorem case00llllllrllrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) 28 94818) := by
  apply EmptyBox.test case00llllllrllrlrData
  decide +kernel

theorem case00llllllrllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) 29 21213) 29 32795) := by
  apply EmptyBox.test case00llllllrllrrData
  decide +kernel

theorem case00llllllrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) 4 3622) := by
  apply EmptyBox.test case00llllllrlrData
  decide +kernel

theorem case00llllllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) 5 11023) 20 9177) := by
  apply EmptyBox.test case00llllllrrData
  decide +kernel

theorem case00lllllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 8623) := by
  apply EmptyBox.test case00lllllrData
  decide +kernel

theorem case00llllrllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) := by
  apply EmptyBox.test case00llllrllllData
  decide +kernel

theorem case00llllrlllrlllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) := by
  apply EmptyBox.test case00llllrlllrlllllData
  decide +kernel

theorem case00llllrlllrllllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) 4 3330) := by
  apply EmptyBox.test case00llllrlllrllllrlData
  decide +kernel

theorem case00llllrlllrllllrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) 4 3330) 3 27368) := by
  apply EmptyBox.test case00llllrlllrllllrrlData
  decide +kernel

theorem case00llllrlllrllllrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) 4 3330) 3 27368) 5 23635) := by
  apply EmptyBox.test case00llllrlllrllllrrrlData
  decide +kernel

theorem case00llllrlllrllllrrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) 4 3330) 3 27368) 5 23635) 29 8595) := by
  apply EmptyBox.test case00llllrlllrllllrrrrlData
  decide +kernel

theorem case00llllrlllrllllrrrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) 4 3330) 3 27368) 5 23635) 29 8595) 20 4891) := by
  apply EmptyBox.test case00llllrlllrllllrrrrrlData
  decide +kernel

theorem case00llllrlllrllllrrrrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) 4 3330) 3 27368) 5 23635) 29 8595) 20 4891) 4 4685) := by
  apply EmptyBox.test case00llllrlllrllllrrrrrrlData
  decide +kernel

theorem case00llllrlllrllllrrrrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) 2 19884) 4 3330) 3 27368) 5 23635) 29 8595) 20 4891) 4 4685) := by
  apply EmptyBox.test case00llllrlllrllllrrrrrrrData
  decide +kernel

theorem case00llllrlllrlllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 28 85297) := by
  apply EmptyBox.test case00llllrlllrlllrData
  decide +kernel

theorem case00llllrlllrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) := by
  apply EmptyBox.test case00llllrlllrllrlData
  decide +kernel

theorem case00llllrlllrllrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) := by
  apply EmptyBox.test case00llllrlllrllrrlData
  decide +kernel

theorem case00llllrlllrllrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) := by
  apply EmptyBox.test case00llllrlllrllrrrlData
  decide +kernel

theorem case00llllrlllrllrrrrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 25432) := by
  apply EmptyBox.test case00llllrlllrllrrrrllData
  decide +kernel

theorem case00llllrlllrllrrrrlrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 25432) 2 20250) := by
  apply EmptyBox.test case00llllrlllrllrrrrlrlData
  decide +kernel

theorem case00llllrlllrllrrrrlrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 25432) 2 20250) 3 29352) := by
  apply EmptyBox.test case00llllrlllrllrrrrlrrlData
  decide +kernel

theorem case00llllrlllrllrrrrlrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 25432) 2 20250) 3 29352) 4 1076) := by
  apply EmptyBox.test case00llllrlllrllrrrrlrrrlData
  decide +kernel

theorem case00llllrlllrllrrrrlrrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 25432) 2 20250) 3 29352) 4 1076) 5 30340) := by
  apply EmptyBox.test case00llllrlllrllrrrrlrrrrlData
  decide +kernel

theorem case00llllrlllrllrrrrlrrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 25432) 2 20250) 3 29352) 4 1076) 5 30340) := by
  apply EmptyBox.test case00llllrlllrllrrrrlrrrrrData
  decide +kernel

theorem case00llllrlllrllrrrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 27442) := by
  apply EmptyBox.test case00llllrlllrllrrrrrlData
  decide +kernel

theorem case00llllrlllrllrrrrrrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 27442) 2 21589) 29 16341) := by
  apply EmptyBox.test case00llllrlllrllrrrrrrllData
  decide +kernel

theorem case00llllrlllrllrrrrrrlrll : EmptyBox (config 13 0) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 27442) 2 21589) 29 16341) 1 28394) 5 30328) := by
  apply EmptyBox.test case00llllrlllrllrrrrrrlrllData
  decide +kernel

theorem case00llllrlllrllrrrrrrlrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 27442) 2 21589) 29 16341) 1 28394) 5 30328) := by
  apply EmptyBox.test case00llllrlllrllrrrrrrlrlrData
  decide +kernel

theorem case00llllrlllrllrrrrrrlrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 27442) 2 21589) 29 16341) 1 28394) := by
  apply EmptyBox.test case00llllrlllrllrrrrrrlrrData
  decide +kernel

theorem case00llllrlllrllrrrrrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 27442) 2 21589) 5 30340) := by
  apply EmptyBox.test case00llllrlllrllrrrrrrrlData
  decide +kernel

theorem case00llllrlllrllrrrrrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) 5 26988) 2 18490) 29 8918) 20 5378) 4 3330) 3 27442) 2 21589) 5 30340) := by
  apply EmptyBox.test case00llllrlllrllrrrrrrrrData
  decide +kernel

theorem case00llllrlllrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) 27 16198) := by
  apply EmptyBox.test case00llllrlllrlrData
  decide +kernel

theorem case00llllrlllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22773) 2 24292) := by
  apply EmptyBox.test case00llllrlllrrData
  decide +kernel

theorem case00llllrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) := by
  apply EmptyBox.test case00llllrllrlData
  decide +kernel

theorem case00llllrllrrlllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) := by
  apply EmptyBox.test case00llllrllrrlllllData
  decide +kernel

theorem case00llllrllrrllllrllll : EmptyBox (config 13 0) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) 4 2412) 2 19091) := by
  apply EmptyBox.test case00llllrllrrllllrllllData
  decide +kernel

theorem case00llllrllrrllllrlllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) 4 2412) 2 19091) 3 24861) := by
  apply EmptyBox.test case00llllrllrrllllrlllrlData
  decide +kernel

theorem case00llllrllrrllllrlllrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) 4 2412) 2 19091) 3 24861) 5 23635) := by
  apply EmptyBox.test case00llllrllrrllllrlllrrlData
  decide +kernel

theorem case00llllrllrrllllrlllrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) 4 2412) 2 19091) 3 24861) 5 23635) 2 20417) := by
  apply EmptyBox.test case00llllrllrrllllrlllrrrlData
  decide +kernel

theorem case00llllrllrrllllrlllrrrrl : EmptyBox (config 13 0) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) 4 2412) 2 19091) 3 24861) 5 23635) 2 20417) 4 1349) := by
  apply EmptyBox.test case00llllrllrrllllrlllrrrrlData
  decide +kernel

theorem case00llllrllrrllllrlllrrrrr : EmptyBox (config 13 0) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) 4 2412) 2 19091) 3 24861) 5 23635) 2 20417) 4 1349) := by
  apply EmptyBox.test case00llllrllrrllllrlllrrrrrData
  decide +kernel

theorem case00llllrllrrllllrllr : EmptyBox (config 13 0) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) 4 2412) := by
  apply EmptyBox.test case00llllrllrrllllrllrData
  decide +kernel

theorem case00llllrllrrllllrlr : EmptyBox (config 13 0) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) 28 70737) := by
  apply EmptyBox.test case00llllrllrrllllrlrData
  decide +kernel

theorem case00llllrllrrllllrr : EmptyBox (config 13 0) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 20 4486) 20 10693) := by
  apply EmptyBox.test case00llllrllrrllllrrData
  decide +kernel

theorem case00llllrllrrlllrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) := by
  apply EmptyBox.test case00llllrllrrlllrlllData
  decide +kernel

theorem case00llllrllrrlllrllrlll : EmptyBox (config 13 0) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 9976) 4 1931) := by
  apply EmptyBox.test case00llllrllrrlllrllrlllData
  decide +kernel

theorem case00llllrllrrlllrllrllrl : EmptyBox (config 13 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 13 0)) 4 19865) 20 20326) 29 48790) 4 13672) 5 19005) 4 5742) 20 14571) 29 23646) 3 22759) 5 26988) 29 34206) 2 23265) 3 28564) 4 3330) 29 28081) 2 20375) 5 23635) 20 9976) 4 1931) 20 3980) := by
  apply EmptyBox.test case00llllrllrrlllrllrllrlData
  decide +kernel
